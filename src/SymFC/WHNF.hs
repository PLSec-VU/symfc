{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE MagicHash #-}
{-# LANGUAGE OverloadedLists #-}

module SymFC.WHNF
  ( WHNF
  , Value (..)
  , Literal (..)
  , Bottom (..)
  , mkBottom
  , mkUnreachable
  , mkUndefinedBehaviour

  , Thunk
  , ThunkKind (..)
  , force
  , evaluate

  , Env
  , emptyEnv
  , lookup
  , extend
  , extendMany
  , extendBind
  , primitives

  , Fresh (..)

  , With (..)

  , Thunks
  , emptyThunks

  , CollectThunks (..)
  , collectThunks
  ) where

import Control.Applicative (liftA3)
import Control.Arrow ((>>>))
import Control.Monad (join, unless, (>=>))
import Control.Monad qualified as Monad
import Control.Monad.Cont (ContT)
import Control.Monad.Trans (MonadTrans (lift))
import Control.Monad.Except (ExceptT (..))
import Control.Monad.Except qualified as Except
import Data.Bits (Bits (..))
import Data.Coerce (coerce)
import Data.Composition ((.:), (.:.))
import Data.Constraint (Dict (..), HasDict (evidence))
import Data.Constraint.Unsafe (unsafeAxiom)
import Data.Data (Proxy (..))
import Data.Foldable (traverse_, for_)
import Data.Function (on)
import Data.HashMap.Strict (HashMap)
import Data.HashMap.Strict qualified as HashMap
import Data.HashSet (HashSet)
import Data.HashSet qualified as HashSet
import Data.List (sortBy)
import Data.Traversable (for)
import Data.Typeable (type (:~:) (Refl), eqT)
import Effectful (Eff, type (:>))
import Effectful.Dispatch.Static (unsafeEff_)
import Effectful.Error.Static (Error, throwError_)
import Effectful.GHC.TH (THNameToGHCName, thNameToGhcName)
import Effectful.GHC.TyThing
  ( HasThings
  , LookupError
  , lookupId
  , lookupDataCon
  , lookupTyCon
  )
import Effectful.Grisette.Solver (solve, SolverError, Solver, SolverResult (..))
import Effectful.Prim.IORef.Strict
  ( Prim
  , IORef'
  , readIORef'
  , writeIORef'
  , newIORef'
  )
import Effectful.State.Static.Local
  ( State
  , get
  , put
  , execState
  , evalState
  , state
  )
import GHC.Builtin.PrimOps qualified as GHC (tagToEnumKey)
import GHC.Core qualified as GHC
import GHC.Data.Maybe (whenIsJust)
import GHC.Generics (Generic (..), type (:.:) (..))
import GHC.Plugins
  ( CoreExpr
  , CoreBndr
  , DataCon
  , Id
  , IdEnv
  , CoreAlt
  , CoreBind
  , TyCon
  , IsLine ((<>))
  , Arity
  , Name
  , NonDetUniqFM (NonDetUniqFM)
  , lookupVarEnv
  , emptyVarEnv
  , isId
  , unitDataCon
  , extendVarEnv
  , dataConTagZ
  , dataConTyCon
  , isEnumerationTyCon
  , unitTyCon
  )
import GHC.Plugins qualified as GHC
import GHC.IO (unsafePerformIO)
import GHC.IsList (IsList (..))
import GHC.StableName (StableName, makeStableName)
import GHC.TypeLits (SomeNat (..), someNatVal, natVal)
import GHC.TypeNats (type (<=), withSomeSNat, pattern SNat)
import GHC.Utils.Outputable
  ( SDoc
  , Outputable (..)
  , IsLine ((<+>), text, sep)
  , IsDoc (vcat)
  , hang
  , parens
  )
import Grisette
  ( SymBool
  , SymInteger
  , SymIntN
  , Union
  , Default (..)
  , MergingStrategy (..)
  , Mergeable (..)
  , Mergeable1 (..)
  , SimpleMergeable (..)
  , SymEq ((.==), (./=))
  , SymOrd (..)
  , LogicalOp (symNot, symImplies)
  , SymFromIntegral (symFromIntegral)
  , BitCast (..)
  , SignConversion (..)
  , SymShift (..)
  , SizedBV (..)
  , wrapStrategy
  , product2Strategy
  , merge
  , sym
  , symNot
  , (.&&)
  , (.||)
  )
import Grisette qualified
import Grisette.Internal.Core.Data.Class.AsKey (AsKey (..))
import Grisette.Internal.SymPrim.SymArray qualified as Grisette.Array
import Language.Haskell.TH qualified as TH
import SymFC.BuiltIn qualified as Builtin
import SymFC.Literal
  ( Literal (..)
  , LiteralType (..)
  , LiteralTypeable (..)
  , SomeLiteralType (..)
  , SomeArray (..)
  , eqLiteralType
  , literalTypeOf
  )
import SymFC.PrimOp (PrimOp (..))
import SymFC.PrimOp qualified as PrimOp
import SymFC.Orphan.GHC ()
import SymFC.Orphan.Grisette (pattern Single, pattern If)
import SymFC.Tsil
import SymFC.Util
  ( SymBitVec
  , SomeBitVec (..)
  , KnownPos
  , (%+)
  , foldlBy
  , failWith
  , posNat
  , withExit
  , foldM'
  , leqNat
  , impossible
  )
import Prelude hiding ((<>), lookup)
import Unsafe.Coerce (UnsafeEquality (UnsafeRefl))

type WHNF = WHNF' 'Shared

type WHNF' shr = Runtime (Value shr)

instance Outputable a => Outputable (Runtime a) where
  ppr = pprRuntime ppr

data Value shr where
  Lit :: !Literal -> Value shr
  Opr :: !PrimOp -> !Arity -> !(Tsil (Arg shr)) -> Value shr
  Con :: !(Constructor shr) -> Value shr
  Lam :: Env -> !Id -> !CoreExpr -> Value shr
  deriving Generic

instance Outputable (Value shr) where
  ppr = \case
    Lit lit -> ppr lit
    Opr op _ args -> hang (ppr op) 2 $ sep ("<thunk>" <$ toList args)
    Con con -> ppr con
    Lam _closure bndr body -> ppr $ GHC.Lam bndr body

instance Mergeable (Value 'Mergeable) where
  rootStrategy = SortedStrategy @Int
    (\case
      Lit {} -> 0
      Opr {} -> 1
      Con {} -> 2
      Lam {} -> 3)
    \case
      0 -> wrapStrategy
        rootStrategy
        Lit
        \case Lit lit -> lit ; _ -> impossible
      1 -> product2Strategy
        (uncurry Opr)
        (\case Opr op arity args -> ((op, arity), args) ; _ -> impossible)
        rootStrategy
        (liftRootStrategy $ liftRootStrategy NoStrategy)
      2 -> wrapStrategy
        rootStrategy
        Con
        \case Con con -> con ; _ -> impossible
      3 -> NoStrategy
      _ -> impossible

-- | Share the arguments of data constructors and primitive operations.
--
-- By 'share', we mean to wrap the merged arguments (i.e. those in a 'Union') in
-- 'IORef' so that evaluation is shared between occurrences.
share :: Prim :> es => WHNF' 'Mergeable -> Eff es WHNF
share = merge >>> traverse \case
  Lit lit -> pure $ Lit lit
  Opr op arity args -> do
    args' <- for args share'
    pure $ Opr op arity args'
  Lam closure bndr body -> pure $ Lam closure bndr body
  Con con -> case con of
    EnumCon tag tc -> pure $ Con (EnumCon tag tc)
    DataCon dc args -> do
      args' <- for args share'
      pure $ Con (DataCon dc args')

-- | Share branches through 'IORef'.
--
-- This is the main operation that happens when sharing. The main share function
-- traverses the expression to apply this where necessary.
share' :: Prim :> es => Union Thunk -> Eff es Thunk
share' = \case
  Single thunk -> pure thunk
  If guard true false -> do
    true' <- share' true
    false' <- share' false
    newIORef' $ Ite guard true' false'

-- | Put the WHNF value into a mergeable state.
--
-- This wraps any arguments into a 'Union', such that they are compatible with
-- the merging. The wrinkle this solves is that a 'Thunk' cannot have an
-- instance of 'SimpleMergeable' because it needs to create a fresh 'IORef'.
-- Hence, we allow merging by first using a 'Union' to wrap the 'Thunk'.
mergeable :: WHNF -> WHNF' 'Mergeable
mergeable = fmap \case
  Lit lit -> Lit lit
  Opr op arity args -> Opr op arity $ fmap Single args
  Lam closure bndr body -> Lam closure bndr body
  Con con -> case con of
    EnumCon tag tc -> Con (EnumCon tag tc)
    DataCon dc args -> do
      let args' = Single <$> args
      Con (DataCon dc args')

data Constructor shr where
  DataCon :: !DataCon -> !(Tsil (Arg shr)) -> Constructor shr
  EnumCon :: !(SymBitVec 64) -> !TyCon -> Constructor shr

instance Outputable (Constructor shr) where
  ppr = \case
    DataCon dc args -> hang (ppr dc) 2 $ sep ("<thunk>" <$ toList args)
    -- TODO: This tag print is bad, should give it an 'Outputable' instance.
    EnumCon tag tc -> "tagToEnum#" <+> ppr tc <+> text (show tag)

instance Mergeable (Constructor 'Mergeable) where
  rootStrategy = SortedStrategy
    (\case
      DataCon {} -> True
      EnumCon {} -> False)
    \case
      True -> product2Strategy
        DataCon
        (\case DataCon dc args -> (dc, args) ; _ -> impossible)
        rootStrategy
        (liftRootStrategy $ liftRootStrategy NoStrategy)
      False -> wrapStrategy
        rootStrategy
        (uncurry EnumCon)
        \case EnumCon tag tc -> (tag, tc) ; _ -> impossible

-- | We use a 'Union' to accumulate 'Thunks' as they cannot be merged in a pure
-- setting.
--
-- TODO: It is probably better to implement a merging algorithm for WHNF, as it
-- is literally the only thing we will be merging anyway. This will safe us a
-- lot of allocations... It's more work though, so I'll do it later!
--
-- Later note: we are also merging 'Alt'. Still, I think in this case we should
-- have a merging function that allows one to construct an 'IORef''. I wonder if
-- this is unsafe? Reading and writing is obviously bad, but we don't need this
-- when merging.
type family Arg (stage :: Sharing) where
  Arg 'Mergeable = Union Thunk
  Arg 'Shared = Thunk

data Sharing where
  Mergeable :: Sharing
  Shared :: Sharing

type Runtime = ExceptT Bottom Union

data Bottom where
  -- TODO: We can call diverge whenever GHC already found out that an expression
  -- will diverge.
  Bound :: Bottom
  Unreachable :: Bottom
  UndefinedBehaviour :: Bottom
  -- TODO: Not sure what we want to do with raise regarding merging.
  Raise :: !(WHNF' 'Mergeable) -> Bottom
  deriving Generic
  deriving Mergeable via Default Bottom

instance Outputable Bottom where
  ppr = \case
    Bound -> "⊥ₖ"
    Unreachable -> "∅"
    UndefinedBehaviour -> "?"
    Raise expr -> "raise#" <+> ppr expr

mkBottom :: Bottom -> Runtime a
mkBottom = Except.throwError

mkUnreachable :: Runtime a
mkUnreachable = mkBottom Unreachable

mkUndefinedBehaviour :: Runtime a
mkUndefinedBehaviour = mkBottom UndefinedBehaviour

-- TODO: Regarding CAF. If the CAF has a side-effect (which is not supported
-- ATM), we should probably only consider this side-effect during the execution
-- path in which the CAF was actually forced no? I think CAF+side-effect is
-- pretty nosy, so we should be considerate of this once we allow for global
-- side-effects during symbolic evaluation. Note that I do think we should add
-- this eventually...
--
-- Actually, it's not just CAF's that are a problem for side-effects in
-- pure code. In other places, we then also need to track when the value was
-- forced... In my head, this seems as though we would create a branch with the
-- path condition and leave the else unforced. I guess we should only do this
-- if we actually have some side-effect though no? I.e. maybe the 'evaluate'
-- function can tell us whether we triggered a side-effect in pure code and then
-- we can act accordingly in 'force'?

-- | Global environment for binders.
--
-- This environment initially should contain the term embeddings required for
-- the evaluation of a definition. During evaluation, any variable that has an
-- unfolding (and is not already in the global environment) is added. This is to
-- support CAF (Constant Applicative Form), which ensures that Haskell forces
-- top-level expressions only once.
type Global = Env

newtype Env where
  Env :: IdEnv Thunk -> Env

instance Outputable Env where
  ppr (Env env) = ppr $ fmap (const @SDoc "<thunk>") env

emptyEnv :: Env
emptyEnv = Env emptyVarEnv

lookup :: Env -> Id -> Maybe Thunk
lookup = coerce $ lookupVarEnv @Thunk

extend :: Env -> Id -> Thunk -> Env
extend = coerce $ extendVarEnv @Thunk

extendMany :: Foldable f => Env -> f (Id, Thunk) -> Env
extendMany = foldl' $ uncurry . extend

-- | Extend an environment with thunks for the given binder.
extendBind
  :: Prim :> es
  => Env
  -> CoreBind
  -> Eff es Env
extendBind env = \case
  GHC.NonRec bndr body -> do
    thunk <- newIORef' $ Thunk env body
    pure $ extend env bndr thunk
  GHC.Rec pairs -> do
    rec
      let env' = extendMany env pairs'
      pairs' <- for pairs \(bndr, rhs) -> do
        -- NOTE: We need to pass in the new environment with all binders
        -- present. We use the fixpoint computation for this purpose.
        thunk <- newIORef' $ Thunk env' rhs
        pure (bndr, thunk)
    pure env'

-- | Gather the primitives supported by the evaluator.
--
-- This returns a pairs of identifier and thunks that may be used to populate
-- the 'Global' environment.
primitives
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => THNameToGHCName :> es
  => Eff es [(Id, Thunk)]
primitives = for PrimOp.bindings \(th, op) -> do
  name <- thNameToGhcName th
  idn <- lookupId name
  let arity = PrimOp.arity op
  -- TODO: This one only forces some constants (i.e. arity 0 operations). We
  -- really would never trigger the evaluation related errors. Perhaps it is
  -- better to just give evaluated thunks for those primitives and remove them
  -- from the 'PrimOp' data type?
  whnf <- evalState emptyEnv $ evalState (Fresh 0) $ primitive op arity []
  thunk <- newIORef' $ WHNF whnf
  pure (idn, thunk)

-- | A value that may or may not have been forced.
--
-- Thunks should share computation, which we achieve through an 'IORef''.
type Thunk = IORef' ThunkKind

-- | The type of thunks we support.
--
-- Either a thunk has already been forced, it is a closure or it is a symbolic
-- branch of two thunks.
data ThunkKind where
  -- | An already forced value.
  WHNF :: !WHNF -> ThunkKind
  -- | An unforced closure.
  Thunk :: Env -> CoreExpr -> ThunkKind
  -- | A symbolic branch of two thunks.
  --
  -- NOTE: We keep the thunks packed here because unpacking changes the
  -- 'StableName' of a boxed value (we use 'StableName' for pretty printing). Of
  -- course, packing might have benefits in terms of space. Perhaps we can get
  -- around this in the future.
  Ite
    :: !SymBool
    -> {-# NOUNPACK #-} !Thunk
    -> {-# NOUNPACK #-} !Thunk
    -> ThunkKind

instance Outputable ThunkKind where
  ppr = \case
    WHNF whnf -> ppr whnf
    Thunk env expr -> hang "CLOSURE:" 2 $ sep [ppr env, ppr expr]
    Ite guard _ _ -> hang "ite" 2 $ sep [text (show guard), "<thunk>", "<thunk>"]

-- TODO: Callstack growth
-- | Force a thunk to weak-head normal form and keeps it mergeable.
force
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => Thunk
  -> Eff es WHNF
force thunk = do
  kind <- readIORef' thunk
  case kind of
    WHNF whnf -> pure whnf
    Thunk env expr -> do
      whnf <- evaluate env expr
      writeIORef' thunk $ WHNF whnf
      pure whnf
    Ite guard true false -> do
      true' <- force true
      false' <- force false
      whnf <- share $ on (mrgIte guard) mergeable true' false'
      writeIORef' thunk $ WHNF whnf
      pure whnf

-- TODO: Fix callstack growth.
-- | Evaluate the given closure.
evaluate
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => Env
  -> CoreExpr
  -> Eff es WHNF
evaluate env = \case
  GHC.Var var -> do
    thunk <- variable env var
    force thunk
  GHC.Lit lit -> do
    -- Get the literal and its conversion function.
    (lit', convert, _) <- literal lit
    convert' <- thNameToGhcName >=> lookupId $ convert

    -- Force the conversion function and thunk the argument.
    fun <- evaluate emptyEnv $ GHC.Var convert'
    arg <- newIORef' $ WHNF (pure $ Lit lit')

    -- Apply the conversion function to the literal.
    apply fun arg
  GHC.Lam bndr body
    -- Create a function value.
    | isId bndr -> pure $ pure (Lam env bndr body)
    -- The variable is not computationally relevant, so we elide the function.
    | otherwise -> evaluate env body
  GHC.App fun arg
    -- Special case for 'tagToEnum#' call.
    | GHC.Var fun' <- fun
    , GHC.tagToEnumKey == GHC.getUnique fun' -> do
      -- We call an embeddable version of 'tagToEnum#' which takes a type
      -- constructor like argument.
      fun'' <- thNameToGhcName >=> lookupId $ 'Builtin.tagToEnum#
      fun''' <- evaluate emptyEnv $ GHC.Var fun''

      -- We construct a type constructor-like argument. It is a little bit
      -- hacky, but we pass it around inside of an 'EnumCon'. The tag is just
      -- an arbitrary value.
      tc <- case arg of
        GHC.Type ty | Just (tc, _) <- GHC.splitTyConApp_maybe ty -> pure tc
        _ -> throwError_ @SDoc "Expected concrete 'TyCon' for 'tagToEnum#' call"
      let whnf = pure $ Con (EnumCon 0 tc)
      arg' <- newIORef' $ WHNF whnf

      -- Perform the application.
      apply fun''' arg'
    -- Standard application for a term argument.
    | GHC.isValArg arg -> do
      -- Evaluate the function.
      fun' <- evaluate env fun

      -- Create the argument thunk.
      arg' <- argument env arg

      -- Apply the function to the argument.
      apply fun' arg'
    -- We elide the application for computationally irrelevant arguments.
    | otherwise -> evaluate env fun
  GHC.Let bind body -> do
    env' <- extendBind env bind
    evaluate env' body
  GHC.Case scrut bndr _ty alts -> caseOf env scrut bndr alts
  GHC.Cast body _ -> evaluate env body
  GHC.Coercion _ -> pure coercion
  GHC.Type _ -> throwError_ @SDoc "Cannot evaluate a type."
  GHC.Tick _ body -> evaluate env body

-- | Like evaluate, but puts the expression in a mergeable state.
evaluate'
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => Env
  -> CoreExpr
  -> Eff es (WHNF' 'Mergeable)
evaluate' env expr = mergeable <$> evaluate env expr

-- TODO: Coercions are I think represented as unboxed units in the runtime.
-- For now, I'll just return a unit constructor. We can see if this needs to
-- change at some point.
coercion :: WHNF' shr
coercion = do
  let tag = fromIntegral $ dataConTagZ unitDataCon
  pure $ Con (EnumCon tag unitTyCon)

raisedException :: WHNF' shr
raisedException = mkBottom $ Raise coercion

-- | Create an argument thunk.
--
-- This will attempt to resolve a variable argument to avoid nested closures. If
-- this was not a variable, we simply return the closure.
argument
  :: Error SDoc :> es
  => Prim :> es
  => State Global :> es
  => Env
  -> CoreExpr
  -> Eff es Thunk
argument env = \case
  GHC.Var idn -> variable env idn
  arg -> newIORef' $ Thunk env arg

-- | Resolve a thunk that a variable refers to.
variable
  :: Error SDoc :> es
  => Prim :> es
  => State Global :> es
  => Env
  -> Id
  -> Eff es Thunk
variable @es env var = withExit \exit -> do
  -- Early return helper functions.
  let exitJust :: Maybe a -> (a -> Eff es Thunk) -> ContT Thunk (Eff es) ()
      exitJust cond body = whenIsJust cond \inner -> do
        result <- lift $ body inner
        exit result

  -- Lookup as a local variable.
  exitJust (lookup env var) pure

  -- Lookup as a global variable. We first try the global environment as this
  -- may contain embeddings which should be prioritised.
  global <- lift $ get @Global
  exitJust (lookup global var) pure

  -- Extend global environment helper function.
  let extend' kind = do
        thunk <- newIORef' kind
        put $ extend global var thunk
        pure thunk

  -- Try to resolve the variable through an unfolding. We additionally extend
  -- the global environment if we succeeded.
  let lookupUnfolding = GHC.maybeUnfoldingTemplate . GHC.realIdUnfolding
  exitJust (lookupUnfolding var) \body -> do
    extend' $ Thunk emptyEnv body

  -- Wrap a data constructor and add it to the global environment.
  exitJust (GHC.isDataConId_maybe var) \dc -> do
    let tc = dataConTyCon dc
    let whnf = pure $ Con case isEnumerationTyCon tc of
          True -> EnumCon (fromIntegral $ dataConTagZ dc) tc
          False -> DataCon dc []
    extend' $ WHNF whnf

  -- Some diverging expressions do not have an unfolding. We improve coverage by
  -- using the recursion bound.
  exitJust (Monad.guard $ GHC.isDeadEndId var) \_ -> do
    extend' $ WHNF (mkBottom Bound)

  exitJust (Monad.guard $ GHC.isDeadEndId var) \() -> do
    thunk <- newIORef' $ WHNF raisedException
    put $ extend global var thunk
    pure thunk

  let err = "Could not resolve global variable '" <> ppr var <> "'"
  lift $ throwError_ @SDoc err

-- | Apply the function to the argument.
apply
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => WHNF
  -> Thunk
  -> Eff es WHNF
apply fun arg = do
  -- For every lambda, we extend the environment with the argument and evaluate
  -- the body.
  unmerged <- for fun \case
    Lam env' bndr body -> do
      let env'' = extend env' bndr arg
      evaluate' env'' body
    Con (DataCon dc args) -> do
      let args' = Snoc args arg
      let whnf = pure $ Con (DataCon dc args')
      pure $ mergeable whnf
    Opr op arity args -> do
      whnf <- primitive op (arity - 1) $ Snoc args arg
      pure $ mergeable whnf
    _ -> pure mkUndefinedBehaviour
  share $ join unmerged

-- | Perform a pattern match.
caseOf
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => Env
  -> CoreExpr
  -> CoreBndr
  -> [CoreAlt]
  -> Eff es WHNF
caseOf env scrut bndr alts = case fst $ GHC.findDefault alts of
  (GHC.Alt (GHC.LitAlt lit) [] _) : _ -> do
    (_, _, cmp) <- literal lit
    caseLit cmp env scrut bndr alts
  _ -> caseCon env scrut bndr alts

-- | A branch during evaluation.
--
-- This data structure is used to merge branches that end up evaluating the
-- right hand side. Specifically, this means we want to merge all expressions
-- the would end up matching the default pattern. As it is valid
data Alt where
  -- | Branch for a matching data constructor.
  DataAlt :: DataCon -> [(CoreBndr, Thunk)] -> CoreExpr -> Alt
  -- | Default branch: no matching pattern.
  --
  -- This is the main purpose for the existince of this data structure: to
  -- merge multipe non-matching branches. This way, we only need to evaluate
  -- the right-hand side *once* with this merged value.
  DEFAULT :: WHNF' 'Mergeable -> Alt
  -- | Triggered whenever type confusion happened and no alternative could be
  -- selected.
  --
  -- This could be due to existential types or (broken) unsafe code.
  None :: Alt

instance Outputable Alt where
  ppr = \case
    DataAlt dc args rhs -> ppr dc <+> ppr (fst <$> args) <+> ppr rhs
    DEFAULT scrut -> "DEFAULT:" <+> ppr scrut
    None -> "None"

instance Mergeable Alt where
  rootStrategy = SortedStrategy
    (\case
      DataAlt dc _ _ -> Left dc
      DEFAULT _ -> Right True
      None -> Right False)
    \case
      -- NOTE: The only reason why we keep these unmerged is that we actually
      -- expect there to be only a single DataAlt for each constructor anyway.
      -- That is, they are already merged. The 'Alt' data type only exists to
      -- merge default branches before evaluation of the branch.
      Left _ -> NoStrategy
      Right True -> SimpleStrategy \cases
        guard (DEFAULT true) (DEFAULT false) -> do
          DEFAULT $ mrgIte guard true false
        _ _ _ -> impossible
      Right False -> SimpleStrategy \_ true _ -> true

-- | Case-of on data constructor alternatives.
caseCon
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => Env
  -> CoreExpr
  -> CoreBndr
  -> [CoreAlt]
  -> Eff es WHNF
caseCon env scrut bndr alts = do
  -- First we force the scrutinee.
  scrut' <- evaluate env scrut

  -- Split the default pattern, if any.
  let (alts', def) = GHC.findDefault alts

  -- We start by grouping values that take the same path. This way, we will
  -- only evaluate the right-hand-side of each alternative at most once.
  let grouped = merge do
        value <- scrut'
        lift $ match value alts'

  -- Evaluate the grouped alternatives.
  unmerged <- for grouped $ branch env bndr def

  -- Join the branches and make them shareable.
  share $ join unmerged

-- | Match a value to possibly many alternatives.
--
-- The goal of these alternatives is group values that take the same path. This
-- way, we will only evaluate the right-hand-side of each alternative at most
-- once.
--
-- WARNING: The given alternatives are expected to be stripped from the default
-- case.
match :: Value 'Shared -> [CoreAlt] -> Union Alt
match value alts = do
  let def = pure $ DEFAULT (mergeable $ pure value)
  foldlBy def alts \acc (GHC.Alt ac bndrs rhs) -> case (value, ac) of
    -- Match a enumeration constructor to a DataCon if they originate from the
    -- same TyCon.
    (Con (EnumCon tag tc), GHC.DataAlt dc) | tc == dataConTyCon dc -> do
      -- Get the tag of the data constructor and create the branch
      -- condition.
      let tag' = fromIntegral $ dataConTagZ dc
      let guard = tag .== tag'

      -- Construct the alternative and create the branch.
      let alt = pure $ DataAlt dc [] rhs
      mrgIte guard alt acc

    -- Match the data constructor.
    (Con (DataCon dc args), GHC.DataAlt dc')
      -- If they match exactly, we return just the alternative.
      | dc == dc' -> do
        let bndrs' = zip (filter isId bndrs) $ toList args
        pure $ DataAlt dc bndrs' rhs
      -- They don't match exactly, but we are matching the correct type so we
      -- return the accumulator.
      | dataConTyCon dc == dataConTyCon dc' -> acc

    -- If no match, this should result in undefined behaviour for all
    -- branches: the type does not match, so even default cannot match.
    _ -> pure None

-- | Evaluate an alternative.
branch
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => Env
  -- ^ The current variables in scope.
  -> CoreBndr
  -- ^ The case binder.
  -> Maybe CoreExpr
  -- ^ Default branch, if available.
  -> Alt
  -- ^ The alternative to evaluate.
  -> Eff es (WHNF' 'Mergeable)
branch env bndr def = \case
  -- Evaluate the data constructor alternative.
  DataAlt dc bndrs rhs -> do
    let tc = dataConTyCon dc
    let scrut' = pure $ Con case isEnumerationTyCon tc of
          True -> EnumCon (fromIntegral $ dataConTagZ dc) tc
          False -> DataCon dc $ fromList (snd <$> bndrs)
    thunk <- newIORef' $ WHNF scrut'
    let env' = extendMany env $ (bndr, thunk) : bndrs
    evaluate' env' rhs

  -- Evaluate the default alternative, if a default pattern exists.
  DEFAULT scrut' | Just rhs <- def -> do
    scrut'' <- share scrut'
    thunk <- newIORef' $ WHNF scrut''
    let env' = extend env bndr thunk
    evaluate' env' rhs

  -- No match, so we get 'UndefinedBehaviour' for this branch.
  _ -> pure mkUndefinedBehaviour

-- | Evaluate a case expressions that scrutinises a GHC primitive.
--
-- The symbolic evaluator does not directly support the GHC primitives. As such,
-- this will instead produce a fold of the alternatives as dictated by a helper
-- function of which we call its CoreExpr.
caseLit
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => TH.Name
  -> Env
  -> CoreExpr
  -> CoreBndr
  -> [CoreAlt]
  -> Eff es WHNF
caseLit cmpName env scrut bndr alts = do
  -- Gather the literal fold function and the comparison function to use.
  let lookupIdTH = thNameToGhcName >=> lookupId
  litAltsId <- lookupIdTH 'Builtin.litAlts'
  cmpId <- lookupIdTH cmpName

  -- Gather all components to fold the literals.
  fun <- variable emptyEnv >=> force $ litAltsId
  cmp <- variable emptyEnv cmpId
  (pats, def) <- thunkLitAlts env bndr alts
  scrut' <- argument env scrut

  -- Perform the fold.
  foldM' @[] fun [cmp, pats, def, scrut'] apply

-- | Collect alternatives into a list of pairs '(GHC.Literal, CoreExpr)' as
-- a thunk. Additionally, we get the default as a thunk.
thunkLitAlts
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Prim :> es
  => HasThings :> es
  => THNameToGHCName :> es
  => Env
  -> CoreBndr
  -> [CoreAlt]
  -> Eff es (Thunk, Thunk)
  -- ^ (alternatives, default)
thunkLitAlts env bndr alts = do
  -- Split the default alternative.
  let (alts', def) = GHC.findDefault alts

  -- Collect the alternatives as a list of thunks.
  pats <- for alts' \case
    (GHC.Alt (GHC.LitAlt lit) [] rhs) -> do
      lit' <- newIORef' $ Thunk emptyEnv (GHC.Lit lit)
      rhs' <- newIORef' $ Thunk env (GHC.Lam bndr rhs)
      wrapTup2 (lit', rhs')
    _ -> throwError_ @SDoc "Unexpected non-literal in alternatives"
  pats' <- wrapList pats

  -- Get the default pattern as a thunk.
  def' <- newIORef' case def of
        Just rhs -> Thunk env (GHC.Lam bndr rhs)
        Nothing -> WHNF mkUndefinedBehaviour

  -- Return the patterns and the default.
  pure (pats', def')

-- | Convert a literal into a information preserving representation in the
-- symbolic evaluator.
--
-- Additionally, this returns the corresponding function 'Id' to convert this
-- literal into the original primitive and en 'Id' for an equality function.
--
-- Both functions require an embedding to be used.
literal
  :: Error SDoc :> es
  => GHC.Literal
  -> Eff es (Literal, TH.Name, TH.Name)
literal = \case
  GHC.LitNumber ty num -> do
    (size, convert, eq) <- case ty of
      -- TODO: The bitvector size should be related to the platform size.
      GHC.LitNumInt -> pure (64, 'Builtin.toInt#, 'Builtin.eqInt#)
      GHC.LitNumInt8 -> pure (8, 'Builtin.toInt8#, 'Builtin.eqInt8#)
      GHC.LitNumInt16 -> pure (16, 'Builtin.toInt16#, 'Builtin.eqInt16#)
      GHC.LitNumInt32 -> pure (32, 'Builtin.toInt32#, 'Builtin.eqInt32#)
      GHC.LitNumInt64 -> pure (64, 'Builtin.toInt64#, 'Builtin.eqInt64#)
      GHC.LitNumWord -> pure (64, 'Builtin.toWord#, 'Builtin.eqWord#)
      GHC.LitNumWord8 -> pure (8, 'Builtin.toWord8#, 'Builtin.eqWord8#)
      GHC.LitNumWord16 -> pure (16, 'Builtin.toWord16#, 'Builtin.eqWord16#)
      GHC.LitNumWord32 -> pure (32, 'Builtin.toWord32#, 'Builtin.eqWord32#)
      GHC.LitNumWord64 -> pure (64, 'Builtin.toWord64#, 'Builtin.eqWord64#)
      GHC.LitNumBigNat -> throwError_ @SDoc "TODO: support ByteArray# literal"

    lit' <- withSomeSNat size \(SNat @n) -> do
      -- TODO: This cannot fail. I guess this might not be the nicest way to
      -- do this... Ideally we construct a KnownNat already in its definition.
      Dict <- failWith @SDoc "Nat should be positive" $ posNat @n
      pure $ BitVec @n (fromInteger num)
    pure (lit', convert, eq)
  lit -> throwError_ @SDoc $ "Unsupported literal '" <> ppr lit <> "'"

-- | Build a primitive.
--
-- If the primitive is not saturated, we evaluate it. Otherwise, we return the
-- primitive as is.
primitive
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => PrimOp
  -> Arity
  -> Tsil Thunk
  -> Eff es WHNF
primitive op arity args = case arity of
  0 -> primitive' op $ toList args
  _ -> pure $ pure (Opr op arity args)

-- TODO: Not the pretties place to put this...
newtype Fresh where
  Fresh :: Int -> Fresh

fresh :: State Fresh :> es => Eff es Fresh
fresh = state @Fresh $ coerce \i -> (i, i + 1 :: Int)

primitive'
  :: forall es
   . Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => PrimOp
  -> [Thunk]
  -> Eff es WHNF
primitive' @es = \case
  IteOp -> PBool :-> PThunk :-> PThunk :-> RS PAny ## \guardR true false -> do
    unmerged <- for guardR \case
      Grisette.Con guard -> mergeable <$> force (if guard then true else false)
      guard -> do
        true' <- force true
        false' <- force false
        pure $ on (mrgIte guard) mergeable true' false'
    share $ join unmerged

  TagToEnumOp -> PAny :-> PBitVec :-> RS PAny ## pure .: \tcR tagR -> do
    tc <- tcR >>= \case
      Con (EnumCon _ tc) -> pure tc
      _ -> mkUndefinedBehaviour
    tag <- tagR >>= \(SomeBitVec @n tag) -> case eqT @n @64 of
      Just Refl -> pure tag
      _ -> mkUndefinedBehaviour
    pure $ Con (EnumCon tag tc)

  DataToTagOp -> PAny :-> RS PBitVec ## pure . (=<<) \case
    Con con -> case con of
      EnumCon tag _ -> pure $ SomeBitVec tag
      DataCon dc _ -> pure $ SomeBitVec @64 (fromIntegral $ dataConTagZ dc)
    _ -> mkUndefinedBehaviour
  RaiseOp -> PAny :-> RS PAny ## pure . mkBottom . Raise . mergeable

  UnreachableOp -> RS PAny ## pure mkUnreachable
  UndefinedBehaviourOp -> RS PAny ## pure mkUndefinedBehaviour

  UnsafeEqualityProofOp -> RS PAny ## do
    dc <- thNameToGhcName >=> lookupDataCon $ 'UnsafeRefl
    co <- newIORef' $ WHNF coercion
    pure $ pure (Con $ DataCon dc [co])

  -- Symbolic variable operations.
  -- TODO: These any's should to be unit types really..
  SymbolicPrimOp -> PPrimTy :-> PAny :-> RS PAny ## \primR sR -> do
    -- Join the 'Runtime' monads of both arguments.
    let argsR = liftA2 (,) primR sR
    for argsR \(prim, _s) -> do
      -- Get the type of the symbolic value and get evidence that indeed this
      -- type is supported.
      SomeLiteralType ty <- pure prim
      Dict <- pure $ evidence ty

      -- Construct a fresh symbolic variable
      Fresh idn <- fresh
      let var = sym $ Grisette.indexed (Grisette.identifier "x") idn

      -- Return the size bitvector.
      pure $ Lit (Literal ty var)
  HaltOp -> PAny :-> RS PAny ## \_ -> throwError_ @SDoc "'halt' was called!"
  ValidOp -> PBool :-> PAny :-> RS (PTuple2 PResult PAny) ## \boolean unit -> do
    let isValid = Grisette.onUnion @Union \case
          Left Bound -> Grisette.false
          Left Unreachable -> Grisette.true
          Left UndefinedBehaviour -> Grisette.false
          Left Raise {} -> Grisette.false
          Right value -> value
    let boolean' = isValid $ coerce boolean
    solution <- solve $ Grisette.symNot boolean'
    pure $ pure (pure solution, unit)
  SatisfiableOp -> PBool :-> PAny :-> RS (PTuple2 PResult PAny) ## \boolean unit -> do
    let isSat = Grisette.onUnion @Union \case
          Left Bound -> Grisette.false
          Left Unreachable -> Grisette.false
          Left UndefinedBehaviour -> Grisette.false
          Left Raise {} -> Grisette.false
          Right value -> value
    let boolean' = isSat $ coerce boolean
    solution <- solve boolean'
    pure $ pure (pure solution, unit)
  ConcreteOp -> PAny :-> PAny :-> RS (PTuple2 (PKnown PAny) PAny) ## \valueR world ->
    withWorld world <$> knownValue valueR

  -- Boolean operations.
  TrueOp -> RS PBool ## pure (pure Grisette.true)
  FalseOp -> RS PBool ## pure (pure Grisette.false)
  NotOp -> unary PBool ## pure . fmap symNot
  ImpliesOp -> binary PBool ## pure .: liftA2 symImplies
  AndOp -> binary PBool ## pure .: liftA2 (.&&)
  OrOp -> binary PBool ## pure .: liftA2 (.||)
  IffOp -> binary PBool ## pure .: liftA2 (.||)
  XorOp -> binary PBool ## pure .: liftA2 (./=)

  -- TODO: We should actually be forcing the coercion no? I think this is true
  -- actually for most of the primitives... Maybe it would be good to add in
  -- a type for it!
  -- Integer operations.
  IntToBitVecOp -> PInteger :-> PAny :-> PInteger :-> RS PBitVec ## \sizeR _co valueR -> do
    -- Join the 'Runtime' monads of both arguments.
    let argsR = liftA2 (,) sizeR valueR
    for argsR \(size, value) -> do
      -- Extract a concrete size.
      -- TODO: I guess we could support a cascading 'if then else' of concrete
      -- values? This might happen in some code involving existentials. Same for
      -- 'symbolicP' btw.
      size' <- case size of
        Grisette.Con size' -> pure size'
        _ -> throwError_ @SDoc "i2bv expects a concrete size"

      -- Ensure that it is a positive number.
      let err = "i2bv expects a positive size"
      SomeNat @n _ <- failWith @SDoc err $ someNatVal size'
      Dict <- failWith @SDoc err $ posNat @n

      -- Return the size bitvector.
      pure $ SomeBitVec @n (symFromIntegral value)
  IntNegOp -> unary PInteger ## pure . fmap negate
  IntAbsOp -> unary PInteger ## pure . fmap abs
  IntAddOp -> binary PInteger ## pure .: liftA2 (+)
  IntMulOp -> binary PInteger ## pure .: liftA2 (*)
  IntDivOp -> binary PInteger ## pure .: liftA2 div
  IntModOp -> binary PInteger ## pure .: liftA2 mod
  IntEqOp -> cmp PInteger ## pure .: liftA2 (.==)
  IntNeqOp -> cmp PInteger ## pure .: liftA2 (./=)
  IntLeOp -> cmp PInteger ## pure .: liftA2 (.<=)
  IntLtOp -> cmp PInteger ## pure .: liftA2 (.<)

  -- Bitvector operations.
  BitVecUToIntOp -> PBitVec :-> RS PInteger ## do
    pure . fmap \(SomeBitVec bv) -> symFromIntegral bv
  BitVecSToIntOp -> PBitVec :-> RS PInteger ## do
    pure . fmap \(SomeBitVec @n bv) -> do
      symFromIntegral $ bitCast @_ @(SymIntN n) bv
  BitVecSizeOp -> PBitVec :-> RS PInteger ## do
    pure . fmap \(SomeBitVec @n _) -> fromInteger $ natVal @n Proxy
  BitVecNotOp -> unary PBitVec ## pure . bvunary complement
  BitVecNegOp -> unary PBitVec ## pure . bvunary negate
  BitVecAndOp -> binary PBitVec ## pure .: bvbinary (.&.)
  BitVecOrOp -> binary PBitVec ## pure .: bvbinary (.|.)
  BitVecXorOp -> binary PBitVec ## pure .: bvbinary xorFoldingIdentical
  BitVecAddOp -> binary PBitVec ## pure .: bvbinary (+)
  BitVecMulOp -> binary PBitVec ## pure .: bvbinary (*)
  BitVecUDivOp -> binary PBitVec ## pure .: bvbinary div
  BitVecSDivOp -> binary PBitVec ## pure .: bvbinary (sbinary div)
  BitVecURemOp -> binary PBitVec ## pure .: bvbinary rem
  BitVecSRemOp -> binary PBitVec ## pure .: bvbinary (sbinary rem)
  BitVecShl -> binary PBitVec ## pure .: bvbinary symShift
  BitVecLShr -> binary PBitVec ## pure .: bvbinary symShiftNegated
  BitVecAShr -> binary PBitVec ## pure .: bvbinary (sbinary symShiftNegated)
  BitVecEqOp -> cmp PBitVec ## pure .: bvcompare (.==)
  BitVecNeqOp -> cmp PBitVec ## pure .: bvcompare (./=)
  BitVecULeOp -> cmp PBitVec ## pure .: bvcompare (.<=)
  BitVecSLeOp -> cmp PBitVec ## pure .: bvcompare (scompare (.<=))
  BitVecULtOp -> cmp PBitVec ## pure .: bvcompare (.<)
  BitVecSLtOp -> cmp PBitVec ## pure .: bvcompare (scompare (.<))
  BitVecConcatOp -> binary PBitVec ## \lhsR rhsR -> do
    -- Join the 'Runtime' monads of both arguments.
    let argsR = liftA2 (,) lhsR rhsR
    for argsR \(SomeBitVec @l lhs, SomeBitVec @r rhs) -> do
      SNat @n <- pure $ SNat @l %+ SNat @r
      -- SAFETY: Both bitvectors already have a positive size, thus their
      -- concatenation also has a positive size.
      Dict <- pure $ unsafeAxiom @(1 <= n)
      pure $ SomeBitVec (sizedBVConcat lhs rhs)
  BitVecZExtOp -> PInteger :-> PAny :-> PBitVec :-> RS PBitVec ## bvext (sizedBVZext Proxy)
  BitVecSExtOp -> PInteger :-> PAny :-> PBitVec :-> RS PBitVec ## bvext (sizedBVSext Proxy)
  BitVecSelectOp -> PInteger :-> PInteger :-> PAny :-> PAny :-> PBitVec :-> RS PBitVec ## \idxR widthR _co1 _co2 bvR -> do
    let argsR = liftA3 (,,) idxR widthR bvR
    for argsR \(idx, width, SomeBitVec @n bv) -> do
      (idx', width') <- case (idx, width) of
        (Grisette.Con idx', Grisette.Con width') -> pure (idx', width')
        _ -> throwError_ @SDoc "bvselect expects concrete indices"

      -- Ensure we have positive width.
      let err = "bvselect expects positive width"
      SomeNat @width _ <- failWith @SDoc err $ someNatVal width'
      Dict <- failWith @SDoc err $ posNat @width

      -- Ensure the index is not negative.
      let err' = "bvselect expects non-negative index"
      SomeNat @idx _ <- failWith @SDoc err' $ someNatVal idx'

      -- Ensure the slice is within the size.
      let err'' = "bvselect index + width exceeds bitvector size"
      SNat @sum <- pure $ SNat @idx %+ SNat @width
      Dict <- failWith @SDoc err'' $ leqNat @sum @n

      -- Perform the actual select.
      pure $ SomeBitVec (sizedBVSelect (Proxy @idx) (Proxy @width) bv)

  ArrayConstOp -> PPrimTy :-> PPrimTy :-> PAny :-> RS PArray ## \keyTyR valTyR valR -> do
    -- TODO: I think a 'Lit' 'PrimRep' is due...
    let valR' = valR >>= \case
          Lit lit -> pure lit
          _ -> mkUndefinedBehaviour
    let argsR = liftA3 (,,) keyTyR valTyR valR'
    -- TODO: Should I check that the value type matches the actual literal?
    for argsR \(SomeLiteralType @k keyTy, _, Literal @v valTy val) -> do
      -- Gather evidence required to perform the array operation.
      Dict <- pure $ evidence keyTy
      Dict <- pure $ evidence valTy

      -- Create the constant array.
      pure $ SomeArray (Grisette.Array.const @k @v val)

  -- TODO: I wonder if we should instead of throwing an error return UB if
  -- we hit this mismatch. I think these cases might be hit if we don't prune
  -- early enough...
  ArraySelectOp -> PArray :-> PAny :-> RS PAny ## \arrR keyR -> do
    let keyR' = keyR >>= \case
          Lit lit -> pure lit
          _ -> mkUndefinedBehaviour
    let argsR = liftA2 (,) arrR keyR'
    for argsR \(SomeArray @k @v arr, Literal keyTy key) -> do
      -- Gather evidence required to perform the array operation.
      let err = "aselect key mismatches array"
      Refl <- failWith @SDoc err $ eqLiteralType (literalType @k) keyTy

      -- Select the value out of the array and wrap it back into an expression.
      let val = Literal (literalType @v) $ Grisette.Array.select arr key
      pure $ Lit val
  ArrayStoreOp -> PArray :-> PAny :-> PAny :-> RS PArray ## \arrR keyR valR -> do
    let keyR' = keyR >>= \case
          Lit lit -> pure lit
          _ -> mkUndefinedBehaviour
    let valR' = valR >>= \case
          Lit lit -> pure lit
          _ -> mkUndefinedBehaviour
    let argsR = liftA3 (,,) arrR keyR' valR'
    for argsR \(SomeArray @k @v arr, Literal keyTy key, Literal valTy val) -> do
      -- Gather evidence required to perform the array operation.
      let err = "astore key mistmatches array"
      Refl <- failWith @SDoc err $ eqLiteralType (literalType @k) keyTy
      let err' = "astore value mistmatches array"
      Refl <- failWith @SDoc err' $ eqLiteralType (literalType @v) valTy

      -- Create the modified array.
      pure $ SomeArray (Grisette.Array.store arr key val)
  ArrayEqOp -> PArray :-> PArray :-> RS PBool ## \lhsR rhsR -> do
    let argsR = liftA2 (,) lhsR rhsR
    for argsR \(SomeArray lhs, SomeArray rhs) -> do
      let err = "array equality incompatible arrays"
      let tyL = literalTypeOf lhs
      let tyR = literalTypeOf rhs
      Refl <- failWith @SDoc err $ eqLiteralType tyL tyR
      pure $ lhs .== rhs
  ArrayTypeOp -> PArray :-> RS PPrimTy ## pure . fmap \(SomeArray arr) -> do
    SomeLiteralType $ literalTypeOf arr
  where
    infix 0 ##
    (##) = call

    unary ty = ty :-> RS ty
    binary ty = ty :-> ty :-> RS ty
    cmp ty = ty :-> ty :-> RS PBool

    bvunary
      :: (forall n. KnownPos n => bv n -> bv n)
      -> Runtime (SomeBitVec bv)
      -> Runtime (SomeBitVec bv)
    bvunary f = fmap \(SomeBitVec bv) -> SomeBitVec (f bv)

    bvbinary
      :: (forall n. KnownPos n => bv n -> bv n -> bv n)
      -> Runtime (SomeBitVec bv)
      -> Runtime (SomeBitVec bv)
      -> Runtime (SomeBitVec bv)
    bvbinary f = bindM2 (bvbinary' f)

    -- TODO: I feel these helpers could be a little bit nicer, but for now I
    -- guess it works.
    bvbinary'
      :: (forall n. KnownPos n => bv n -> bv n -> bv n)
      -> SomeBitVec bv
      -> SomeBitVec bv
      -> Runtime (SomeBitVec bv)
    bvbinary' f (SomeBitVec @l @_ lhs) (SomeBitVec @r @_ rhs) = case eqT @l @r of
      Just Refl -> pure $ SomeBitVec (f lhs rhs)
      Nothing -> mkUndefinedBehaviour

    xorFoldingIdentical
      :: KnownPos n
      => SymBitVec n
      -> SymBitVec n
      -> SymBitVec n
    xorFoldingIdentical lhs rhs
      | AsKey lhs == AsKey rhs = 0
      | otherwise = xor lhs rhs

    sbinary
      :: KnownPos n
      => (SymIntN n -> SymIntN n -> SymIntN n)
      -> SymBitVec n
      -> SymBitVec n
      -> SymBitVec n
    sbinary = toUnsigned .:. scompare

    bvext
      :: (forall l r. KnownPos l => KnownPos r => l <= r => bv l -> bv r)
      -> Runtime SymInteger
      -> WHNF
      -> Runtime (SomeBitVec bv)
      -> Eff es (Runtime (SomeBitVec bv))
    bvext f sizeR _co bvR = do
      let argsR = liftA2 (,) sizeR bvR
      for argsR $ uncurry (bvext' f)

    bvext'
      :: (forall l r. KnownPos l => KnownPos r => l <= r => bv l -> bv r)
      -> SymInteger
      -> SomeBitVec bv
      -> Eff es (SomeBitVec bv)
    bvext' f size (SomeBitVec @l bv) = do
      size' <- case size of
        Grisette.Con size' -> pure size'
        _ -> throwError_ @SDoc "i2bv expects a concrete size"

      -- Ensure that it is a positive number.
      let err = "bvext expects a positive size"
      SomeNat @r _ <- failWith @SDoc err $ someNatVal size'
      Dict <- failWith @SDoc err $ posNat @r

      let err' = "bvext constraint violation (l <= r)"
      Dict <- failWith @SDoc err' $ leqNat @l @r

      pure $ SomeBitVec (f @l @r bv)

    bvcompare
      :: (forall n. KnownPos n => bv n -> bv n -> SymBool)
      -> Runtime (SomeBitVec bv)
      -> Runtime (SomeBitVec bv)
      -> Runtime SymBool
    bvcompare f = bindM2 (bvcompare' f)

    bvcompare'
      :: (forall n. KnownPos n => bv n -> bv n -> SymBool)
      -> SomeBitVec bv
      -> SomeBitVec bv
      -> Runtime SymBool
    bvcompare' f (SomeBitVec @l @_ lhs) (SomeBitVec @r @_ rhs) = case eqT @l @r of
      Just Refl -> pure $ f lhs rhs
      Nothing -> mkUndefinedBehaviour

    scompare
      :: KnownPos n
      => (SymIntN n -> SymIntN n -> a)
      -> SymBitVec n
      -> SymBitVec n
      -> a
    scompare f = on f toSigned

    bindM2 f mx my = do
      x <- mx
      y <- my
      f x y

    knownValue
      :: Runtime (Value 'Shared)
      -> Eff es (Runtime (Maybe (Runtime (Value 'Shared))))
    knownValue valueR@(ExceptT union) = case union of
      Single (Right (Lit lit)) -> pure $ knownIf (concreteLiteral lit)
      Single (Right (Con (EnumCon tag _))) -> pure $ knownIf (isConTerm tag)
      Single (Right value) -> do
        worldTc <- thNameToGhcName >=> lookupTyCon $ ''Builtin.SymWorld
        knownIf <$> isConcrete worldTc value
      _ -> pure $ Nothing <$ valueR
      where
        knownIf isKnown = pure if isKnown then Just valueR else Nothing

    withWorld
      :: Runtime (Value 'Shared)
      -> Runtime (Maybe a)
      -> Runtime (Runtime (Maybe a), Runtime (Value 'Shared))
    withWorld world known = (\value -> (pure value, world)) <$> known

-- | Thunks that a concreteness check already visited.
type Visited = HashSet (StableName Thunk)

-- | Check that no symbolic input is reachable from the value.
--
-- The check never forces a thunk. It looks at evaluated values, and at the
-- free variables of closures that are not evaluated yet. A 'False' result
-- means that the value depends on a symbolic input, or that the check cannot
-- tell without evaluating more.
--
-- Only a 'Builtin.SymWorld' token can create a fresh symbolic input, so a value
-- that holds one below its head is not concrete. A token as the value itself
-- is a plain constant. A variable that is not in the local
-- environment is a global. Globals are closed top-level expressions that hold
-- no token, so they are concrete.
--
-- A thunk that the check visits a second time is concrete. This is sound: the
-- first visit still checks everything that the thunk can reach, and it stops
-- recursive bindings from making the check loop.
isConcrete :: Prim :> es => TyCon -> Value 'Shared -> Eff es Bool
isConcrete worldTc = evalState @Visited HashSet.empty . concreteValue worldTc

concreteValue
  :: Prim :> es
  => State Visited :> es
  => TyCon
  -> Value 'Shared
  -> Eff es Bool
concreteValue worldTc = \case
  Lit lit -> pure $ concreteLiteral lit
  Opr _op _arity args -> allM (concreteThunk worldTc) $ toList args
  Con (EnumCon tag tc) -> pure $ tc /= worldTc && isConTerm tag
  Con (DataCon dc args)
    | dataConTyCon dc == worldTc -> pure False
    | otherwise -> allM (concreteThunk worldTc) $ toList args
  Lam env bndr body -> concreteClosure worldTc env $ GHC.Lam bndr body

concreteThunk
  :: Prim :> es
  => State Visited :> es
  => TyCon
  -> Thunk
  -> Eff es Bool
concreteThunk worldTc thunk = do
  -- NOTE: We force the 'IORef' object itself to ensure the name is stable.
  name <- unsafeEff_ $ makeStableName $! thunk
  visited <- get @Visited
  case HashSet.member name visited of
    True -> pure True
    False -> do
      put $ HashSet.insert name visited
      readIORef' thunk >>= \case
        WHNF (ExceptT (Single (Right value))) -> concreteValue worldTc value
        WHNF _ -> pure False
        Thunk env expr -> concreteClosure worldTc env expr
        Ite {} -> pure False

concreteClosure
  :: Prim :> es
  => State Visited :> es
  => TyCon
  -> Env
  -> CoreExpr
  -> Eff es Bool
concreteClosure worldTc env expr = do
  let concreteFree var = maybe (pure True) (concreteThunk worldTc) $ lookup env var
  allM concreteFree $ GHC.exprFreeIdsList expr

concreteLiteral :: Literal -> Bool
concreteLiteral = \case
  Bool value -> isConTerm value
  Integer value -> isConTerm value
  BitVec value -> isConTerm value
  Array _ -> False

isConTerm :: Grisette.Solvable c t => t -> Bool
isConTerm = \case
  Grisette.Con _ -> True
  _ -> False

allM :: Monad m => (a -> m Bool) -> [a] -> m Bool
allM p = foldr (\x rest -> p x >>= \ok -> if ok then rest else pure False) (pure True)

-- | The primitives we support.
data PrimRep a where
  PBool :: PrimRep (Runtime SymBool)
  PInteger :: PrimRep (Runtime SymInteger)
  PBitVec :: PrimRep (Runtime (SomeBitVec SymBitVec))
  PArray :: PrimRep (Runtime SomeArray)
  PPrimTy :: PrimRep (Runtime SomeLiteralType)
  PAny :: PrimRep (Runtime (Value 'Shared))
  PThunk :: PrimRep Thunk
  PTuple2 :: PrimRep a -> PrimRep b -> PrimRep (Runtime (a, b))
  PResult :: PrimRep (Runtime SolverResult)
  PKnown :: PrimRep a -> PrimRep (Runtime (Maybe a))

instance Outputable (PrimRep a) where
  ppr = \case
    PBool -> "Bool"
    PInteger -> "Integer"
    PBitVec -> "BitVec ?"
    PArray -> "Array ? ?"
    PPrimTy -> "Primitive ?"
    PAny -> "?"
    PThunk -> "?"
    PTuple2 a b -> "(" <> ppr a <> ", " <> ppr b <> ")"
    PResult -> "Result"
    PKnown a -> "Known (" <> ppr a <> ")"

-- | Wrap a value of the given representation into a 'WHNF'.
wrap
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => PrimRep a
  -> a
  -> Eff es WHNF
wrap @es = \case
  PBool -> pure . fmap (Lit . Bool)
  PInteger -> pure . fmap (Lit . Integer)
  PBitVec -> pure . fmap \(SomeBitVec bv) -> Lit $ BitVec bv
  PArray -> pure . fmap \(SomeArray bv) -> Lit $ Array bv
  PPrimTy -> \value -> do
    -- The coercion argument.
    coercionT <- newIORef' $ WHNF coercion

    -- TODO: This is perhaps better fit as a helper function? It's a bit ugly
    -- as is...
    -- The main wrapping loop.
    let go :: LiteralType a -> Eff es (Value 'Shared)
        go ty = do
          (dc, args) <- case ty of
            BoolType -> pure ('Builtin.BoolType, [])
            IntegerType -> pure ('Builtin.IntegerType, [])
            BitVecType @n -> do
              -- Construct the size argument.
              let size = fromInteger $ natVal @n Proxy
              sizeT <- newIORef' $ WHNF (pure $ Lit (Integer size))

              -- The evidence for @1 <= n@. Like the coercion, nothing
              -- inspects it, but a pattern on 'Builtin.BitVecType' binds it,
              -- so it must be present for the later fields to line up.
              positiveT <- newIORef' $ WHNF coercion

              pure ('Builtin.BitVecType, [sizeT, positiveT])
            ArrayType keyTy valTy -> do
              key <- go keyTy
              val <- go valTy
              keyT <- newIORef' $ WHNF (pure key)
              valT <- newIORef' $ WHNF (pure val)
              pure ('Builtin.ArrayType, [keyT, valT])
          dc' <- thNameToGhcName >=> lookupDataCon $ dc
          let args' = fromList $ coercionT : args
          pure $ Con (DataCon dc' args')

    -- Construct the expression.
    for value \(SomeLiteralType ty) -> go ty
  PAny -> pure
  PThunk -> force
  PResult -> \value -> do
    let lookupDC = thNameToGhcName >=> lookupDataCon
    unknownDC <- lookupDC 'Builtin.Unknown
    noneDC <- lookupDC 'Builtin.None
    instanceDC <- lookupDC 'Builtin.Instance
    let f = Con . \case
          Satisfiable _ -> DataCon instanceDC []
          Unsatisfiable -> DataCon noneDC []
          Unknown -> DataCon unknownDC []
    pure $ fmap f value
  -- TODO: This tuple wrap is a bit bad as users might actually want to embed
  -- them. Instead, it would be better to define a custom (isomorphic) data type
  -- and use these in the few places necessary.
  PTuple2 a b -> \value -> do
    tupDC <- thNameToGhcName >=> lookupDataCon $ '(,)
    for value \(t1, t2) -> do
      t1' <- wrap a t1 >>= newIORef' . WHNF
      t2' <- wrap b t2 >>= newIORef' . WHNF
      let dc = DataCon tupDC [t1', t2']
      pure $ Con dc
  PKnown a -> \value -> do
    let lookupDC = thNameToGhcName >=> lookupDataCon
    notKnownDC <- lookupDC 'Builtin.NotKnown
    knownDC <- lookupDC 'Builtin.Known
    for value \case
      Nothing -> pure $ Con (DataCon notKnownDC [])
      Just x -> do
        x' <- wrap a x >>= newIORef' . WHNF
        pure $ Con (DataCon knownDC [x'])

-- | Unwrap a 'WHNF' into the given representation.
unwrap
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => PrimRep a
  -> Thunk
  -> Eff es a
unwrap ty thunk = case ty of
  PBool -> do
    whnf <- force thunk
    pure $ whnf >>= \case
      Lit (Bool value) -> pure value
      _ -> mkUndefinedBehaviour
  PInteger -> do
    whnf <- force thunk
    pure $ whnf >>= \case
      Lit (Integer value) -> pure value
      _ -> mkUndefinedBehaviour
  PBitVec -> do
    whnf <- force thunk
    pure $ whnf >>= \case
      Lit (BitVec value) -> pure $ SomeBitVec value
      _ -> mkUndefinedBehaviour
  PArray -> do
    whnf <- force thunk
    pure $ whnf >>= \case
      Lit (Array value) -> pure $ SomeArray value
      _ -> mkUndefinedBehaviour
  PPrimTy -> do
    -- Lookup the possible data constructors in the value.
    let lookupDC = thNameToGhcName >=> lookupDataCon
    boolDC <- lookupDC 'Builtin.BoolType
    intDC <- lookupDC 'Builtin.IntegerType
    bvDC <- lookupDC 'Builtin.BitVecType
    arrDC <- lookupDC 'Builtin.ArrayType

    -- TODO: This is ugly. Perhaps it's better as a helper function outside of
    -- this scope...
    let go thunk' = do
          whnf <- force thunk'
          nested <- for whnf \case
            Con (DataCon dc args)
              | dc == boolDC
              , [_co] <- args -> pure $ pure (SomeLiteralType BoolType)
              | dc == intDC
              , [_co] <- args -> pure $ pure (SomeLiteralType IntegerType)
              | dc == bvDC
              , [_co, sizeT, _pos] <- args -> do
                sizeR <- unwrap PInteger sizeT
                for sizeR \size -> do
                  -- Get a concrete size.
                  size' <- case size of
                    Grisette.Con size' -> pure size'
                    _ -> throwError_ @SDoc "bitvector type expects a concrete size"

                  -- Ensure that it is a positive number.
                  let err = "bitvector type expects a positive size"
                  SomeNat @n _ <- failWith @SDoc err $ someNatVal size'
                  Dict <- failWith @SDoc err $ posNat @n

                  pure $ SomeLiteralType (BitVecType @n)
              | dc == arrDC
              , [_co, keyT, valT] <- args -> do
                keyR <- unwrap PPrimTy keyT
                valR <- unwrap PPrimTy valT
                let arr (SomeLiteralType key) (SomeLiteralType val) = do
                      SomeLiteralType (ArrayType key val)
                pure $ liftA2 arr keyR valR
            _ -> pure mkUndefinedBehaviour
          pure $ join nested

    go thunk
  PAny -> force thunk
  PThunk -> pure thunk
  PTuple2 a b -> do
    tupDC <- thNameToGhcName >=> lookupDataCon $ '(,)
    whnf <- force thunk
    nested <- for whnf \case
      Con (DataCon dc args)
        | dc == tupDC
        , [t1, t2] <- args -> do
          t1' <- unwrap a t1
          t2' <- unwrap b t2
          pure $ pure (t1', t2')
      _ -> pure mkUndefinedBehaviour
    pure $ join nested
  PResult -> throwError_ @SDoc "No primitive operation unwraps a 'Result'."
  PKnown _ -> throwError_ @SDoc "No primitive operation unwraps a 'Known'."

-- | Representation of a primitive function.
--
-- A primitive function is always of the form
-- '(Runtime a -> Runtime b -> ... Eff es (Runtime n))'
-- , with the polymorphic arguments being primitives. This data type allows us
-- to define such a function 'a :-> b :-> ... RS n'
data FunRep es a where
  (:->) :: PrimRep a -> FunRep es b -> FunRep es (a -> b)
  RS :: PrimRep b -> FunRep es (Eff es b)

infixr 1 :->

instance Outputable (FunRep es a) where
  ppr = \case
    funTy :-> argTy -> ppr funTy <+> "->" <+> ppr argTy
    RS resTy -> ppr resTy

-- | Apply a function of the supplied representation to the given number of
-- arguments.
--
-- The number of arguments is expected to match the function exactly. A mismatch
-- will result in an error throw.
call
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => Error SDoc :> es
  => Error SolverError :> es
  => HasThings :> es
  => Prim :> es
  => Solver :> es
  => State Global :> es
  => State Fresh :> es
  => THNameToGHCName :> es
  => FunRep es a
  -> a
  -> [Thunk]
  -> Eff es WHNF
call ty spine args = case ty of
  argTy :-> resTy -> do
    (arg, args') <- case args of
      arg : args' -> pure (arg, args')
      [] -> throwError_ @SDoc "Expected argument for function call"
    arg' <- unwrap argTy arg
    let result = spine arg'
    call resTy result args'
  RS resTy -> do
    unless (null args) do
      throwError_ @SDoc "Got argument for non-function call"
    result <- spine
    wrap resTy result

-- TODO: These should probably live adjacent to the type definition. We should
-- remove the current definition of outputable on these types and replace it
-- with a call to 'ppr . With emptyThunks'
instance Outputable (With Thunks Thunk) where
  ppr (With (Thunks _next thunks) thunk) = do
    -- TODO: Does it make sense to do 'unsafeDupablePerformIO'?
    -- NOTE: We force the 'IORef' object itself to ensure the name is stable.
    let name = unsafePerformIO $ makeStableName $! thunk
    case HashMap.lookup name thunks of
      Just (idn, _) -> "@" <> ppr idn
      Nothing -> "@?"

instance Outputable (With Thunks ThunkKind) where
  ppr (With thunks kind) = case kind of
    WHNF whnf -> ppr $ With thunks whnf
    Thunk env expr -> sep
      [ ppr $ With thunks env
      , ppr expr
      ]
    Ite guard true false -> hang "ite" 2 $ sep
      [ text $ show guard
      , ppr $ With thunks true
      , ppr $ With thunks false
      ]

instance Outputable (With Thunks a) => Outputable (With Thunks (Runtime a)) where
  ppr (With thunks whnf) = pprRuntime (ppr . With thunks) whnf

instance Outputable (With Thunks (Value 'Shared)) where
  ppr (With thunks value) = case value of
    Lit lit -> ppr lit
    Opr op _arity args -> do
      let args' = ppr . With thunks <$> toList args
      hang (ppr op) 2 $ sep args'
    Con con -> ppr $ With thunks con
    Lam env bndr body -> sep
      [ ppr $ With thunks env
      , ppr $ GHC.Lam bndr body
      ]

instance Outputable (With Thunks (Constructor 'Shared)) where
  ppr (With thunks con) = case con of
    DataCon dc args -> do
      let args' = ppr . With thunks <$> toList args
      hang (ppr dc) 2 $ sep args'
    -- TODO: This tag print is bad, should give it an 'Outputable' instance.
    EnumCon tag tc -> sep ["tagToEnum#", ppr tc, text (show tag)]

instance Outputable (With Thunks Env) where
  ppr (With thunks (Env env)) = ppr $ ppr . With thunks <$> env

pprRuntime :: (a -> SDoc) -> Runtime a -> SDoc
pprRuntime @a f rt = do
  let inner _ = \case
        Left bottom -> ppr bottom
        Right value -> f value
  let value = coerce @_ @(Union (Either Bottom a)) rt
  pprUnion inner id value

pprUnion
  :: ((SDoc -> SDoc) -> a -> SDoc)
  -> (SDoc -> SDoc)
  -> Union a
  -> SDoc
pprUnion inner addParens = \case
  Single value -> inner addParens value
  If scrut true false -> do
    -- Pretty print branches.
    let true' = pprUnion inner parens true
    let false' = pprUnion inner parens false

    -- Hange the branches below an if-then-else.
    addParens . hang "ite" 2 $ vcat
      [ text $ show scrut
      , true'
      , false'
      ]

-- | A pair object, with the intent to allow pretty printing of an object under
-- the given environment.
data With env a where
  With :: env -> a -> With env a

-- | A number of thunks.
--
-- The main purpose is to perform a pretty print that can list all thunks.
data Thunks where
  Thunks
    -- | The next identifier for the thunk name.
    :: !Int
    -- | The mapping from a 'Thunk' object to an identifier and its inner value.
    -> !(HashMap (StableName Thunk) (Int, ThunkKind))
    -> Thunks

instance Outputable Thunks where
  ppr thunks@(Thunks _ hm) = do
    let elems = sortBy (on compare fst) $ HashMap.elems hm
    let inner idn kind = "@" <> ppr idn <+> "=" <+> ppr (With thunks kind)
    vcat $ uncurry inner <$> elems

-- | Construct an empty list of thunks.
emptyThunks :: Thunks
emptyThunks = Thunks 0 HashMap.empty

-- | Collect the thunks present in the given value.
collectThunks :: CollectThunks a => Prim :> es => Thunks -> a -> Eff es Thunks
collectThunks thunks = execState thunks . collectThunks'

-- | Collect the thunks present in the given value.
class CollectThunks a where
  collectThunks'
    :: State Thunks :> es
    => Prim :> es
    => a
    -> Eff es ()

instance CollectThunks Env where
  -- Collect all thunks in the environment. Indeed the order of the thunk
  -- names depends on the ordering of the elements, this thus reveals
  -- non-determinism. There is no way around this however sadly.
  collectThunks' (Env env) = traverse_ collectThunks' $ NonDetUniqFM env

instance CollectThunks Thunk where
  collectThunks' thunk = do
    -- TODO: This stable name collection should be an effect! Actually,
    -- if we don't expose the 'Thunks' data structure directly, I think
    -- non-determinism is not broken. We should report on this if we end up
    -- choosing for this!
    -- Fetch the current thunk name and thunk collection.
    -- NOTE: We force the 'IORef' object itself to ensure the name is stable.
    name <- unsafeEff_ $ makeStableName $! thunk
    Thunks next thunks <- get

    -- Check if we already collected this entry. If not, we read the thunk and
    -- create a new hashmap.
    let alter = Comp1 . Comp1 . \case
          Just _ -> pure Nothing
          Nothing -> do
            kind <- readIORef' thunk
            pure $ Just (kind, Just (next, kind))
    thunksM <- unComp1 . unComp1 $ HashMap.alterF alter name thunks

    -- If the thunk was indeed not added yet, we also need to recursively
    -- traverse the thunks it contains.
    for_ thunksM \(kind, thunks') -> do
      put $ Thunks (next + 1) thunks'
      collectThunks' kind

instance CollectThunks ThunkKind where
  collectThunks' = \case
    WHNF whnf -> collectThunks' whnf
    Thunk env _ -> collectThunks' env
    Ite _guard true false -> do
      collectThunks' true
      collectThunks' false

instance CollectThunks WHNF where
  collectThunks' = traverse_ \case
    Lit _lit -> pure ()
    Opr _op _arity args -> for_ args collectThunks'
    Con con -> collectThunks' con
    Lam env _bndr _body -> collectThunks' env

instance CollectThunks (Constructor 'Shared) where
  collectThunks' = \case
    EnumCon _tag _tc -> pure ()
    DataCon _dc args -> for_ args collectThunks'

-- TODO: Should these be part of the warp/unwrap? Probably yes? I'll do this at
-- some point (probably will need them for the 'Sym' monad anyway.)!
wrapList
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => HasThings :> es
  => Prim :> es
  => THNameToGHCName :> es
  => [Thunk]
  -> Eff es Thunk
wrapList thunks0 = do
  let lookupDC = thNameToGhcName >=> lookupDataCon
  nilDC <- lookupDC '[]
  consDC <- lookupDC '(:)
  let go thunks = do
        dc <- case thunks of
          [] -> pure $ DataCon nilDC []
          t : ts -> do
            ts' <- go ts
            pure $ DataCon consDC [t, ts']
        newIORef' $ WHNF (pure $ Con dc)
  go thunks0

wrapTup2
  :: Error (LookupError Name) :> es
  => Error (LookupError TH.Name) :> es
  => HasThings :> es
  => Prim :> es
  => THNameToGHCName :> es
  => (Thunk, Thunk)
  -> Eff es Thunk
wrapTup2 (t1, t2) = do
  -- TODO: Little bit silly, but my syntax highlighter fails on this TH name.
  -- Not sure if we can do something with that? I moved it to the bottom so
  -- everything is readable for now...
  tupDC <- thNameToGhcName >=> lookupDataCon $ '(,)
  let dc = DataCon tupDC [t1, t2]
  newIORef' $ WHNF (pure $ Con dc)
