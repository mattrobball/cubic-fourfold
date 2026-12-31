module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A pure-relative-dimension chart over a locally Noetherian atlas of an integral closed
substack. -/
@[blueprint "flat_pullback_component_chart_exists"]
theorem flat_pullback_component_chart_exists
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (V : IntegralClosedSubstack Y) :
    ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.W.toStack),
      IsLocallyNoetherian T ∧
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t ∧
      topologicalKrullDim T = V.dimension ∧
      let tY : StackInGroupoids.Hom (schemeStack T) Y.X :=
        t.vcomp (V.W.inclusionOver Y).left
      ∃ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left tY)),
        IsLocallyNoetherian U ∧
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        PureRelativeDimension n
          (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))) := by
  obtain ⟨T, t, htEtale, htSurjective⟩ := V.etaleAtlas_exists
  have hVprops := closedSubstack_inherits_stack_properties Y V
  obtain ⟨hVdm, _hVsep, hVft⟩ := hVprops
  have hEtaleToSmooth : ∀ {F : SchPseudofunctor.{u}} {U' : Scheme.{u}}
      (q : (schemeStack U').toSchPseudofunctor.StrongTrans F),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := by
    intro F U' q ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun T' t' => ?_⟩
    obtain ⟨R, π, hπ⟩ := h3 T' t'
    exact ⟨R, π, by have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; infer_instance⟩
  obtain ⟨_, A0, _hqc, hlft0⟩ := hVft
  let AT : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    { U := T
      map := t
      isSmooth := hEtaleToSmooth t htEtale
      isSurjective := htSurjective }
  have hlftT : LocallyOfFiniteType
      ((V.W.toStackOver Y).str
        ((t.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) :=
    finite_type_atlas_lft_transfer _ hVdm.isAlgebraicStack A0 AT hlft0
  have hTnoetherian : IsLocallyNoetherian T :=
    LocallyOfFiniteType.isLocallyNoetherian
      ((V.W.toStackOver Y).str
        ((t.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))
  have hTdimension : topologicalKrullDim T = V.dimension :=
    V.dimension_eq_atlas T t htEtale htSurjective
  let tY : StackInGroupoids.Hom (schemeStack T) Y.X :=
    t.vcomp (V.W.inclusionOver Y).left
  obtain ⟨⟨U, p, hpEtale, hpSurjective⟩, hPureAll⟩ := hn T tY
  have hPure : PureRelativeDimension n
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY)))) :=
    hPureAll U p hpEtale hpSurjective
  obtain ⟨A0, _hAqc, hlftA0⟩ := hX.2.2.exists_atlas
  have hXlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X :=
    ⟨hX.2.2.isAlgebraicStack, A0, hlftA0⟩
  let W : StackOver T :=
    ⟨twoFibreProductStack f.left tY, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left tY⟩
  have hWlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack W := by
    simpa [W] using
      (stackBaseChange_locallyOfFiniteType f hXlft hY.1.isAlgebraicStack tY)
  let AU : SmoothAtlas W.X.toSchPseudofunctor :=
    { U := U
      map := p
      isSmooth := hEtaleToSmooth p hpEtale
      isSurjective := hpSurjective }
  have hlftU : LocallyOfFiniteType (W.atlasStr AU) :=
    (finite_type_atlas_criterion W hWlft.1).1.mpr hWlft AU
  let : IsLocallyNoetherian T := hTnoetherian
  have hUnoetherian : IsLocallyNoetherian U :=
    LocallyOfFiniteType.isLocallyNoetherian (W.atlasStr AU)
  exact ⟨T, t, hTnoetherian, htEtale, htSurjective, hTdimension,
    U, p, hUnoetherian, hpEtale, hpSurjective, hPure⟩

end HodgeAtoms.Stack
