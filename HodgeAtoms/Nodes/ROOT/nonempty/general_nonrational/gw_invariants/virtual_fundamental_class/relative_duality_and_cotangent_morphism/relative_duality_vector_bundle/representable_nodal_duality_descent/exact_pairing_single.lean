module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.EtaleTraceDualityBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (Ring[X])
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

set_option linter.style.haveILetI false in
/-- The internal-Hom dual of a finite locally free module placed in degree zero
forms an exact pairing with it in the small-étale derived category. -/
@[instance_reducible]
def exactPairingSingleFiniteLocallyFree {X : StackInGroupoids.{0}} (V : Mod[X])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V) :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    ExactPairing ((ihom ((Single[X]).obj V)).obj (𝟙_ _)) ((Single[X]).obj V) := by
  letI : MonoidalCategory (DerivedCategory.{1} (Mod[X])) :=
    derived_monoidal_structure (Ring[X])
  letI : MonoidalClosed (DerivedCategory.{1} (Mod[X])) :=
    derivedSheafMonoidalClosedData (Ring[X])
  let K : CochainComplex (Mod[X]) ℤ := (CochainComplex.singleFunctor (Mod[X]) 0).obj V
  have hKzero : ∀ i : ℤ, (i < (0 : ℤ) ∨ (0 : ℤ) < i) → Limits.IsZero (K.X i) := by
    intro i hi
    have hi0 : i ≠ 0 := by omega
    exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 V i hi0
  have hKfree : ∀ i : ℤ, (0 : ℤ) ≤ i → i ≤ (0 : ℤ) →
      SheafOfModules.isFiniteLocallyFree (Oet[X]) (K.X i) := by
    intro i hi1 hi2
    have hi : i = 0 := by omega
    subst hi
    exact hV
  letI hp : ExactPairing
      (DerivedCategory.Q.obj ((sheafCochainDual (Ring[X])).obj (Opposite.op K)))
      ((Single[X]).obj V) :=
    derivedQExactPairingOfBoundedFiniteLocallyFree (Ring[X]) K 0 0 hKzero hKfree
  haveI : IsIso (TauCeti.dualTensorIhom ((Single[X]).obj V)) :=
    TauCeti.isIso_dualTensorIhom_of_exactPairing
      (DerivedCategory.Q.obj ((sheafCochainDual (Ring[X])).obj (Opposite.op K)))
  haveI : IsIso ((TauCeti.dualTensorIhom ((Single[X]).obj V)).app ((Single[X]).obj V)) :=
    inferInstance
  exact TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := (Single[X]).obj V)

set_option linter.style.haveILetI false in
/-- For a finite locally free module `V` in degree zero, the monoidal internal-dual
comparison along any monoidal functor is an isomorphism. -/
theorem isIso_monoidalInternalDualComparison_single {X : StackInGroupoids.{0}} (V : Mod[X])
    (hV : SheafOfModules.isFiniteLocallyFree (Oet[X]) V)
    {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    {F : DerivedCategory.{1} (Mod[X]) ⥤ C} [F.Monoidal] :
    letI := derivedSheafMonoidalClosedData (Ring[X])
    IsIso (monoidalInternalDualComparison F ((Single[X]).obj V)) := by
  letI := derivedSheafMonoidalClosedData (Ring[X])
  letI := exactPairingSingleFiniteLocallyFree V hV
  exact monoidalInternalDualComparison_isIso F ((Single[X]).obj V)
    ((ihom ((Single[X]).obj V)).obj (𝟙_ _))

end HodgeAtoms
