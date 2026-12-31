module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_padded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_character
import HodgeAtoms.Nodes.def.qrr_twisted_evaluation_cycle.stable_map_index_resolution_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.index_two
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex
public section
namespace HodgeAtoms.Stack
open scoped CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
open AlgebraicTopology.Singular
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Ret[" M "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M)

/-- On any common comparison stack the two central terms realize the
padded dual normal index of the chosen universal curve, with derived pullback
of the coefficient at each weight. -/
theorem bigJFixed_centre_weights
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    {W : Finset ℤ} (hw : 0 ∉ W) (ζ : ULift.{0} (Fin 1) →₀ ℤ) (hz : ζ ≠ 0)
    (V : W → DifferentialStackModules (schemeStack Y.scheme))
    (R : ∀ a, StableMapIndexResolution U hM (V a))
    {C : StackOver (Spec (CommRingCat.of ℂ))} (p : StackOver.Hom (stableMapDMRealization Y n β) C)
    (e : stableMapDMRealization Y n β = C) (hp : p = eqToHom (congrArg StackOver.toOver e))
    (E G : W → StackFiniteLocallyFreeModule C.X)
    (ha : ∀ a, Nonempty (stackFiniteLocallyFree_toEtale (PB p.left (E a)) ≅
      stackFiniteLocallyFree_toEtale (R a).EA))
    (hb : ∀ a, Nonempty (stackFiniteLocallyFree_toEtale (PB p.left (G a)) ≅
      stackFiniteLocallyFree_toEtale (R a).EB))
    {D : StackInGroupoids.{0}} (hD : IsDeligneMumford D) (inc : StackInGroupoids.Hom D C.X) :
    let γ := inc.vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left
    let F := dmStackDerivedPullback γ hM hD
    let κ := fun a : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(a.val • ζ))
    let B₁ := Function.extend κ G (fun _ => stackFiniteLocallyFree_zero _)
    let B₀ := Function.extend κ E (fun _ => stackFiniteLocallyFree_zero _)
    let π := inducedEtaleRingedToposMorphism U.proj hM U.isDeligneMumford
    let P := fun a => (dmStackDerivedPullback U.f (schemeStack_isDeligneMumford Y.scheme) U.isDeligneMumford).obj
      ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj (V a))
    let A := fun a => complexDual ((unboundedTotalDirectImage π).obj (P a))
    let Z := Function.extend κ A (fun _ => 0)
    ∀ i, ∃ K : CochainComplex (DifferentialStackModules D) ℤ,
      Two[K,PB inc (B₁ i),PB inc (B₀ i)] ∧
      Nonempty (DerivedCategory.Q.obj K ≅ F.obj (Z i)) := by
  intro γ F κ B₁ B₀ π P A Z
  refine bigJFixed_centre_padded hM p e hp κ (bigJFixed_central_character hw ζ hz).1 E G A ?_ hD inc
  intro a
  have hv := isFiniteLocallyFree_of_stableMapIndexResolution U (V a) (R a)
  obtain ⟨⟨v⟩, K, ⟨l,r,x,y,⟨b⟩,⟨c⟩⟩,⟨z⟩⟩ := bigJFixed_centre_two U hM (V a) hv (R a)
  let T := SheafOfModules.restrictScalars (structureSheafComparison (stableMapDMRealization Y n β).X).hom
  refine ⟨K,⟨l,r,x,y,⟨T.mapIso (hb a).some ≪≫ b⟩,⟨T.mapIso (ha a).some ≪≫ c⟩⟩, ?_⟩
  let := derivedSheafMonoidalClosedData Ret[(stableMapDMRealization Y n β).X]
  exact ⟨z ≪≫ (MonoidalClosed.internalHom.mapIso v.op).app _⟩

end HodgeAtoms.Stack
