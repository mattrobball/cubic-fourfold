module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_module_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import Mathlib.Algebra.Module.Projective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

public noncomputable section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

theorem finiteProjective_of_semilinear_sections {R S M N : Type*}
    [Ring R] [Ring S] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]
    (e : R ≃+* S) (g : M ≃+ N) (h : ∀ a x, g (a • x) = e a • g x)
    (hm : Module.Finite R M ∧ Module.Projective R M) :
    Module.Finite S N ∧ Module.Projective S N := by
  haveI := hm.1
  haveI := hm.2
  haveI : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  haveI : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv_symm e
  let l : M ≃ₛₗ[e.toRingHom] N := { g with map_smul' := h }
  exact ⟨Module.Finite.of_surjective l.toLinearMap l.surjective,
    Module.Projective.of_equiv l⟩

set_option backward.isDefEq.respectTransparency false in
theorem affineSlice_commRing_finiteProjective
    (X : StackInGroupoids.{0}) (hX : IsDeligneMumford X)
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hZ : IsAffineEtaleObject Z)
    (M : SheafOfModules.{1}
      (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)))
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf ((structureSheafCommRing X.toSchPseudofunctor).over Z)) M) :
    let R := (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op Z)
    let P := M.val.obj (op (Over.mk (𝟙 Z)))
    Module.Finite R P ∧ Module.Projective R P := by
  let T := Over.mk (𝟙 Z)
  let Q := (sliceForgetFunctor hX Z).obj T
  let W := (sliceChartFunctor hX Z).obj Q
  obtain ⟨_, ε, _⟩ := sliceSiteInverse hX Z
  let j : T ≅ W := (ε.app T).symm
  let N := (normalChartSliceModules hX Z).obj M
  have hN := (normalChartSliceModules_flf_and_equiv X hX Z).1 M hM
  have hQ : IsAffineEtaleObject Q := by
    obtain ⟨A, hA, i⟩ := hZ
    exact ⟨A, hA, i⟩
  have hfin := etaleAffineSectionsFiniteProjectiveCommRing
    (algebraicSpace_isDeligneMumford Z.V) N hN Q hQ
  obtain ⟨g, _, _, hg⟩ := exists_normalChartSliceModules_sections hX Z
  let O := (structureSheafCommRing X.toSchPseudofunctor).over Z
  let e := (((sheafToPresheaf _ _).mapIso
    (normalChartSliceStructureIso hX Z).symm).app (op Q)).commRingCatIsoToRingEquiv
  have hw := finiteProjective_of_semilinear_sections e (g M Q) (hg M Q) hfin
  exact finiteProjective_of_semilinear_sections
    (M := M.val.obj (op W)) (N := M.val.obj (op T))
    (O.obj.mapIso j.op).commRingCatIsoToRingEquiv
    (M.val.presheaf.mapIso j.op).addCommGroupIsoToAddEquiv
    (M.val.map_smul j.hom.op) hw

end HodgeAtoms.Stack
