module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_local_perfect_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.perfect_amplitude_zero_one.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_presentation_of_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.etale_local_perfect_presentation_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.affine_two_term_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.obstruction_family_assembly_from_dual_projection.perfect_tensor_bounds
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

universe u

/-- On an affine test, the pullback of a perfect complex of amplitude [0,1]
tensored with a quasi-coherent coefficient has no cohomology above degree one. -/
theorem affinePullbackTensorVanish {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (K : Der[X])
    (hK : perfectAmplitudeZeroOne X.toSchPseudofunctor
      ((etaleDerivedModuleEquivalence X hX).inverse.obj K))
    (T : Scheme.{u}) [IsAffine T] (g : StackInGroupoids.Hom (schemeStack T) X)
    (M : DifferentialStackModules (schemeStack T)) (hM : M.IsQuasicoherent)
    (i : ℤ) (hi : 1 < i) :
    ∀ z : 𝟙_ Der[schemeStack T] ⟶ (dmStackDerivedPullback g hX
      (schemeStack_isDeligneMumford T)).obj K ⊗
      (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) (-i)).obj M,
      z = 0 := by
  let hT := schemeStack_isDeligneMumford T
  let L := dmStackDerivedPullback g hX hT
  let e := etaleDerivedModuleEquivalence X hX
  let eT := etaleDerivedModuleEquivalence (schemeStack T) hT
  have hP := etaleLocalPerfectPresentation_pullback g hX hT (e.inverse.obj K) 0 1
    ((perfectAmplitudeZeroOne_iff _ _).mp hK)
  have hB := etaleLocalPerfectPresentation_of_iso (schemeStack T).toSchPseudofunctor
    _ _ 0 1 (eT.inverse.mapIso (L.mapIso (e.counitIso.app K))) hP
  let D := L.obj K ⊗
    (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) (-i)).obj M
  have h := etalePerfectTensorSingleBounds (schemeStack T) hT (L.obj K) 0 1 hB M hM (-i)
  haveI : D.IsGE (-i) :=
    (DerivedCategory.isGE_iff _ _).mpr fun n hn => (h n).2 (by omega)
  haveI : D.IsLE (-i + 1) :=
    (DerivedCategory.isLE_iff _ _).mpr fun n hn => (h n).2 (by omega)
  exact affine_schemeStack_derivedHom_twoTerm_eq_zero T D (-i) (by omega)
    (fun n _ _ => (h n).1)

end HodgeAtoms.Stack
