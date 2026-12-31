module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_recovery.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.kernel_bijective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- Compatibility with the explicit composition isomorphism used for base change. -/
theorem bigJFixed_kernel_comp {M N Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hN : IsDeligneMumford N) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom N M)
    (t : StackInGroupoids.Hom M Y) {u : StackInGroupoids.Hom N Y} (ε : Cell(N, Y; g.vcomp t, u))
    (A : D[Y]) :
    let e := (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε
    (dmStackDerivedPullback g hM hN).map (dualPullback hY hM t A) ≫ dualPullback hM hN g _ =
      e.hom.app (complexDual A) ≫ dualPullback hY hN u A ≫ complexDualMap (e.hom.app A) := by
  let : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  let : MonoidalClosed D[N] := derivedSheafMonoidalClosedData Ret[N]
  let : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  let : (dmStackDerivedPullback t hY hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t hY hM)
  let : (dmStackDerivedPullback g hM hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hN)
  let : (dmStackDerivedPullback u hY hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism u hY hN)
  let : (dmStackDerivedPullback (g.vcomp t) hY hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (g.vcomp t) hY hN)
  have : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  have : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  have : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  have : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  have : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  have : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  let : (ringedToposTotalLeftPullback Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism (g.vcomp t) hY hN)).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism (g.vcomp t) hY hN)).toLaxMonoidal
  let : (ringedToposTotalLeftPullback Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism u hY hN)).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism u hY hN)).toLaxMonoidal
  let : (ringedToposTotalLeftPullback Ret[Y] Ret[M]
      (inducedEtaleRingedToposMorphism t hY hM)).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[M]
      (inducedEtaleRingedToposMorphism t hY hM)).toLaxMonoidal
  let : (ringedToposTotalLeftPullback Ret[M] Ret[N]
      (inducedEtaleRingedToposMorphism g hM hN)).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[M] Ret[N]
      (inducedEtaleRingedToposMorphism g hM hN)).toLaxMonoidal
  let : (ringedToposTotalLeftPullback Ret[Y] Ret[N]
      ((inducedEtaleRingedToposMorphism t hY hM).comp
        (inducedEtaleRingedToposMorphism g hM hN))).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      ((inducedEtaleRingedToposMorphism t hY hM).comp
        (inducedEtaleRingedToposMorphism g hM hN))).toLaxMonoidal
  let : (dmStackDerivedPullback t hY hM).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[M]
      (inducedEtaleRingedToposMorphism t hY hM)).toLaxMonoidal
  let : (dmStackDerivedPullback g hM hN).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[M] Ret[N]
      (inducedEtaleRingedToposMorphism g hM hN)).toLaxMonoidal
  let : (dmStackDerivedPullback u hY hN).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism u hY hN)).toLaxMonoidal
  let : (dmStackDerivedPullback (g.vcomp t) hY hN).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism (g.vcomp t) hY hN)).toLaxMonoidal
  have htwo : NatTrans.IsMonoidal (dmEtaleDerivedTwoMorphism hY hN ε).hom :=
    CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_monoidal_naturality
      (etaleRingedToposTwoCellIso hY hN ε)
  have hcompIso : NatTrans.IsMonoidal (dmDerivedPullbackCompIso t g hY hM hN).hom := by
    rw [dmDerivedPullbackCompIso_eq, Iso.trans_hom]
    have h1 := CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_monoidal_naturality
        (etaleRingedToposCompositionIso t g hY hM hN)
    have h2 := CategoryTheory.Sheaf.totalPullbackCompositionComparison_monoidal_naturality
        (inducedEtaleRingedToposMorphism t hY hM) (inducedEtaleRingedToposMorphism g hM hN)
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _
      (pullback_symmetric_monoidal Ret[Y] Ret[N]
        ((inducedEtaleRingedToposMorphism t hY hM).comp
          (inducedEtaleRingedToposMorphism g hM hN))).toLaxMonoidal _ _ h1 h2
  let e : dmStackDerivedPullback t hY hM ⋙ dmStackDerivedPullback g hM hN ≅
      dmStackDerivedPullback u hY hN :=
    (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε
  have hcompIsoInv : NatTrans.IsMonoidal (dmDerivedPullbackCompIso t g hY hM hN).inv := inferInstance
  have : NatTrans.IsMonoidal e.hom := by
    show NatTrans.IsMonoidal ((dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫
      dmEtaleDerivedTwoMorphism hY hN ε).hom
    rw [Iso.trans_hom]
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcompIsoInv _
  dsimp only
  rw [dualPullback_eq, dualPullback_eq, dualPullback_eq, Category.assoc _ _ (complexDualMap _)]
  exact bigJFixed_dual_comp_general _ _ _ e A
end HodgeAtoms.Stack
