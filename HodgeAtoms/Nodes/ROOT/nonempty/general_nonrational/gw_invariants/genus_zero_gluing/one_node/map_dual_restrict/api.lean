module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_recovery.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_iso_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.identity_comparison_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

/-- The restriction of the dual counit composite to a section is the dual of the value at the
section followed by the given map out of the dual of the direct image. -/
theorem mapDualRestrict
    {Y : Scheme.{0}} {M U : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hU : IsDeligneMumford U) (π : StackInGroupoids.Hom U M)
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (s : StackInGroupoids.Hom M U)
    (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
    {t : StackInGroupoids.Hom M (schemeStack Y)} (ε : Cell(M, schemeStack Y; s.vcomp F, t))
    (K : D[schemeStack Y]) {Z : D[M]}
    (f : complexDual ((R*(π,hM,hU)).obj
      ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) ⟶ Z)
    [hχ : IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj
      ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))))] :
    let u := (dmEtaleDerivedTwoMorphism hM hM c ≪≫ dmDerivedPullbackCompIso π s hM hU hM).symm ≪≫
      dmDerivedPullbackIdentityIso M hM
    let w := (dmDerivedPullbackCompIso F s (SDM Y) hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism (SDM Y) hM ε
    let V := (dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)
    (dmStackDerivedPullback s hU hM).map
      (pullbackToDual hU (SDM Y) F K ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) ≫
        inv (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) ≫ (dmStackDerivedPullback π hM hU).map f) ≫
      u.hom.app Z = w.hom.app K ≫ pullbackToDual hM (SDM Y) t K ≫
        complexDualMap (mapValue hM hU (SDM Y) π F s c ε (complexDual K)) ≫ f := by
  intro u w V
  letI : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  letI : MonoidalClosed D[U] := derivedSheafMonoidalClosedData Ret[U]
  letI : MonoidalClosed D[schemeStack Y] := derivedSheafMonoidalClosedData Ret[schemeStack Y]
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (schemeStack Y).toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing U.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) (structureSheafCommRing M.toSchPseudofunctor : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  letI : (dmStackDerivedPullback π hM hU).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
  letI : (dmStackDerivedPullback s hU hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism s hU hM)
  letI : (dmStackDerivedPullback F (SDM Y) hU).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism F (SDM Y) hU)
  letI : (dmStackDerivedPullback t (SDM Y) hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t (SDM Y) hM)
  letI : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) hM hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism
      (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) hM hM)
  letI : (dmStackDerivedPullback (s.vcomp π) hM hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (s.vcomp π) hM hM)
  letI : (dmStackDerivedPullback (s.vcomp F) (SDM Y) hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (s.vcomp F) (SDM Y) hM)
  letI : (dmStackDerivedPullback π hM hU).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)).toLaxMonoidal
  letI : (dmStackDerivedPullback s hU hM).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism s hU hM)).toLaxMonoidal
  letI : (dmStackDerivedPullback F (SDM Y) hU).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism F (SDM Y) hU)).toLaxMonoidal
  letI : (dmStackDerivedPullback t (SDM Y) hM).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t (SDM Y) hM)).toLaxMonoidal
  letI : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) hM hM).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism
      (Pseudofunctor.StrongTrans.id M.toSchPseudofunctor) hM hM)).toLaxMonoidal
  letI : (dmStackDerivedPullback (s.vcomp π) hM hM).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (s.vcomp π) hM hM)).toLaxMonoidal
  letI : (dmStackDerivedPullback (s.vcomp F) (SDM Y) hM).LaxMonoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (s.vcomp F) (SDM Y) hM)).toLaxMonoidal
  letI : (dmStackDerivedPullback π hM hU).Monoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)).toMonoidal
  letI : (dmStackDerivedPullback s hU hM).Monoidal :=
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism s hU hM)).toMonoidal
  haveI htwoC : NatTrans.IsMonoidal (dmEtaleDerivedTwoMorphism hM hM c).hom :=
    CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_monoidal_naturality
      (etaleRingedToposTwoCellIso hM hM c)
  haveI hcompπs : NatTrans.IsMonoidal (dmDerivedPullbackCompIso π s hM hU hM).hom := by
    rw [dmDerivedPullbackCompIso_eq, Iso.trans_hom]
    haveI h1 := CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_monoidal_naturality
        (etaleRingedToposCompositionIso π s hM hU hM)
    haveI h2 := CategoryTheory.Sheaf.totalPullbackCompositionComparison_monoidal_naturality
        (inducedEtaleRingedToposMorphism π hM hU) (inducedEtaleRingedToposMorphism s hU hM)
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _
      (pullback_symmetric_monoidal Ret[M] Ret[M]
        ((inducedEtaleRingedToposMorphism π hM hU).comp
          (inducedEtaleRingedToposMorphism s hU hM))).toLaxMonoidal _ _ h1 h2
  haveI htwoComp : NatTrans.IsMonoidal
      (dmEtaleDerivedTwoMorphism hM hM c ≪≫ dmDerivedPullbackCompIso π s hM hU hM).hom := by
    rw [Iso.trans_hom]
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _
      (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (s.vcomp π) hM hM)).toLaxMonoidal
      _ _ htwoC hcompπs
  haveI htwoCompInv : NatTrans.IsMonoidal
      (dmEtaleDerivedTwoMorphism hM hM c ≪≫ dmDerivedPullbackCompIso π s hM hU hM).inv :=
    Iso.instIsMonoidalInvFunctor _
  haveI hidIso : NatTrans.IsMonoidal (dmDerivedPullbackIdentityIso M hM).hom :=
    dmDerivedPullbackIdentityIso_isMonoidal M hM
  haveI huMon : NatTrans.IsMonoidal u.hom := by
    show NatTrans.IsMonoidal (((dmEtaleDerivedTwoMorphism hM hM c ≪≫
      dmDerivedPullbackCompIso π s hM hU hM).symm ≪≫ dmDerivedPullbackIdentityIso M hM).hom)
    rw [Iso.trans_hom, Iso.symm_hom]
    infer_instance
  haveI hIdRefl : NatTrans.IsMonoidal (Iso.refl (dmStackDerivedPullback π hM hU)).hom := by
    change NatTrans.IsMonoidal (𝟙 (dmStackDerivedPullback π hM hU))
    infer_instance
  have hcomp : monoidalInternalDualComparison
        (dmStackDerivedPullback π hM hU ⋙ dmStackDerivedPullback s hU hM)
        ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) =
      (dmStackDerivedPullback s hU hM).map (monoidalInternalDualComparison
        (dmStackDerivedPullback π hM hU)
        ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        monoidalInternalDualComparison (dmStackDerivedPullback s hU hM)
          ((dmStackDerivedPullback π hM hU).obj
            ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) := by
    exact (HodgeAtoms.monoidalInternalDualCoherence (dmStackDerivedPullback π hM hU)
      (dmStackDerivedPullback π hM hU) (dmStackDerivedPullback s hU hM)
      ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))
      ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))
      (𝟙 _) (Iso.refl _)).2.2.1
  have hid : monoidalInternalDualComparison (𝟭 D[M])
        ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) = 𝟙 _ := by
    haveI hIdRefl1 : NatTrans.IsMonoidal (Iso.refl (𝟭 D[M])).hom := by
      change NatTrans.IsMonoidal (𝟙 (𝟭 D[M]))
      infer_instance
    exact (HodgeAtoms.monoidalInternalDualCoherence (𝟭 D[M]) (𝟭 D[M]) (𝟭 D[M]) _ _
      (𝟙 _) (Iso.refl _)).2.1
  have hiso : u.inv.app (complexDual ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        monoidalInternalDualComparison
          (dmStackDerivedPullback π hM hU ⋙ dmStackDerivedPullback s hU hM)
          ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) =
      complexDualMap (u.hom.app ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) := by
    have h := HodgeAtoms.monoidalInternalDualComparison_comp_iso
      (dmStackDerivedPullback π hM hU) (dmStackDerivedPullback s hU hM) (𝟭 D[M]) u
      ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))
    rwa [hid, Iso.symm_hom, Category.id_comp] at h
  have hS1 : u.inv.app (complexDual ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        (dmStackDerivedPullback s hU hM).map (dualPullback hM hU π ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        dualPullback hU hM s ((dmStackDerivedPullback π hM hU).obj ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) =
      complexDualMap (u.hom.app ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) := by
    have h := hiso
    rw [hcomp, monoidalInternalDualComparison_eq, monoidalInternalDualComparison_eq] at h
    rw [dualPullback_eq, dualPullback_eq]
    exact h
  have hstepA : (dmStackDerivedPullback s hU hM).map (dualPullback hM hU π ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        dualPullback hU hM s ((dmStackDerivedPullback π hM hU).obj ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) =
      u.hom.app (complexDual ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        complexDualMap (u.hom.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) := by
    have h := congrArg (fun φ => u.hom.app (complexDual ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫ φ) hS1
    simp only [← Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
      Category.id_comp] at h
    exact h
  have hstepB : (dmStackDerivedPullback s hU hM).map (dualPullback hM hU π ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        dualPullback hU hM s ((dmStackDerivedPullback π hM hU).obj ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        complexDualMap (u.inv.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) =
      u.hom.app (complexDual ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) := by
    simp only [← Category.assoc]
    rw [hstepA, Category.assoc, ← complexDualMap_comp]
    simp only [← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app, complexDualMap_id,
      CategoryTheory.Functor.id_obj, Category.comp_id]
  have hC : dualPullback hU hM s ((dmStackDerivedPullback π hM hU).obj ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        complexDualMap (u.inv.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) =
      (dmStackDerivedPullback s hU hM).map (inv (dualPullback hM hU π ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))))) ≫
        u.hom.app (complexDual ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) := by
    rw [← hstepB, ← Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have hUinv : u.inv.app ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) =
      (dmDerivedPullbackIdentityIso M hM).inv.app ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) ≫
        (dmEtaleDerivedTwoMorphism hM hM c ≪≫
          dmDerivedPullbackCompIso π s hM hU hM).hom.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) := by
    show (((dmEtaleDerivedTwoMorphism hM hM c ≪≫
        dmDerivedPullbackCompIso π s hM hU hM).symm ≪≫
        dmDerivedPullbackIdentityIso M hM).inv.app ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) =
      (dmDerivedPullbackIdentityIso M hM).inv.app ((R*(π,hM,hU)).obj
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) ≫
        (dmEtaleDerivedTwoMorphism hM hM c ≪≫
          dmDerivedPullbackCompIso π s hM hU hM).hom.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app]
  have hWhom : w.hom.app (complexDual K) =
      (dmDerivedPullbackCompIso F s (SDM Y) hU hM).inv.app (complexDual K) ≫
        (dmEtaleDerivedTwoMorphism (SDM Y) hM ε).hom.app (complexDual K) := by
    show (((dmDerivedPullbackCompIso F s (SDM Y) hU hM).symm ≪≫
        dmEtaleDerivedTwoMorphism (SDM Y) hM ε).hom.app (complexDual K)) =
      (dmDerivedPullbackCompIso F s (SDM Y) hU hM).inv.app (complexDual K) ≫
        (dmEtaleDerivedTwoMorphism (SDM Y) hM ε).hom.app (complexDual K)
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rfl
  have hmapValue : mapValue hM hU (SDM Y) π F s c ε (complexDual K) =
      u.inv.app ((R*(π,hM,hU)).obj ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) ≫
        (dmStackDerivedPullback s hU hM).map ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) ≫
        w.hom.app (complexDual K) := by
    rw [mapValue_eq, mapEvaluation_eq, hUinv, hWhom]
    simp only [Category.assoc]
    rfl
  have hdualmap : complexDualMap (w.hom.app (complexDual K)) ≫
        complexDualMap ((dmStackDerivedPullback s hU hM).map ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        complexDualMap (u.inv.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) =
      complexDualMap (mapValue hM hU (SDM Y) π F s c ε (complexDual K)) := by
    rw [hmapValue]
    simp only [← complexDualMap_comp, Category.assoc]
  have hcomp2 : (dmStackDerivedPullback s hU hM).map (pullbackToDual hU (SDM Y) F K) ≫
        dualPullback hU hM s ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)) =
      w.hom.app K ≫ pullbackToDual hM (SDM Y) t K ≫
        complexDualMap (w.hom.app (complexDual K)) :=
    pullbackToDual_comp hU hM (SDM Y) s F ε K
  have hnat : (dmStackDerivedPullback s hU hM).map (complexDualMap ((adj(π,hM,hU)).counit.app
        ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        dualPullback hU hM s ((dmStackDerivedPullback π hM hU).obj ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) =
      dualPullback hU hM s ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)) ≫
        complexDualMap ((dmStackDerivedPullback s hU hM).map ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) :=
    dualPullback_naturality hU hM s _
  calc
    (dmStackDerivedPullback s hU hM).map
        (pullbackToDual hU (SDM Y) F K ≫ complexDualMap ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))) ≫
          inv (dualPullback hM hU π ((R*(π,hM,hU)).obj
            ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
          (dmStackDerivedPullback π hM hU).map f) ≫
        u.hom.app Z =
      (dmStackDerivedPullback s hU hM).map (pullbackToDual hU (SDM Y) F K) ≫
        (dmStackDerivedPullback s hU hM).map (complexDualMap ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        (dmStackDerivedPullback s hU hM).map (inv (dualPullback hM hU π ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))))) ≫
        (dmStackDerivedPullback s hU hM).map ((dmStackDerivedPullback π hM hU).map f) ≫
        u.hom.app Z := by
      simp only [Functor.map_comp, Category.assoc]
    _ = (dmStackDerivedPullback s hU hM).map (pullbackToDual hU (SDM Y) F K) ≫
        (dmStackDerivedPullback s hU hM).map (complexDualMap ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        (dmStackDerivedPullback s hU hM).map (inv (dualPullback hM hU π ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K))))) ≫
        u.hom.app (complexDual ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫ f := by
      rw [← Functor.comp_map, u.hom.naturality f]
      rfl
    _ = (dmStackDerivedPullback s hU hM).map (pullbackToDual hU (SDM Y) F K) ≫
        (dmStackDerivedPullback s hU hM).map (complexDualMap ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        dualPullback hU hM s ((dmStackDerivedPullback π hM hU).obj ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        complexDualMap (u.inv.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫ f := by
      slice_lhs 3 4 => rw [← hC]
      simp only [Category.assoc]
    _ = (dmStackDerivedPullback s hU hM).map (pullbackToDual hU (SDM Y) F K) ≫
        dualPullback hU hM s ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)) ≫
        complexDualMap ((dmStackDerivedPullback s hU hM).map ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        complexDualMap (u.inv.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫ f := by
      slice_lhs 2 3 => rw [hnat]
      simp only [Category.assoc]
    _ = w.hom.app K ≫ pullbackToDual hM (SDM Y) t K ≫
        complexDualMap (w.hom.app (complexDual K)) ≫
        complexDualMap ((dmStackDerivedPullback s hU hM).map ((adj(π,hM,hU)).counit.app
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫
        complexDualMap (u.inv.app ((R*(π,hM,hU)).obj
          ((dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)))) ≫ f := by
      slice_lhs 1 2 => rw [hcomp2]
      simp only [Category.assoc]
    _ = w.hom.app K ≫ pullbackToDual hM (SDM Y) t K ≫
        complexDualMap (mapValue hM hU (SDM Y) π F s c ε (complexDual K)) ≫ f := by
      rw [← hdualmap]
      simp only [Category.assoc]

end HodgeAtoms.Stack
