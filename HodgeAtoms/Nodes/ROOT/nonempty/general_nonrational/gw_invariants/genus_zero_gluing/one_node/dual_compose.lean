module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import StacksFrontier.Algebra.Homology.InternalHomComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose_single_pairing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal

public section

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

/-- For a lax and oplax monoidal functor between closed monoidal categories, the comparison
of duals is natural in the source object of the internal Hom. -/
theorem dualPullbackMap_naturality_general {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] {P P' : C} (f : P ⟶ P') :
    F.map ((MonoidalClosed.pre f).app (𝟙_ C)) ≫ ((F.ihomComparison P).app (𝟙_ C) ≫
        (ihom (F.obj P)).map (Functor.OplaxMonoidal.η F)) =
      ((F.ihomComparison P').app (𝟙_ C) ≫
        (ihom (F.obj P')).map (Functor.OplaxMonoidal.η F)) ≫
        (MonoidalClosed.pre (F.map f)).app (𝟙_ D) := by
  rw [← Category.assoc, CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app,
    Category.assoc, ← (MonoidalClosed.pre (F.map f)).naturality (Functor.OplaxMonoidal.η F),
    ← Category.assoc]

/-- For a lax and oplax monoidal functor between closed braided monoidal categories, the map
from the image of an object to the dual of the image of its dual is the image of the
double-dual map followed by the comparison of duals at the dual. -/
theorem pullbackToDualMap_eq_map_doubleDualMap {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal] (A : C) :
    MonoidalClosed.curry (Functor.LaxMonoidal.μ F ((ihom A).obj (𝟙_ C)) A ≫
        F.map ((β_ ((ihom A).obj (𝟙_ C)) A).hom ≫ (ihom.ev A).app (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η F) =
      F.map (TauCeti.doubleDualMap A) ≫
        ((F.ihomComparison ((ihom A).obj (𝟙_ C))).app (𝟙_ C) ≫
          (ihom (F.obj ((ihom A).obj (𝟙_ C)))).map (Functor.OplaxMonoidal.η F)) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq,
    MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [CategoryTheory.Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
    CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc,
    TauCeti.whiskerLeft_doubleDualMap_comp_ev]

/-- For lax and oplax monoidal functors between closed braided monoidal categories and a
monoidal isomorphism from the composite functor to a third functor, the map from a pullback
to the dual of the pulled-back dual is compatible with composition. -/
theorem pullbackToDualMap_comp_general {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    [F.LaxMonoidal] [F.OplaxMonoidal] [G.LaxMonoidal] [G.OplaxMonoidal]
    [H.LaxMonoidal] [H.OplaxMonoidal]
    (θ : F ⋙ G ≅ H)
    (hμ : ∀ X Y : C, Functor.LaxMonoidal.μ (F ⋙ G) X Y ≫ θ.hom.app (X ⊗ Y) =
      (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ Functor.LaxMonoidal.μ H X Y)
    (hη : θ.hom.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η H =
      Functor.OplaxMonoidal.η (F ⋙ G))
    (A : C) :
    G.map (MonoidalClosed.curry (Functor.LaxMonoidal.μ F ((ihom A).obj (𝟙_ C)) A ≫
        F.map ((β_ ((ihom A).obj (𝟙_ C)) A).hom ≫ (ihom.ev A).app (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η F)) ≫
      ((G.ihomComparison (F.obj ((ihom A).obj (𝟙_ C)))).app (𝟙_ D) ≫
        (ihom (G.obj (F.obj ((ihom A).obj (𝟙_ C))))).map (Functor.OplaxMonoidal.η G)) =
    θ.hom.app A ≫
      MonoidalClosed.curry (Functor.LaxMonoidal.μ H ((ihom A).obj (𝟙_ C)) A ≫
        H.map ((β_ ((ihom A).obj (𝟙_ C)) A).hom ≫ (ihom.ev A).app (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η H) ≫
      (MonoidalClosed.pre (θ.hom.app ((ihom A).obj (𝟙_ C)))).app (𝟙_ E) := by
  apply MonoidalClosed.uncurry_injective
  have hL : MonoidalClosed.uncurry
      (G.map (MonoidalClosed.curry (Functor.LaxMonoidal.μ F ((ihom A).obj (𝟙_ C)) A ≫
          F.map ((β_ ((ihom A).obj (𝟙_ C)) A).hom ≫ (ihom.ev A).app (𝟙_ C)) ≫
          Functor.OplaxMonoidal.η F)) ≫
        ((G.ihomComparison (F.obj ((ihom A).obj (𝟙_ C)))).app (𝟙_ D) ≫
          (ihom (G.obj (F.obj ((ihom A).obj (𝟙_ C))))).map (Functor.OplaxMonoidal.η G))) =
      Functor.LaxMonoidal.μ (F ⋙ G) ((ihom A).obj (𝟙_ C)) A ≫
        (F ⋙ G).map ((β_ ((ihom A).obj (𝟙_ C)) A).hom ≫ (ihom.ev A).app (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η (F ⋙ G) := by
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [CategoryTheory.Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
      CategoryTheory.Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      CategoryTheory.Functor.LaxMonoidal.comp_μ, Functor.map_comp, Functor.comp_map,
      CategoryTheory.Functor.OplaxMonoidal.comp_η]
    simp only [Category.assoc, Functor.map_comp]
  have hR : MonoidalClosed.uncurry
      (θ.hom.app A ≫
        MonoidalClosed.curry (Functor.LaxMonoidal.μ H ((ihom A).obj (𝟙_ C)) A ≫
          H.map ((β_ ((ihom A).obj (𝟙_ C)) A).hom ≫ (ihom.ev A).app (𝟙_ C)) ≫
          Functor.OplaxMonoidal.η H) ≫
        (MonoidalClosed.pre (θ.hom.app ((ihom A).obj (𝟙_ C)))).app (𝟙_ E)) =
      Functor.LaxMonoidal.μ (F ⋙ G) ((ihom A).obj (𝟙_ C)) A ≫
        (F ⋙ G).map ((β_ ((ihom A).obj (𝟙_ C)) A).hom ≫ (ihom.ev A).app (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η (F ⋙ G) := by
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev, MonoidalCategory.whisker_exchange_assoc,
      ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    slice_lhs 1 2 => rw [← MonoidalCategory.tensorHom_def']
    slice_lhs 1 2 => rw [← hμ]
    slice_lhs 2 3 =>
      rw [← θ.hom.naturality ((β_ ((ihom A).obj (𝟙_ C)) A).hom ≫ (ihom.ev A).app (𝟙_ C))]
    simp only [Functor.id_obj]
    slice_lhs 3 4 => rw [hη]
  rw [hL, hR]

/-- The map from a pullback to the dual of the pulled-back dual is compatible with composition. -/
theorem pullbackToDual_comp {M N Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hN : IsDeligneMumford N) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom N M)
    (t : StackInGroupoids.Hom M Y) {u : StackInGroupoids.Hom N Y} (ε : Cell(N, Y; g.vcomp t, u))
    (A : D[Y]) :
    let e := (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε
    (dmStackDerivedPullback g hM hN).map (pullbackToDual hM hY t A) ≫ dualPullback hM hN g _ =
      e.hom.app A ≫ pullbackToDual hN hY u A ≫ complexDualMap (e.hom.app (complexDual A)) := by
  letI : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  letI : MonoidalClosed D[N] := derivedSheafMonoidalClosedData Ret[N]
  letI : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  letI : (dmStackDerivedPullback t hY hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t hY hM)
  letI : (dmStackDerivedPullback g hM hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hN)
  letI : (dmStackDerivedPullback u hY hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism u hY hN)
  letI : (dmStackDerivedPullback (g.vcomp t) hY hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism (g.vcomp t) hY hN)
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Y) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}), (modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).Additive :=
    fun φ => flatKFlatCochainPullbackMuCommAdditiveAux _ _ φ
  haveI : ∀ φ : RingedToposMorphism (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}), Functor.HasLeftDerivedFunctor
      ((modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    fun φ => (modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor M) : Sheaf _ CommRingCat.{1}) (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor N) : Sheaf _ CommRingCat.{1}) φ).choose_spec.2
  letI : (ringedToposTotalLeftPullback Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism (g.vcomp t) hY hN)).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism (g.vcomp t) hY hN)).toLaxMonoidal
  letI : (ringedToposTotalLeftPullback Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism u hY hN)).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism u hY hN)).toLaxMonoidal
  letI : (ringedToposTotalLeftPullback Ret[Y] Ret[M]
      (inducedEtaleRingedToposMorphism t hY hM)).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[M]
      (inducedEtaleRingedToposMorphism t hY hM)).toLaxMonoidal
  letI : (ringedToposTotalLeftPullback Ret[M] Ret[N]
      (inducedEtaleRingedToposMorphism g hM hN)).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[M] Ret[N]
      (inducedEtaleRingedToposMorphism g hM hN)).toLaxMonoidal
  letI : (ringedToposTotalLeftPullback Ret[Y] Ret[N]
      ((inducedEtaleRingedToposMorphism t hY hM).comp
        (inducedEtaleRingedToposMorphism g hM hN))).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      ((inducedEtaleRingedToposMorphism t hY hM).comp
        (inducedEtaleRingedToposMorphism g hM hN))).toLaxMonoidal
  letI : (dmStackDerivedPullback t hY hM).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[M]
      (inducedEtaleRingedToposMorphism t hY hM)).toLaxMonoidal
  letI : (dmStackDerivedPullback g hM hN).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[M] Ret[N]
      (inducedEtaleRingedToposMorphism g hM hN)).toLaxMonoidal
  letI : (dmStackDerivedPullback u hY hN).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism u hY hN)).toLaxMonoidal
  letI : (dmStackDerivedPullback (g.vcomp t) hY hN).LaxMonoidal :=
    (pullback_symmetric_monoidal Ret[Y] Ret[N]
      (inducedEtaleRingedToposMorphism (g.vcomp t) hY hN)).toLaxMonoidal
  haveI htwo : NatTrans.IsMonoidal (dmEtaleDerivedTwoMorphism hY hN ε).hom :=
    CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_monoidal_naturality
      (etaleRingedToposTwoCellIso hY hN ε)
  haveI hcompIso : NatTrans.IsMonoidal (dmDerivedPullbackCompIso t g hY hM hN).hom := by
    rw [dmDerivedPullbackCompIso_eq, Iso.trans_hom]
    haveI h1 := CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison_monoidal_naturality
        (etaleRingedToposCompositionIso t g hY hM hN)
    haveI h2 := CategoryTheory.Sheaf.totalPullbackCompositionComparison_monoidal_naturality
        (inducedEtaleRingedToposMorphism t hY hM) (inducedEtaleRingedToposMorphism g hM hN)
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _
      (pullback_symmetric_monoidal Ret[Y] Ret[N]
        ((inducedEtaleRingedToposMorphism t hY hM).comp
          (inducedEtaleRingedToposMorphism g hM hN))).toLaxMonoidal _ _ h1 h2
  let e : dmStackDerivedPullback t hY hM ⋙ dmStackDerivedPullback g hM hN ≅
      dmStackDerivedPullback u hY hN :=
    (dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫ dmEtaleDerivedTwoMorphism hY hN ε
  haveI hcompIsoInv : NatTrans.IsMonoidal (dmDerivedPullbackCompIso t g hY hM hN).inv := inferInstance
  haveI : NatTrans.IsMonoidal e.hom := by
    show NatTrans.IsMonoidal ((dmDerivedPullbackCompIso t g hY hM hN).symm ≪≫
      dmEtaleDerivedTwoMorphism hY hN ε).hom
    rw [Iso.trans_hom]
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcompIsoInv _
  have hμ : ∀ X Y : D[Y], Functor.LaxMonoidal.μ
        (dmStackDerivedPullback t hY hM ⋙ dmStackDerivedPullback g hM hN) X Y ≫
        e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫
        Functor.LaxMonoidal.μ (dmStackDerivedPullback u hY hN) X Y :=
    fun X Y => NatTrans.IsMonoidal.tensor _ _
  have hη : e.hom.app (𝟙_ D[Y]) ≫
        Functor.OplaxMonoidal.η (dmStackDerivedPullback u hY hN) =
      Functor.OplaxMonoidal.η
        (dmStackDerivedPullback t hY hM ⋙ dmStackDerivedPullback g hM hN) := by
    have hunit := NatTrans.IsMonoidal.unit (τ := e.hom)
    have h2 : (Functor.Monoidal.εIso (dmStackDerivedPullback u hY hN)).hom =
        (Functor.Monoidal.εIso
          (dmStackDerivedPullback t hY hM ⋙ dmStackDerivedPullback g hM hN)).hom ≫
          e.hom.app (𝟙_ D[Y]) := by
      rw [CategoryTheory.Functor.Monoidal.εIso_hom, CategoryTheory.Functor.Monoidal.εIso_hom]
      exact hunit.symm
    have h1 : (e.hom.app (𝟙_ D[Y]) ≫
          Functor.OplaxMonoidal.η (dmStackDerivedPullback u hY hN)) ≫
          (Functor.Monoidal.εIso (dmStackDerivedPullback u hY hN)).hom =
        Functor.OplaxMonoidal.η
            (dmStackDerivedPullback t hY hM ⋙ dmStackDerivedPullback g hM hN) ≫
          (Functor.Monoidal.εIso (dmStackDerivedPullback u hY hN)).hom := by
      rw [← CategoryTheory.Functor.Monoidal.εIso_inv,
        ← CategoryTheory.Functor.Monoidal.εIso_inv]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [h2]
      simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
    exact (cancel_mono _).mp h1
  show (dmStackDerivedPullback g hM hN).map (pullbackToDual hM hY t A) ≫
      dualPullback hM hN g _ =
    e.hom.app A ≫ pullbackToDual hN hY u A ≫ complexDualMap (e.hom.app (complexDual A))
  rw [pullbackToDual_eq, pullbackToDual_eq, dualPullback_eq]
  exact pullbackToDualMap_comp_general _ _ _ e hμ hη A

/-- The map from the pullback of a dual to the dual of the pullback is natural. -/
theorem dualPullback_naturality {M N : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hN : IsDeligneMumford N) (g : StackInGroupoids.Hom N M) {P P' : D[M]} (f : P ⟶ P') :
    (dmStackDerivedPullback g hM hN).map (complexDualMap f) ≫ dualPullback hM hN g P =
      dualPullback hM hN g P' ≫ complexDualMap ((dmStackDerivedPullback g hM hN).map f) := by
  letI : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  letI : MonoidalClosed D[N] := derivedSheafMonoidalClosedData Ret[N]
  letI : (dmStackDerivedPullback g hM hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hN)
  show (dmStackDerivedPullback g hM hN).map ((MonoidalClosed.pre f).app (𝟙_ D[M])) ≫
      dualPullback hM hN g P =
    dualPullback hM hN g P' ≫
      (MonoidalClosed.pre ((dmStackDerivedPullback g hM hN).map f)).app (𝟙_ D[N])
  rw [dualPullback_eq, dualPullback_eq]
  exact dualPullbackMap_naturality_general (dmStackDerivedPullback g hM hN) f

/-- The dual of a vector bundle is a vector bundle. -/
theorem complexDual_isBundleComplex {Y : StackInGroupoids.{0}} {A : D[Y]} (_ : IsBundleComplex A) :
    IsBundleComplex (complexDual A) := by
  have hA := ‹IsBundleComplex A›
  obtain ⟨T, hT, ⟨e⟩⟩ := hA
  letI : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : T.IsLocallyFree := hT.1
  haveI : T.IsFinitePresentation := hT.2
  have hTdual : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y])
      ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit T
  have hTf := isFiniteLocallyFree_flat Ret[Y] T hT
  have hDf := isFiniteLocallyFree_flat Ret[Y] _ hTdual
  refine ⟨(ihom T).obj (𝟙_ (DifferentialStackModules Y)), hTdual, ⟨?_⟩⟩
  let e1 : complexDual A ≅
      complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj T) :=
    { hom := (MonoidalClosed.pre e.inv).app (𝟙_ D[Y])
      inv := (MonoidalClosed.pre e.hom).app (𝟙_ D[Y])
      hom_inv_id := by
        rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, e.hom_inv_id,
          MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, e.inv_hom_id,
          MonoidalClosed.pre_id]
        rfl }
  haveI : IsIso (ringedSiteDerivedSingleDual Ret[Y] T hTf hDf) :=
    ringedSiteDerivedSingleDual_isIso Ret[Y] T hT hTf hDf
  exact e1 ≪≫ (asIso (ringedSiteDerivedSingleDual Ret[Y] T hTf hDf)).symm

/-- For a vector bundle the map from its pullback to the dual of the pulled-back dual is an
isomorphism. -/
theorem pullbackToDual_isIso {M Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (t : StackInGroupoids.Hom M Y) {A : D[Y]} (_ : IsBundleComplex A) :
    IsIso (pullbackToDual hM hY t A) := by
  have hA := ‹IsBundleComplex A›
  obtain ⟨T, hT, ⟨e⟩⟩ := hA
  letI : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  letI : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  letI : (dmStackDerivedPullback t hY hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t hY hM)
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : T.IsLocallyFree := hT.1
  haveI : T.IsFinitePresentation := hT.2
  have hTdual : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y])
      ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit T
  have hTf := isFiniteLocallyFree_flat Ret[Y] T hT
  have hDf := isFiniteLocallyFree_flat Ret[Y] _ hTdual
  haveI : IsIso (ringedSiteDerivedSingleDual Ret[Y] T hTf hDf) :=
    ringedSiteDerivedSingleDual_isIso Ret[Y] T hT hTf hDf
  let e1 : complexDual A ≅
      complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj T) :=
    { hom := (MonoidalClosed.pre e.inv).app (𝟙_ D[Y])
      inv := (MonoidalClosed.pre e.hom).app (𝟙_ D[Y])
      hom_inv_id := by
        rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, e.hom_inv_id,
          MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp, e.inv_hom_id,
          MonoidalClosed.pre_id]
        rfl }
  let eDual : complexDual A ≅
      (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    e1 ≪≫ (asIso (ringedSiteDerivedSingleDual Ret[Y] T hTf hDf)).symm
  haveI : ExactPairing
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj T) :=
    exactPairing_singleDual_of_isFiniteLocallyFree T hT hTf hDf
  haveI : ExactPairing (complexDual A)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj T) :=
    exactPairingCongrLeft eDual
  haveI : ExactPairing (complexDual A) A := exactPairingCongrRight e
  haveI : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj T)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) :=
    BraidedCategory.exactPairing_swap _ _
  haveI : ExactPairing A
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))) :=
    exactPairingCongrLeft e
  haveI : ExactPairing A (complexDual A) := exactPairingCongrRight eDual
  haveI : IsIso (TauCeti.doubleDualMap A) :=
    TauCeti.isIso_doubleDualMap_of_exactPairing (complexDual A)
  haveI : IsIso ((dmStackDerivedPullback t hY hM).ihomComparison (complexDual A)) :=
    CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing _ A (complexDual A)
  have hid : pullbackToDual hM hY t A =
      (dmStackDerivedPullback t hY hM).map (TauCeti.doubleDualMap A) ≫
        (((dmStackDerivedPullback t hY hM).ihomComparison (complexDual A)).app (𝟙_ D[Y]) ≫
          (ihom ((dmStackDerivedPullback t hY hM).obj (complexDual A))).map
            (Functor.OplaxMonoidal.η (dmStackDerivedPullback t hY hM))) := by
    rw [pullbackToDual_eq]
    exact pullbackToDualMap_eq_map_doubleDualMap (dmStackDerivedPullback t hY hM) A
  rw [hid]
  haveI : IsIso (Functor.OplaxMonoidal.η (dmStackDerivedPullback t hY hM)) := by
    rw [← CategoryTheory.Functor.Monoidal.εIso_inv]
    infer_instance
  infer_instance

end HodgeAtoms.Stack
