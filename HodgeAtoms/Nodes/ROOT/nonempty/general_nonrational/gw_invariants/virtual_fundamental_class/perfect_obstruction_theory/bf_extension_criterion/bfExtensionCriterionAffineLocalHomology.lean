module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.detection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etaleChartHomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affineEtaleChartFamily
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree

public section

open CategoryTheory
open CategoryTheory.Pretriangulated Triangulated DerivedCategory
open HodgeAtoms.Stack
open AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "EtaleRing" T:max =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

/-- The square-zero obstruction and lift criteria imply the cohomology
criterion after pullback to every affine test scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_local_homology"]
theorem bfExtensionCriterionAffineLocalHomology
    {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S)
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    (E : DerivedCategory (Modules X))
    (hE : PerfectAmplitudeComplex X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (hObstructionAndTorsor :
      ∀ (T T' : Scheme.{u}) (i : T ⟶ T') [IsAffine T] [IsAffine T']
        (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
        (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (γ : g ≫ p ≅ schemeStackMap i ≫ h'),
      let Y := twoFibreProductStack p h'
      let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
      let D := twoFibreProductStack (X := Y) (Y := schemeStack T') (Z := Y) q q
      ∀ (C : RelativeDmCotangentPresentation (X := Y) (S := schemeStack T') q)
        (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
          (schemeStackMap i))
        (AΔ : RelativeDmCotangentPresentation (X := Y) (S := D)
          (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q))
        [HasDerivedCategory.{u + 1} (Modules Y)]
        [HasDerivedCategory.{u + 1} (Modules (schemeStack T))],
      let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
      let e := (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose
      bfSquareZeroLiftConditions hX.isAlgebraicStack hS i hi p hp g h' γ A C B AΔ
        (F.map φ ≫ e.hom))
    (hNaturality : bfSquareZeroLiftNaturality hX hS p hp A φ) :
    ∀ (T : Scheme.{u}) [IsAffine T]
      [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
      (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor),
      let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
      IsIso ((DerivedCategory.homologyFunctor _ 0).map (F.map φ)) ∧
        Epi ((DerivedCategory.homologyFunctor _ (-1)).map (F.map φ)) := by
  classical
  have _ := hNaturality
  have hEle : E.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro i hi
    exact (perfectAmplitudeComplex_qc_bounded hX E hE).2 i (by omega) (by omega)
  have hLle : (A.cotangentObject hX hS).IsLE 0 := relativeDmCotangent_isLE A hX hS
  obtain ⟨ι, Ui, u, hAff, huEt, joint⟩ := exists_jointAffineEtaleCharts hX
  have hChart : ∀ idx [HasDerivedCategory.{u + 1} (Modules (schemeStack (Ui idx)))],
      IsIso ((DerivedCategory.homologyFunctor _ 0).map
        ((dmStackDerivedPullback (u idx) hX (SchemeDM (Ui idx))).map φ)) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map
        ((dmStackDerivedPullback (u idx) hX (SchemeDM (Ui idx))).map φ)) := by
    intro idx instUi
    haveI : IsAffine (Ui idx) := hAff idx
    let F := dmStackDerivedPullback (X := X) (X' := schemeStack (Ui idx)) (u idx) hX (SchemeDM (Ui idx))
    have hstr := dmStackDerivedPullback_isTriangulated_isLE
      (X := X) (Y := schemeStack (Ui idx)) (u idx) hX (SchemeDM (Ui idx))
    have hAle : (F.obj E).IsLE 0 := hstr.2 0 E hEle
    have hBle : (F.obj (A.cotangentObject hX hS)).IsLE 0 := hstr.2 0 _ hLle
    have hA0 : ∀ n : ℤ, 0 < n →
        CategoryTheory.Limits.IsZero ((DerivedCategory.homologyFunctor _ n).obj (F.obj E)) :=
      (DerivedCategory.isLE_iff _ 0).mp hAle
    have hB0 : ∀ n : ℤ, 0 < n →
        CategoryTheory.Limits.IsZero
          ((DerivedCategory.homologyFunctor _ n).obj (F.obj (A.cotangentObject hX hS))) :=
      (DerivedCategory.isLE_iff _ 0).mp hBle
    have hAqc : ∀ n : ℤ, SheafOfModules.isQuasicoherent (EtaleRing (Ui idx))
        ((DerivedCategory.homologyFunctor _ n).obj (F.obj E)) := fun n =>
      @stacksTag08F4DerivedPullbackQcoh X (schemeStack (Ui idx)) (u idx) hX (SchemeDM (Ui idx)) _ _ E
        (perfectAmplitudeComplex_qc_bounded hX E hE).1 n
    have hBqc : ∀ n : ℤ, SheafOfModules.isQuasicoherent (EtaleRing (Ui idx))
        ((DerivedCategory.homologyFunctor _ n).obj (F.obj (A.cotangentObject hX hS))) :=
      fun n => @stacksTag08F4DerivedPullbackQcoh X (schemeStack (Ui idx)) (u idx) hX (SchemeDM (Ui idx)) _ _
        (A.cotangentObject hX hS)
        (fun n => relativeDmCotangent_cohomology_isQuasicoherent A hX hS n) n
    let R : CommRingCat.{u} := (Ui idx).presheaf.obj (Opposite.op ⊤)
    let eT : Ui idx ≅ Spec R := Scheme.isoSpec (Ui idx)
    have hdet := isIso_homology_zero_and_epi_homology_neg_one_of_etaleAssociated
      (T := Ui idx) R eT (F.obj E) (F.obj (A.cotangentObject hX hS))
      hA0 hB0 hAqc hBqc (F.map φ) (fun J =>
        ⟨bijective_precomp_fmap_phi_of_etaleAssociated hX hS p hp A E φ hObstructionAndTorsor
          (T := Ui idx) (g := u idx) R eT J,
         injective_precomp_fmap_phi_of_etaleAssociated hX hS p hp A E φ hObstructionAndTorsor
          (T := Ui idx) (g := u idx) (hg := huEt idx) R eT J⟩)
    simpa only [F] using hdet
  have hφX : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ) :=
    etaleChartFamily_homologyBackward hX Ui u huEt joint E (A.cotangentObject hX hS) φ hChart
  intro T _ _ g
  let F := dmStackDerivedPullback (X := X) (X' := schemeStack T) g hX (SchemeDM T)
  obtain ⟨Z, cone_g, cone_h, hTriX⟩ := Pretriangulated.distinguished_cocone_triangle φ
  have hZle : Z.IsLE (-2) := by
    have hiff := derivedCategory_isIso_homology_zero_and_epi_homology_neg_one_iff_isLE_neg_two
      (C := Modules X) E (A.cotangentObject hX hS) Z φ cone_g cone_h hTriX hEle hLle
    exact hiff.mp hφX
  have hstr := dmStackDerivedPullback_isTriangulated_isLE
    (X := X) (Y := schemeStack T) g hX (SchemeDM T)
  obtain ⟨hcs, hTriF⟩ := hstr.1
  letI := hcs
  have hAle : (F.obj E).IsLE 0 := hstr.2 0 E hEle
  have hBle : (F.obj (A.cotangentObject hX hS)).IsLE 0 := hstr.2 0 _ hLle
  have hFZle : (F.obj Z).IsLE (-2) := hstr.2 (-2) Z hZle
  have hTriF' : Triangle.mk (F.map φ) (F.map cone_g)
      (F.map cone_h ≫ (F.commShiftIso 1).hom.app E) ∈
      distTriang (DerivedCategory (Modules (schemeStack T))) :=
    hTriF.map_distinguished (Triangle.mk φ cone_g cone_h) hTriX
  exact (derivedCategory_isIso_homology_zero_and_epi_homology_neg_one_iff_isLE_neg_two
    (C := Modules (schemeStack T)) (F.obj E) (F.obj (A.cotangentObject hX hS)) (F.obj Z)
    (F.map φ) (F.map cone_g) (F.map cone_h ≫ (F.commShiftIso 1).hom.app E)
    hTriF' hAle hBle).mpr hFZle

end HodgeAtoms
