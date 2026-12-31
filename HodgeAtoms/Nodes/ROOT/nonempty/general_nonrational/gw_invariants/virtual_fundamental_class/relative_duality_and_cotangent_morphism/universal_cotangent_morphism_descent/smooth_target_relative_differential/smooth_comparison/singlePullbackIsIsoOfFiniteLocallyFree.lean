module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Homology.Monoidal

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : Sheaf.RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- A single-degree derived pullback comparison in every degree `n` is an isomorphism when
the module is finite locally free. This is the degree-`n` form of
`singlePullbackIsIsoOfFiniteLocallyFree`. -/
theorem singlePullbackIsIsoOfFiniteLocallyFree_deg
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (hFLF : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) (n : ℤ) :
    IsIso (ringedToposSinglePullbackComparison φ n M) := by
  have hFlat : Flat.{w} R M := Sheaf.isFiniteLocallyFree_flat R M hFLF
  haveI := hFlat.1
  haveI := hFlat.2
  let ModA := SheafOfModules.{w} (ringCatSheaf R)
  let ModB := SheafOfModules.{w} (ringCatSheaf S)
  let F' := Sheaf.modulePullback R S φ
  haveI : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let L := Sheaf.ringedToposTotalLeftPullback R S φ
  let Xc := (CochainComplex.singleFunctor ModA n).obj M
  have hXflat : ∀ m : ℤ, Flat.{w} R (Xc.X m) := by
    intro m
    by_cases hn : m = n
    · subst hn
      exact (exactFunctor _ _).prop_of_iso
        ((MonoidalCategory.tensoringLeft _).mapIso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m M)).symm
        hFlat
    · have hz : IsZero (Xc.X m) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M m hn
      exact Sheaf.isZero_flat R (Xc.X m) hz
  have hXkflat : CochainComplex.IsKFlat Xc := CochainComplex.isKFlat_single_of_flat M n
  have hcochain : IsIso
      ((Sheaf.ringedToposPullbackCochainComparison R S φ).app Xc) :=
    Sheaf.cochainComparison_isIso_of_flat_kflat R S φ Xc hXflat hXkflat
  haveI := hcochain
  have hcmp : ringedToposSinglePullbackComparison φ n M =
      L.map ((DerivedCategory.singleFunctorIsoCompQ ModA n).hom.app M) ≫
      (Sheaf.ringedToposPullbackCochainComparison R S φ).app Xc ≫
      (DerivedCategory.Q (C := ModB)).map
        ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) n).hom.app M) ≫
      (DerivedCategory.singleFunctorIsoCompQ ModB n).inv.app (F'.obj M) := by
    rfl
  rw [hcmp]
  haveI : IsIso (L.map ((DerivedCategory.singleFunctorIsoCompQ ModA n).hom.app M)) :=
    inferInstance
  haveI : IsIso ((DerivedCategory.Q (C := ModB)).map
      ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) n).hom.app M)) :=
    inferInstance
  haveI : IsIso ((DerivedCategory.singleFunctorIsoCompQ ModB n).inv.app (F'.obj M)) :=
    inferInstance
  infer_instance

theorem singlePullbackIsIsoOfFiniteLocallyFree
    (M : SheafOfModules.{w} (ringCatSheaf R))
    (hFLF : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    IsIso (ringedToposSinglePullbackComparison φ 0 M) := by
  have hFlat : Flat.{w} R M := Sheaf.isFiniteLocallyFree_flat R M hFLF
  haveI := hFlat.1
  haveI := hFlat.2
  let ModA := SheafOfModules.{w} (ringCatSheaf R)
  let ModB := SheafOfModules.{w} (ringCatSheaf S)
  let F' := Sheaf.modulePullback R S φ
  haveI : F'.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let L := Sheaf.ringedToposTotalLeftPullback R S φ
  let Xc := (CochainComplex.singleFunctor ModA 0).obj M
  have hXflat : ∀ n : ℤ, Flat.{w} R (Xc.X n) := by
    intro n
    by_cases hn : n = 0
    · subst hn
      exact hFlat
    · have hz : IsZero (Xc.X n) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn
      exact Sheaf.isZero_flat R (Xc.X n) hz
  have hXkflat : CochainComplex.IsKFlat Xc := CochainComplex.isKFlat_single_of_flat M 0
  have hcochain : IsIso
      ((Sheaf.ringedToposPullbackCochainComparison R S φ).app Xc) :=
    Sheaf.cochainComparison_isIso_of_flat_kflat R S φ Xc hXflat hXkflat
  haveI := hcochain
  have hcmp : ringedToposSinglePullbackComparison φ 0 M =
      L.map ((DerivedCategory.singleFunctorIsoCompQ ModA 0).hom.app M) ≫
      (Sheaf.ringedToposPullbackCochainComparison R S φ).app Xc ≫
      (DerivedCategory.Q (C := ModB)).map
        ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) 0).hom.app M) ≫
      (DerivedCategory.singleFunctorIsoCompQ ModB 0).inv.app (F'.obj M) := by
    rfl
  rw [hcmp]
  haveI : IsIso (L.map ((DerivedCategory.singleFunctorIsoCompQ ModA 0).hom.app M)) :=
    inferInstance
  haveI : IsIso ((DerivedCategory.Q (C := ModB)).map
      ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) 0).hom.app M)) :=
    inferInstance
  haveI : IsIso ((DerivedCategory.singleFunctorIsoCompQ ModB 0).inv.app (F'.obj M)) :=
    inferInstance
  infer_instance

end HodgeAtoms.Stack
