module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
import StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowNaturalTransformations

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe w p q

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- **Left t-exactness of the unbounded total direct image.** For a morphism
`φ` of small ringed topoi whose module direct image is additive, the unbounded
total direct image carries an object with no cohomology below degree `n` to an
object with no cohomology below degree `n`, for any choices of derived-category
structures on the source and target module categories. This is the argument of
Stacks Project, Tag 013K, applied through the K-injective computation of the
unbounded total direct image: represent the object by an injective resolution
vanishing below `n`, compute the derived direct image degreewise on that
resolution, and note that the degreewise direct image still vanishes below
`n`. -/
theorem isGE_unboundedTotalDirectImage_obj
    (φ : Sheaf.RingedToposMorphism R S)
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    [HasDerivedCategory.{p} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{q} (SheafOfModules.{w} (ringCatSheaf R))]
    (L : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) (n : ℤ) [L.IsGE n] :
    ((unboundedTotalDirectImage φ).obj L).IsGE n := by
  classical
  set X : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ :=
    DerivedCategory.Q.objPreimage L with hXdef
  have eX : DerivedCategory.Q.obj X ≅ L := DerivedCategory.Q.objObjPreimageIso L
  have hXGE : X.IsGE n := by
    rw [← DerivedCategory.isGE_Q_obj_iff]
    exact DerivedCategory.TStructure.t.isGE_of_iso eX.symm n
  haveI := hXGE
  obtain ⟨R, -, hRGE⟩ := Stacks.CochainComplex.exists_injectiveResolution_isStrictlyGE n X
  haveI : ∀ i, Injective (R.cocomplex.X i) := fun i => R.injective i
  haveI : CochainComplex.IsStrictlyGE R.cocomplex n := hRGE
  have hKI : CochainComplex.IsKInjective R.cocomplex :=
    CochainComplex.isKInjective_of_injective R.cocomplex n
  have hqi : QuasiIso R.ι := R.quasiIso
  obtain ⟨_, _, _, _, _, _, h₁⟩ := kinjective_computation φ X
  obtain ⟨_, c₁, _⟩ := h₁ R.cocomplex R.ι hqi hKI
  have hmap : CochainComplex.IsStrictlyGE
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        R.cocomplex) n := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact (Sheaf.moduleDirectImage φ).map_isZero
      (R.cocomplex.isZero_of_isStrictlyGE n i hi)
  have hQGE : (DerivedCategory.Q.obj
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        R.cocomplex)).IsGE n := by
    haveI := hmap
    rw [DerivedCategory.isGE_Q_obj_iff]
    infer_instance
  have eF : (unboundedTotalDirectImage φ).obj L ≅
      DerivedCategory.Q.obj
        (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          R.cocomplex) :=
    (unboundedTotalDirectImage φ).mapIso eX.symm ≪≫ c₁
  haveI := hQGE
  exact DerivedCategory.TStructure.t.isGE_of_iso eF.symm n

/-- **Removing the upper tail.** For a morphism `φ` of small ringed topoi whose
module direct image is additive and any object `N` of the derived category of
source modules, the inclusion of the truncation `τ<q+1 N` into `N`, transported
along the unbounded total direct image, induces an isomorphism on degree-`q`
cohomology of the target: the image of the complementary truncation `τ≥q+1 N`
has no cohomology in degrees `q - 1` and `q`, by left t-exactness. -/
theorem isIso_homologyFunctor_map_unboundedTotalDirectImage_truncLTι_app
    (φ : Sheaf.RingedToposMorphism R S)
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    [HasDerivedCategory.{p} (SheafOfModules.{w} (ringCatSheaf S))]
    [HasDerivedCategory.{q} (SheafOfModules.{w} (ringCatSheaf R))]
    (N : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S))) (q : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor _ q).map
      ((unboundedTotalDirectImage φ).map
        ((DerivedCategory.TStructure.t.truncLTι (q + 1)).app N))) := by
  obtain ⟨hAdd', hDerived, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  letI := hAdd'
  letI := hDerived
  letI : (unboundedTotalDirectImage φ).CommShift ℤ :=
    Functor.IsRightDerivedFunctor.commShift
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (((Sheaf.moduleDirectImage φ).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q).totalRightDerivedUnit DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S))
          (ComplexShape.up ℤ)))
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S))
        (ComplexShape.up ℤ)) ℤ
  haveI : (unboundedTotalDirectImage φ).IsTriangulated :=
    ⟨fun T hT => hTri.map_distinguished T hT⟩
  let T := (unboundedTotalDirectImage φ).mapTriangle.obj
    ((DerivedCategory.TStructure.t.triangleLTGE (q + 1)).obj N)
  have hT : T ∈ Pretriangulated.distinguishedTriangles :=
    (unboundedTotalDirectImage φ).map_distinguished _
      (DerivedCategory.TStructure.t.triangleLTGE_distinguished (q + 1) N)
  have hGE : T.obj₃.IsGE (q + 1) :=
    isGE_unboundedTotalDirectImage_obj φ _ (q + 1)
  exact Stacks.DerivedCategory.isIso_homologyMap_mor₁_of_isGE₃ T hT q (q + 1) hGE (by omega)

end HodgeAtoms.Stack
