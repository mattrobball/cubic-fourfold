module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness

public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
namespace HodgeAtoms.Stack

universe u w
set_option backward.isDefEq.respectTransparency false

/-- The tower triangle remains distinguished under derived direct image,
with the specific shift comparison used by the Čech connecting morphism. -/
theorem towerDirectImage_distinguished
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [(moduleDirectImage φ).Additive]
    {row : ShortComplex (CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ)}
    (h : row.ShortExact) :
    letI : (unboundedTotalDirectImage φ).CommShift ℤ := unboundedTotalDirectImageCommShift φ
    (unboundedTotalDirectImage φ).mapTriangle.obj (DerivedCategory.triangleOfSES h) ∈
      distTriang _ := by
  obtain ⟨hAdd, hDer, hTri⟩ := unboundedTotalDirectImage_isTriangulated φ
  exact hTri.map_distinguished _ (DerivedCategory.triangleOfSES_distinguished h)

/-- Transport a tower triangle along the three comparisons, retaining the
specified second arrow, the image of the first and the connecting equation. -/
theorem cotangentTowerTransport {C : Type*} [Category* C] [Limits.HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {T : Triangle C} (hT : T ∈ distTriang C)
    {X Y Z W : C} (i : X ⟶ T.obj₁) (j : Y ⟶ T.obj₂) (k : T.obj₃ ⟶ Z)
    [IsIso i] [IsIso j] [IsIso k]
    (b : Y ⟶ Z) (m : Y ⟶ W) (n : X ⟶ W) (v : T.obj₂ ⟶ W)
    (hv : j ≫ v = m) (ha : i ≫ T.mor₁ ≫ v = n) (hb : j ≫ T.mor₂ ≫ k = b) :
    ∃ (a : X ⟶ Y) (c : Z ⟶ X⟦(1 : ℤ)⟧),
      a ≫ m = n ∧ (k ≫ c) ≫ i⟦(1 : ℤ)⟧' = T.mor₃ ∧
      Triangle.mk c (-(a⟦(1 : ℤ)⟧')) (-(b⟦(1 : ℤ)⟧')) ∈ distTriang C := by
  let a := i ≫ T.mor₁ ≫ inv j
  let c := inv k ≫ T.mor₃ ≫ inv (i⟦(1 : ℤ)⟧')
  have hc : c ≫ i⟦(1 : ℤ)⟧' = inv k ≫ T.mor₃ := by
    simp only [c, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  refine ⟨a, c, ?_, ?_, ?_⟩
  · rw [← hv]
    simp only [a, Category.assoc, IsIso.inv_hom_id_assoc, ha]
  · rw [Category.assoc, hc, IsIso.hom_inv_id_assoc]
  · have e : Triangle.mk a b c ≅ T :=
      Triangle.isoMk _ _ (asIso i) (asIso j) (asIso k).symm
        (show a ≫ j = i ≫ T.mor₁ by simp [a])
        (show b ≫ inv k = j ≫ T.mor₂ by rw [← hb]; simp) hc
    exact rot_of_distTriang _ (rot_of_distTriang _ ((distinguished_iff_of_iso e).mpr hT))

end HodgeAtoms.Stack
