module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith
import StacksFrontier.CategoryTheory.Triangulated.TriangleRetractHomology
import StacksFrontier.AlgebraicGeometry.Duality.KoszulHighDegreeOrthogonality

public section

open CategoryTheory CategoryTheory.Pretriangulated
open DerivedCategory (homologyFunctor)
open Stacks.DerivedTruncation

namespace HodgeAtoms.Stack

universe w

variable {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory.{w} E]

/-- For a comparison of distinguished triangles which is an isomorphism on the first
vertex and a truncation on the third, the middle map is a truncation as soon as the
target first vertex lies in the same lower range. -/
theorem triangle_middle_truncation {T T' : Triangle (DerivedCategory.{w} E)}
    (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) (φ : T ⟶ T') (a : ℤ)
    (h₁ : IsIso φ.hom₁) (hge : T'.obj₁.IsGE a)
    (e : (DerivedCategory.TStructure.t.truncGE a).obj T.obj₃ ≅ T'.obj₃)
    (h₃ : φ.hom₃ = (DerivedCategory.TStructure.t.truncGEπ a).app T.obj₃ ≫ e.hom) :
    ∃ b : (DerivedCategory.TStructure.t.truncGE a).obj T.obj₂ ≅ T'.obj₂,
      φ.hom₂ = (DerivedCategory.TStructure.t.truncGEπ a).app T.obj₂ ≫ b.hom := by
  have hg₃ : T'.obj₃.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso e a
  have hg₂ := DerivedCategory.TStructure.t.isGE₂ T' hT' a hge hg₃
  have hi₃ (i : ℤ) (hi : a ≤ i) : IsIso ((homologyFunctor E i).map φ.hom₃) := by
    rw [h₃, Functor.map_comp]
    have := isIso_homologyMap_truncGEπ T.obj₃ a i hi
    infer_instance
  have hm : IsIso ((DerivedCategory.TStructure.t.truncGE a).map φ.hom₂) := by
    apply (isIso_truncGE_map_iff_forall_isIso_homologyMap _ _).2
    intro i hi
    have hepi : Epi ((homologyFunctor E (i - 1)).map φ.hom₃) := by
      by_cases h : a ≤ i - 1
      · have := hi₃ _ h
        infer_instance
      · exact ((DerivedCategory.isGE_iff _ _).mp hg₃ _ (by omega)).epi _
    exact Stacks.CategoryTheory.Functor.isIso_shift_map_hom₂ (homologyFunctor E 0) hT hT' φ
      (i - 1) i (i + 1) (by omega) rfl hepi (by infer_instance) (hi₃ i hi) (by infer_instance)
  have hp := (DerivedCategory.TStructure.t.isGE_iff_isIso_truncGEπ_app a T'.obj₂).mp hg₂
  refine ⟨asIso ((DerivedCategory.TStructure.t.truncGE a).map φ.hom₂) ≪≫
    (asIso ((DerivedCategory.TStructure.t.truncGEπ a).app T'.obj₂)).symm, ?_⟩
  rw [Iso.trans_hom, Iso.symm_hom, asIso_hom, ← Category.assoc,
    ← (DerivedCategory.TStructure.t.truncGEπ a).naturality φ.hom₂]
  simp

/-- The actual conormal comparison map identifies the two-term complex with
the truncation in degrees at least minus one of the chart cotangent complex. -/
theorem isConormalTransitivityComparison.exists_truncation_iso {M G : E} {d : M ⟶ G}
    {LU LPpull LUtoSource LUP : DerivedCategory.{w} E}
    {etaleIso : LU ≅ LUtoSource} {ambientMap : LPpull ⟶ LUtoSource}
    {immersionMap : LUtoSource ⟶ LUP}
    {smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G}
    {conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧}
    {μ : LU ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))}
    (h : isConormalTransitivityComparison d etaleIso ambientMap immersionMap
      smoothIso conormalTruncIso μ) :
    ∃ e : (DerivedCategory.TStructure.t.truncGE (-1)).obj LU ≅
        DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)),
      μ = (DerivedCategory.TStructure.t.truncGEπ (-1)).app LU ≫ e.hom := by
  obtain ⟨⟨X, Y, Z, f, g, k⟩, hd, hx, hy, hz, ht, h₁, h₂⟩ := h
  dsimp only at hx hy hz
  subst X Y Z
  obtain ⟨ht', -, -, hk⟩ := ht
  simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at hk
  change k = _ at hk
  subst k
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h₁ h₂
  let q := (DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP
  let δ := ((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧'
  let T := Triangle.mk ambientMap immersionMap
    (q ≫ conormalTruncIso.hom ≫ δ ≫ smoothIso.inv⟦(1 : ℤ)⟧')
  let T' := Triangle.mk f g δ
  let φ : T ⟶ T' := {
    hom₁ := smoothIso.hom
    hom₂ := etaleIso.inv ≫ μ
    hom₃ := q ≫ conormalTruncIso.hom
    comm₁ := h₁
    comm₂ := by rw [Category.assoc]; exact h₂
    comm₃ := by
      change (q ≫ conormalTruncIso.hom ≫ δ ≫ smoothIso.inv⟦(1 : ℤ)⟧') ≫
        smoothIso.hom⟦(1 : ℤ)⟧' = (q ≫ conormalTruncIso.hom) ≫ δ
      rw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp,
        smoothIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc] }
  have hg : T'.obj₁.IsGE (-1) := DerivedCategory.TStructure.t.isGE_of_ge
    ((DerivedCategory.singleFunctor E 0).obj G) (-1) 0 (by decide)
  obtain ⟨b, hb⟩ := triangle_middle_truncation hd ht' φ (-1)
    (show IsIso smoothIso.hom by infer_instance) hg conormalTruncIso rfl
  change etaleIso.inv ≫ μ = (DerivedCategory.TStructure.t.truncGEπ (-1)).app LUtoSource ≫ b.hom at hb
  refine ⟨(DerivedCategory.TStructure.t.truncGE (-1)).mapIso etaleIso ≪≫ b, ?_⟩
  rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    ← (DerivedCategory.TStructure.t.truncGEπ (-1)).naturality etaleIso.hom, Category.assoc,
    ← hb, Functor.id_map, etaleIso.hom_inv_id_assoc]

end HodgeAtoms.Stack
