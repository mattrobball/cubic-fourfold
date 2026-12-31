module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith

/-!
# The degree minus one part of the conormal comparison

The conormal map of a chart, followed by the projection of the two-term complex to its term in
degree minus one, is the cotangent map of the immersion followed by its conormal truncation.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

universe w

/-- The conormal map followed by the projection to the degree minus one term is the cotangent map
of the immersion followed by the conormal truncation. -/
theorem isConormalTransitivityComparison.comp_projection {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} {d : M ⟶ G}
    {LU LPpull LUtoSource LUP : DerivedCategory.{w} E}
    {etaleIso : LU ≅ LUtoSource} {ambientMap : LPpull ⟶ LUtoSource}
    {immersionMap : LUtoSource ⟶ LUP}
    {smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G}
    {conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧}
    {conormalMap : LU ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))}
    (h : isConormalTransitivityComparison d etaleIso ambientMap immersionMap
      smoothIso conormalTruncIso conormalMap) :
    ∃ π : (cochainDoubleFunctor E (-1)).obj (Arrow.mk d) ⟶
        (CochainComplex.singleFunctor E (-1)).obj M,
      π.f (-1) = (HomologicalComplex.doubleXIso₀ d
          (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv ∧
      conormalMap ≫ DerivedCategory.Q.map π ≫
          (DerivedCategory.singleFunctorIsoCompQ E (-1)).inv.app M ≫
          ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).inv.app M =
        etaleIso.hom ≫ immersionMap ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom := by
  obtain ⟨tri, -, hc₁, hc₂, hc₃, ⟨-, -, ⟨π, hπ, hmor⟩, -⟩, -, h₂⟩ := h
  refine ⟨π, hπ, ?_⟩
  rw [hmor] at h₂
  have h₃ := congrArg (fun z => etaleIso.hom ≫ z ≫ eqToHom hc₃) h₂
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    Iso.hom_inv_id_assoc, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc, Category.id_comp,
    Iso.trans_hom, Iso.app_hom, Iso.symm_hom] at h₃
  exact h₃.symm

/-- Given a distinguished triangle of cotangent transitivity maps and the canonical two-term
conormal triangle, there is a conormal map fitting the comparison. -/
theorem exists_conormalMap_of_distinguished {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M G : E} (d : M ⟶ G)
    {LU LPpull LUtoSource LUP : DerivedCategory.{w} E}
    (etaleIso : LU ≅ LUtoSource) (ambientMap : LPpull ⟶ LUtoSource)
    (immersionMap : LUtoSource ⟶ LUP)
    (smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G)
    (conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧)
    (ι : (DerivedCategory.singleFunctor E 0).obj G ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)))
    (π : DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)) ⟶
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧)
    (hT : isTwoTermConormalTriangleWith d
      (Triangle.mk ι π (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧'))
      (Iso.refl _) (Iso.refl _) (Iso.refl _))
    (hd : Triangle.mk ambientMap immersionMap
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom ≫
       ((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧' ≫ smoothIso.inv⟦(1 : ℤ)⟧') ∈
      distTriang (DerivedCategory.{w} E)) :
    ∃ μ, isConormalTransitivityComparison d etaleIso ambientMap immersionMap smoothIso
      conormalTruncIso μ := by
  let T₁ : Triangle (DerivedCategory.{w} E) :=
    Triangle.mk ambientMap immersionMap
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom ≫
       ((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧' ≫ smoothIso.inv⟦(1 : ℤ)⟧')
  let T₂ : Triangle (DerivedCategory.{w} E) :=
    Triangle.mk ι π (((DerivedCategory.singleFunctor E 0).map d)⟦(1 : ℤ)⟧')
  have hcomm : T₁.mor₃ ≫ smoothIso.hom⟦(1 : ℤ)⟧' =
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom) ≫ T₂.mor₃ := by
    dsimp only [T₁, T₂]
    simp only [Triangle.mk_mor₃, Category.assoc, ← Functor.map_comp, smoothIso.inv_hom_id,
      Category.comp_id]
  obtain ⟨b, h₁, h₂⟩ :=
    complete_distinguished_triangle_morphism₂ T₁ T₂ hd hT.1 smoothIso.hom
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom) hcomm
  refine ⟨etaleIso.hom ≫ b, ?_⟩
  refine ⟨T₂, ?_, rfl, rfl, rfl, hT, ?_, ?_⟩
  · exact hd
  · dsimp only [T₂, T₁] at h₁ ⊢
    simpa only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.mk_mor₁,
      Triangle.mk_mor₂, Triangle.mk_mor₃, Category.assoc, Iso.inv_hom_id_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp] using h₁
  · dsimp only [T₂, T₁] at h₂ ⊢
    simpa only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.mk_mor₁,
      Triangle.mk_mor₂, Triangle.mk_mor₃, Category.assoc, Iso.inv_hom_id_assoc, eqToHom_refl,
      Category.comp_id, Category.id_comp] using h₂

end HodgeAtoms.Stack
