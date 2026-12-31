module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api

public section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HodgeAtoms.Stack

universe w w' w'' v v' v'' u u' u''

variable {A : Type u} {B : Type u'} {C : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]
  (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
  (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (n : ℤ)

variable {F L α n}

universe u₃ v₃ w₃

/-- A representative passes around a square of functors when the first
comparison on the new path is invertible on the source complex. -/
theorem RepresentsInDegree.transport_pullback_square
    {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasDerivedCategory.{w₃} D]
    {G : B ⥤ C} [G.Additive] {T : A ⥤ D} [T.Additive] {H : D ⥤ C} [H.Additive]
    {LG : DerivedCategory B ⥤ DerivedCategory C} {LT : DerivedCategory A ⥤ DerivedCategory D}
    {LH : DerivedCategory D ⥤ DerivedCategory C}
    {β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {τ : DerivedCategory.Q ⋙ LT ⟶ T.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (c : LT ⋙ LH ⟶ L ⋙ LG) (m : T ⋙ H ≅ F ⋙ G) {K : CochainComplex A ℤ}
    [IsIso (τ.app K)]
    (hc : c.app (DerivedCategory.Q.obj K) ≫ LG.map (α.app K) ≫
        β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      LH.map (τ.app K) ≫ η.app ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K))
    {M : B} {χ : L.obj (DerivedCategory.Q.obj K) ⟶ (DerivedCategory.singleFunctor B n).obj M}
    {γ : F.obj (K.X n) ⟶ M} (h : RepresentsInDegree F L α n K M χ γ) :
    RepresentsInDegree H LH η n ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (G.obj M)
      (LH.map (inv (τ.app K)) ≫ c.app (DerivedCategory.Q.obj K) ≫ LG.map χ ≫
        derivedSingleCochainComparison G LG β n M)
      (m.hom.app (K.X n) ≫ G.map γ) := by
  rw [representsInDegree_iff] at h ⊢
  obtain ⟨Γ, rfl, rfl⟩ := h
  let s := (singleMapHomologicalComplex G (ComplexShape.up ℤ) n).hom.app M
  refine ⟨(NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K ≫
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).map Γ ≫ s, ?_, ?_⟩
  · have hn := β.naturality Γ
    dsimp only [Functor.comp_map] at hn
    have hi : LG.map ((DerivedCategory.singleFunctorIsoCompQ B n).inv.app M) ≫
        LG.map ((DerivedCategory.singleFunctorIsoCompQ B n).hom.app M) = 𝟙 _ := by
      rw [← LG.map_comp, Iso.inv_hom_id_app, LG.map_id]
    rw [derivedSingleCochainComparison]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% hi, reassoc_of% hn, reassoc_of% hc]
    rw [← Category.assoc, ← LH.map_comp, IsIso.inv_hom_id, LH.map_id, Category.id_comp]
  · simp [s]

end HodgeAtoms.Stack
