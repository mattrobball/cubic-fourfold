module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.transport_square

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

/-- Transport through a descent square with an explicit new presentation,
as for the double of a pulled-back differential. -/
theorem RepresentsInDegree.transport_double_square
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
    {K' : CochainComplex D ℤ} (κ : K' ⟶ (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    {Y : A} (l : K.X n ⟶ Y) (l' : K'.X n ⟶ T.obj Y)
    (hl : κ.f n ≫ T.map l = l')
    {P : DerivedCategory A} {E : DerivedCategory B} {E' : DerivedCategory C}
    {M : B} {M' : C} (ψ : DerivedCategory.Q.obj K ⟶ P)
    (δ : L.obj P ⟶ E) (δ' : LH.obj (LT.obj P) ⟶ E') (d : LG.obj E ⟶ E')
    (t : E ⟶ (DerivedCategory.singleFunctor B n).obj M)
    (t' : E' ⟶ (DerivedCategory.singleFunctor C n).obj M') (b : G.obj M ⟶ M')
    (hδ : δ' = c.app P ≫ LG.map δ ≫ d)
    (ht : d ≫ t' = LG.map t ≫ derivedSingleCochainComparison G LG β n M ≫
      (DerivedCategory.singleFunctor C n).map b)
    (γ : F.obj Y ⟶ M)
    (h : RepresentsInDegree F L α n K M (L.map ψ ≫ δ ≫ t) (F.map l ≫ γ)) :
    RepresentsInDegree H LH η n K' M'
      (LH.map (DerivedCategory.Q.map κ ≫ inv (τ.app K) ≫ LT.map ψ) ≫ δ' ≫ t')
      (H.map l' ≫ m.hom.app Y ≫ G.map γ ≫ b) := by
  have hr := ((h.transport_pullback_square c m hc).comp_map b).map_comp κ
  have hn : LH.map (LT.map ψ) ≫ c.app P =
      c.app (DerivedCategory.Q.obj K) ≫ LG.map (L.map ψ) := c.naturality ψ
  have hm : H.map (T.map l) ≫ m.hom.app Y = m.hom.app (K.X n) ≫ G.map (F.map l) :=
    m.hom.naturality l
  rw [hδ, Category.assoc, Category.assoc, ht, ← hl]
  simp only [Functor.map_comp, Category.assoc] at hr ⊢
  rw [reassoc_of% hn, reassoc_of% hm]
  exact hr

end HodgeAtoms.Stack
