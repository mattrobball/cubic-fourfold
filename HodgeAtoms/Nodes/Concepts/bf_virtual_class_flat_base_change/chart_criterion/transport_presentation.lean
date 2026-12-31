module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.transport_double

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

/-- Transport with a factored comparison of composites and a separately
specified map from the presentation into the object being descended. -/
theorem RepresentsInDegree.transport_presentation_square
    {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasDerivedCategory.{w₃} D]
    {G : B ⥤ C} [G.Additive] {T : A ⥤ D} [T.Additive] {H : D ⥤ C} [H.Additive]
    {LG : DerivedCategory B ⥤ DerivedCategory C} {LT : DerivedCategory A ⥤ DerivedCategory D}
    {LH : DerivedCategory D ⥤ DerivedCategory C}
    {β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {τ : DerivedCategory.Q ⋙ LT ⟶ T.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {J J' : DerivedCategory A ⥤ DerivedCategory C}
    (i : J ≅ LT ⋙ LH) (j : J ≅ J') (k : J' ≅ L ⋙ LG) (m : T ⋙ H ≅ F ⋙ G) {K : CochainComplex A ℤ}
    [hiso : IsIso (τ.app K)]
    (hc : i.inv.app (DerivedCategory.Q.obj K) ≫ j.hom.app (DerivedCategory.Q.obj K) ≫
        k.hom.app (DerivedCategory.Q.obj K) ≫ LG.map (α.app K) ≫
        β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      LH.map (τ.app K) ≫ η.app ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K))
    {K' : CochainComplex D ℤ} (κ : K' ⟶ (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    {Y : A} (l : K.X n ⟶ Y) (l' : K'.X n ⟶ T.obj Y)
    (hl : κ.f n ≫ T.map l = l')
    {P : DerivedCategory A} {E : DerivedCategory B} {E' : DerivedCategory C}
    {M : B} {M' : C} {B₀ : DerivedCategory A} {P' : DerivedCategory D}
    (p : DerivedCategory.Q.obj K ⟶ B₀) (p' : DerivedCategory.Q.obj K' ⟶ LT.obj B₀)
    (hp : p' = DerivedCategory.Q.map κ ≫ inv (τ.app K) ≫ LT.map p)
    (ψ : B₀ ⟶ P) (e : LT.obj P ⟶ P')
    (δ : L.obj P ⟶ E) (δ' : LH.obj P' ⟶ E') (d : LG.obj E ⟶ E')
    (t : E ⟶ (DerivedCategory.singleFunctor B n).obj M)
    (t' : E' ⟶ (DerivedCategory.singleFunctor C n).obj M') (b : G.obj M ⟶ M')
    (hδ : i.hom.app P ≫ LH.map e ≫ δ' = j.hom.app P ≫ k.hom.app P ≫ LG.map δ ≫ d)
    (ht : d ≫ t' = LG.map t ≫ derivedSingleCochainComparison G LG β n M ≫
      (DerivedCategory.singleFunctor C n).map b)
    (γ : F.obj Y ⟶ M)
    (h : RepresentsInDegree F L α n K M (L.map (p ≫ ψ) ≫ δ ≫ t) (F.map l ≫ γ)) :
    RepresentsInDegree H LH η n K' M'
      (LH.map (p' ≫ LT.map ψ ≫ e) ≫ δ' ≫ t')
      (H.map l' ≫ m.hom.app Y ≫ G.map γ ≫ b) := by
  let c := (i.symm ≪≫ j ≪≫ k).hom
  have hr := RepresentsInDegree.transport_double_square
    (G := G) (T := T) (H := H) (β := β) (τ := τ) (η := η)
    c m (by simpa only [c, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc] using hc)
    κ l l' hl (p ≫ ψ) δ (LH.map e ≫ δ') d t t' b (by
      simp only [c, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
      apply (cancel_epi (i.hom.app P)).mp
      rw [Iso.hom_inv_id_app_assoc]
      exact hδ) ht γ h
  rw [hp]
  simpa only [Functor.map_comp, Category.assoc] using hr

end HodgeAtoms.Stack
