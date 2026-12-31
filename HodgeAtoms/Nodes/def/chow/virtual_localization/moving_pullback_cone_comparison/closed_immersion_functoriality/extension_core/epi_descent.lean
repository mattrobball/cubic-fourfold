module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

public section

set_option autoImplicit false

open CategoryTheory HomologicalComplex
open DerivedCategory (Q)

namespace HodgeAtoms.Stack

universe w w' w'' v v' v'' u u' u''

variable {A : Type u} {B : Type u'} {C : Type u''} [Category.{v} A] [Category.{v'} B] [Category.{v''} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w'} B] [HasDerivedCategory.{w''} C]
  (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
  (α : DerivedCategory.Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (n : ℤ)

variable {F L α n}

theorem coneSpecialization_epiDescent {G : B ⥤ C} [G.Additive] {H : A ⥤ C} [H.Additive]
    {LG : DerivedCategory B ⥤ DerivedCategory C} {LH : DerivedCategory A ⥤ DerivedCategory C}
    {β : DerivedCategory.Q ⋙ LG ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    {η : DerivedCategory.Q ⋙ LH ⟶ H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q}
    (c : LH ⟶ L ⋙ LG) (m : H ≅ F ⋙ G) {K : CochainComplex A ℤ}
    (hc : c.app (DerivedCategory.Q.obj K) ≫ LG.map (α.app K) ≫
        β.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      η.app K ≫ DerivedCategory.Q.map
        ((NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K))
    {P : DerivedCategory A} {E : DerivedCategory B} {E' : DerivedCategory C}
    {M : B} {M' : C} (ψ : DerivedCategory.Q.obj K ⟶ P)
    (δ : L.obj P ⟶ E) (δ' : LH.obj P ⟶ E') (d : LG.obj E ⟶ E')
    (t : E ⟶ (DerivedCategory.singleFunctor B n).obj M)
    (t' : E' ⟶ (DerivedCategory.singleFunctor C n).obj M') (b : G.obj M ⟶ M') [IsIso b]
    (hδ : δ' = c.app P ≫ LG.map δ ≫ d)
    (ht : d ≫ t' = LG.map t ≫ derivedSingleCochainComparison G LG β n M ≫
      (DerivedCategory.singleFunctor C n).map b)
    {Y : A} (l : K.X n ≅ Y)
    (γ : F.obj Y ⟶ M) (hγ : RepresentsInDegree F L α n K M (L.map ψ ≫ δ ≫ t)
      (F.map l.hom ≫ γ)) (he : Epi (G.map γ)) :
    ∃ γ' : H.obj Y ⟶ M', Epi γ' ∧ RepresentsInDegree H LH η n K M' (LH.map ψ ≫ δ' ≫ t')
      (H.map l.hom ≫ γ') := by
  obtain ⟨v₀,h₀,hv₀⟩ := (representsInDegree_iff _ _ _ _ _ _ _ _).mp hγ
  let v := (G.mapHomologicalComplex (.up ℤ)).map v₀
  have hv : LG.map (L.map ψ ≫ δ ≫ t) ≫ β.app ((CochainComplex.singleFunctor B n).obj M) =
      LG.map (α.app K) ≫ β.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫ Q.map v := by
    have hid : (DerivedCategory.singleFunctorIsoCompQ B n).inv.app M = 𝟙 _ := rfl
    erw [h₀,hid,Category.comp_id,Functor.map_comp,Category.assoc]
    exact congrArg (LG.map (α.app K) ≫ ·) (β.naturality v₀)
  let r := (NatIso.mapHomologicalComplex m (ComplexShape.up ℤ)).hom.app K
  let s := (singleMapHomologicalComplex G (ComplexShape.up ℤ) n).hom.app M
  let Γ := r ≫ v ≫ s
  let z := Γ.f n ≫ (singleObjXSelf (.up ℤ) n (G.obj M)).hom
  have hn : LH.map ψ ≫ c.app P = c.app (Q.obj K) ≫ LG.map (L.map ψ) :=
    c.naturality ψ
  have hr : RepresentsInDegree H LH η n K (G.obj M)
      (c.app (Q.obj K) ≫ LG.map (L.map ψ ≫ δ ≫ t) ≫ derivedSingleCochainComparison G LG β n M) z := by
    refine (representsInDegree_iff _ _ _ _ _ _ _ _).mpr ⟨Γ, ?_, rfl⟩
    rw [derivedSingleCochainComparison_eq_public]
    have hu := congrArg (fun y => c.app (Q.obj K) ≫ y) hv
    rw [← Category.assoc (c.app _) (LG.map (α.app K)), ← Category.assoc _ _ (Q.map v),Category.assoc (c.app _) (LG.map (α.app K)),hc] at hu
    dsimp only [Γ, r, s]
    rw [Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc] at hu ⊢
    have hw := congrArg (fun y => y ≫ Q.map s) hu
    have hid : (DerivedCategory.singleFunctorIsoCompQ C n).inv.app (G.obj M) = 𝟙 _ := rfl
    erw [hid, Category.comp_id]
    simpa only [Category.assoc, Functor.map_comp] using hw
  refine ⟨H.map l.inv ≫ z ≫ b, ?_, ?_⟩
  · have hve : Epi (G.map (v₀.f n)) := by
      have hq : Epi (G.map (F.map l.hom ≫ γ)) := by rw [G.map_comp]; infer_instance
      rw [hv₀,G.map_comp] at hq
      have hcomp := epi_comp (G.map (v₀.f n) ≫ G.map (singleObjXSelf (.up ℤ) n M).hom) (G.map (singleObjXSelf (.up ℤ) n M).inv)
      rw [Category.assoc, ← G.map_comp, Iso.hom_inv_id, G.map_id, Category.comp_id] at hcomp
      exact hcomp
    have hv' : Epi (v.f n) := hve
    have hr' : IsIso (r.f n) := by unfold r; infer_instance
    have hs' : IsIso (s.f n) := by unfold s; infer_instance
    unfold z Γ
    simp only [HomologicalComplex.comp_f]
    infer_instance
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, H.map_id, Category.id_comp,
    hδ, Category.assoc, Category.assoc, ht, ← Category.assoc (LH.map ψ), hn]
  simpa only [Functor.map_comp, Category.assoc] using hr.comp_map b

end HodgeAtoms.Stack
