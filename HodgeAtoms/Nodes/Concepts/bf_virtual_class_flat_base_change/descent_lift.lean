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

/-- If the arrow on the first chart is represented only after pullback,
the descent square still gives a representative on the refined chart. -/
theorem exists_representative_after_descent {G : B ⥤ C} [G.Additive] {H : A ⥤ C} [H.Additive]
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
    (t' : E' ⟶ (DerivedCategory.singleFunctor C n).obj M') (b : G.obj M ⟶ M')
    (hδ : δ' = c.app P ≫ LG.map δ ≫ d)
    (ht : d ≫ t' = LG.map t ≫ derivedSingleCochainComparison G LG β n M ≫
      (DerivedCategory.singleFunctor C n).map b)
    {Y : A} (l : K.X n ≅ Y) [IsIso (α.app K)]
    (v : (G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶
      (G.mapHomologicalComplex (.up ℤ)).obj ((CochainComplex.singleFunctor B n).obj M))
    (hv : LG.map (inv (α.app K) ≫ L.map ψ ≫ δ ≫ t) ≫
      β.app ((CochainComplex.singleFunctor B n).obj M) =
      β.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫ Q.map v) :
    ∃ γ : H.obj Y ⟶ M', RepresentsInDegree H LH η n K M' (LH.map ψ ≫ δ' ≫ t')
      (H.map l.hom ≫ γ) := by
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
    have hu := congrArg (fun y => c.app (Q.obj K) ≫ LG.map (α.app K) ≫ y) hv
    rw [← Category.assoc (LG.map (α.app K)), ← LG.map_comp, IsIso.hom_inv_id_assoc,
      ← Category.assoc (LG.map (α.app K)), ← Category.assoc (c.app _) _ (Q.map v), hc] at hu
    dsimp only [Γ, r, s]
    rw [Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc] at hu ⊢
    have hw := congrArg (fun y => y ≫ Q.map s) hu
    have hid : (DerivedCategory.singleFunctorIsoCompQ C n).inv.app (G.obj M) = 𝟙 _ := rfl
    erw [hid, Category.comp_id]
    simpa only [Category.assoc, Functor.map_comp] using hw
  refine ⟨H.map l.inv ≫ z ≫ b, ?_⟩
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, H.map_id, Category.id_comp,
    hδ, Category.assoc, Category.assoc, ht, ← Category.assoc (LH.map ψ), hn]
  simpa only [Functor.map_comp, Category.assoc] using hr.comp_map b

end HodgeAtoms.Stack
