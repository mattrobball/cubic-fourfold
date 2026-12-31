module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite

universe w t s

set_option quotPrecheck false in
local notation "ŷ(" J ", " X ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj X)

set_option quotPrecheck false in
local notation "δ(" J ", " X ")" =>
  ((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj X)).app (op X) (𝟙 X)

section Eval

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasWeakSheafify J (Type w)]

/-- Maps out of a sheafified representable are sections, by evaluation at the tautological
section. -/
theorem bijective_eval_sheafify_yoneda (X : C) (G : Sheaf J (Type w)) :
    Function.Bijective (fun h : ŷ(J, X) ⟶ G => h.hom.app (op X) δ(J, X)) := by
  have h0 : (fun h : ŷ(J, X) ⟶ G => h.hom.app (op X) δ(J, X)) =
      ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj X) G).trans yonedaEquiv := by
    funext h
    change _ = yonedaEquiv ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj X) G h)
    rw [Adjunction.homEquiv_unit, yonedaEquiv_comp]
    rfl
  rw [h0]
  exact Equiv.bijective _

/-- Evaluation at the tautological section turns composition with the map of sheafified
representables into restriction. -/
theorem eval_sheafify_yoneda_map {X X' : C} (k : X' ⟶ X) {G : Sheaf J (Type w)}
    (h : ŷ(J, X) ⟶ G) :
    ((presheafToSheaf J (Type w)).map (yoneda.map k) ≫ h).hom.app (op X') δ(J, X') =
      G.obj.map k.op (h.hom.app (op X) δ(J, X)) := by
  have h1 : ((presheafToSheaf J (Type w)).map (yoneda.map k)).hom.app (op X') δ(J, X') =
      (ŷ(J, X)).obj.map k.op δ(J, X) := by
    have e1 := congrArg (fun a => a.app (op X') (𝟙 X'))
      ((sheafificationAdjunction J (Type w)).unit.naturality (yoneda.map k))
    have e2 := congrArg (fun a => a (𝟙 X))
      (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).naturality k.op)
    refine Eq.trans e1.symm (Eq.trans ?_ e2)
    exact congrArg (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj X)).app (op X'))
      ((Category.id_comp k).trans (Category.comp_id k).symm)
  refine Eq.trans (congrArg (h.hom.app (op X')) h1) ?_
  exact congrArg (fun a => a δ(J, X)) (h.hom.naturality k.op)

end Eval

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]

/-- **Sections of a direct image.** If the inverse image of the sheafified representable of `X` is
the sheafified representable of `Y`, then the sections of a direct image over `X` are the sections
over `Y`, naturally in the sheaf. -/
theorem exists_sectionIso (g : GeometricMorphism J K) {X : C} {Y : D}
    (ρ : g.L.obj ŷ(J, X) ≅ ŷ(K, Y)) :
    ∃ σ : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op X) ≅
        sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op Y),
      ∀ (G : Sheaf K (Type w)) (h : ŷ(J, X) ⟶ g.R.obj G),
        σ.hom.app G (h.hom.app (op X) δ(J, X)) =
          (ρ.inv ≫ (g.adj.homEquiv _ _).symm h).hom.app (op Y) δ(K, Y) := by
  let E : ∀ G : Sheaf K (Type w), (g.R.obj G).obj.obj (op X) ≃ G.obj.obj (op Y) := fun G =>
    (Equiv.ofBijective _ (bijective_eval_sheafify_yoneda X (g.R.obj G))).symm.trans
      ((g.adj.homEquiv ŷ(J, X) G).symm.trans
        ((ρ.homFromEquiv (Z := G)).trans
          (Equiv.ofBijective _ (bijective_eval_sheafify_yoneda Y G))))
  have hE : ∀ (G : Sheaf K (Type w)) (h : ŷ(J, X) ⟶ g.R.obj G),
      E G (h.hom.app (op X) δ(J, X)) =
        (ρ.inv ≫ (g.adj.homEquiv _ _).symm h).hom.app (op Y) δ(K, Y) := by
    intro G h
    exact congrArg (fun k => (ρ.inv ≫ (g.adj.homEquiv ŷ(J, X) G).symm k).hom.app (op Y) δ(K, Y))
      ((Equiv.ofBijective _ (bijective_eval_sheafify_yoneda X (g.R.obj G))).symm_apply_apply h)
  refine ⟨NatIso.ofComponents (fun G => (E G).toIso) ?_, hE⟩
  intro G G' φ
  ext x
  obtain ⟨h, rfl⟩ := (bijective_eval_sheafify_yoneda X (g.R.obj G)).2 x
  change E G' ((h ≫ g.R.map φ).hom.app (op X) δ(J, X)) =
    φ.hom.app (op Y) (E G (h.hom.app (op X) δ(J, X)))
  rw [hE, hE, Adjunction.homEquiv_naturality_right_symm, ← Category.assoc]
  rfl

/-- The comparison of sections is compatible with restriction, when the comparisons of
representables are. -/
theorem sectionIso_naturality (g : GeometricMorphism J K) {X X' : C} {Y Y' : D}
    (ρ : g.L.obj ŷ(J, X) ≅ ŷ(K, Y)) (ρ' : g.L.obj ŷ(J, X') ≅ ŷ(K, Y'))
    (σ : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op X) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op Y))
    (σ' : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op X') ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op Y'))
    (hσ : ∀ (G : Sheaf K (Type w)) (h : ŷ(J, X) ⟶ g.R.obj G),
      σ.hom.app G (h.hom.app (op X) δ(J, X)) =
        (ρ.inv ≫ (g.adj.homEquiv _ _).symm h).hom.app (op Y) δ(K, Y))
    (hσ' : ∀ (G : Sheaf K (Type w)) (h : ŷ(J, X') ⟶ g.R.obj G),
      σ'.hom.app G (h.hom.app (op X') δ(J, X')) =
        (ρ'.inv ≫ (g.adj.homEquiv _ _).symm h).hom.app (op Y') δ(K, Y'))
    (k : X' ⟶ X) (l : Y' ⟶ Y)
    (hk : g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map k)) ≫ ρ.hom =
      ρ'.hom ≫ (presheafToSheaf K (Type w)).map (yoneda.map l))
    (G : Sheaf K (Type w)) (x : (g.R.obj G).obj.obj (op X)) :
    σ'.hom.app G ((g.R.obj G).obj.map k.op x) = G.obj.map l.op (σ.hom.app G x) := by
  obtain ⟨h, rfl⟩ := (bijective_eval_sheafify_yoneda X (g.R.obj G)).2 x
  have hk' : ρ'.inv ≫ g.L.map ((presheafToSheaf J (Type w)).map (yoneda.map k)) =
      (presheafToSheaf K (Type w)).map (yoneda.map l) ≫ ρ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hk]
  refine (congrArg (σ'.hom.app G) (eval_sheafify_yoneda_map k h).symm).trans ?_
  refine (hσ' G _).trans (Eq.trans ?_ (congrArg (G.obj.map l.op) (hσ G h)).symm)
  refine Eq.trans ?_ (eval_sheafify_yoneda_map l _)
  rw [Adjunction.homEquiv_naturality_left_symm, reassoc_of% hk']

/-- A comparison of direct images with restriction along functors is given, on sections, by the
chart comparison map of sheafified representables. -/
theorem comparison_apply_eval {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
    (g : GeometricMorphism J K)
    (d : g.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (A : E) (c : ŷ(K, q.obj A) ⟶ g.L.obj ŷ(J, p.obj A))
    (hc : geometricChartComparison p q g d A ≫ c = 𝟙 _)
    (G : Sheaf K (Type w)) (h : ŷ(J, p.obj A) ⟶ g.R.obj G) :
    (d.hom.app G).app (op A) (h.hom.app (op (p.obj A)) δ(J, p.obj A)) =
      (c ≫ (g.adj.homEquiv _ _).symm h).hom.app (op (q.obj A)) δ(K, q.obj A) := by
  set m := c ≫ (g.adj.homEquiv _ _).symm h with hm
  have h1 : g.adj.homEquiv _ _ (geometricChartComparison p q g d A) ≫ g.R.map m = h := by
    rw [← Adjunction.homEquiv_naturality_right, hm, reassoc_of% hc, Equiv.apply_symm_apply]
  have h2 : (g.adj.homEquiv _ _ (geometricChartComparison p q g d A)).hom.app (op (p.obj A))
      δ(J, p.obj A) = (d.inv.app ŷ(K, q.obj A)).app (op A) δ(K, q.obj A) := by
    rw [geometricChartComparison_def, Equiv.apply_symm_apply]
    have h3 := (sheafificationAdjunction J (Type w)).homEquiv_unit
      (f := ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj (p.obj A))
        (g.R.obj ŷ(K, q.obj A))).symm (yonedaEquiv.symm
          ((d.inv.app ŷ(K, q.obj A)).app (op A) δ(K, q.obj A))))
    rw [Equiv.apply_symm_apply] at h3
    have h4 := congrArg yonedaEquiv h3
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp] at h4
    exact h4.symm
  have h5 : h.hom.app (op (p.obj A)) δ(J, p.obj A) =
      (d.inv.app G).app (op A) (m.hom.app (op (q.obj A)) δ(K, q.obj A)) := by
    refine Eq.trans (congrArg (fun a => a.hom.app (op (p.obj A)) δ(J, p.obj A)) h1.symm) ?_
    refine Eq.trans (congrArg ((g.R.map m).hom.app (op (p.obj A))) h2) ?_
    exact (congrArg (fun a => a.app (op A) δ(K, q.obj A)) (d.inv.naturality m)).symm
  refine (congrArg _ h5).trans ?_
  exact congrArg (fun a => a.app (op A) (m.hom.app (op (q.obj A)) δ(K, q.obj A)))
    (d.inv_hom_id_app G)

end HodgeAtoms.Stack
