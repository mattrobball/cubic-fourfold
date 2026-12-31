module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.square_evaluation
public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite

universe w t s

set_option quotPrecheck false in
local notation "ŷ(" J ", " X ")" => (presheafToSheaf J (Type _)).obj (yoneda.obj X)

set_option quotPrecheck false in
local notation "δ(" J ", " X ")" =>
  ((sheafificationAdjunction J (Type _)).unit.app (yoneda.obj X)).app (op X) (𝟙 X)

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {E : Type t} [Category.{s} E] (p : E ⥤ C) (q : E ⥤ D)
    (v : GeometricMorphism J K)
    (d : v.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (A : E) (P : (v.L.obj ŷ(J, p.obj A)).obj.obj (op (q.obj A)))
    (hP : (geometricChartComparison p q v d A).hom.app (op (q.obj A)) P = δ(K, q.obj A))

set_option backward.isDefEq.respectTransparency false in
include hP in
theorem markedChartUnitPoint {M : Sheaf J (Type w)} {N : Sheaf K (Type w)}
    (k : ŷ(J, p.obj A) ⟶ M) (l : v.L.obj M ⟶ N) :
    (d.hom.app N).app (op A)
      ((v.adj.homEquiv _ _ l).hom.app (op (p.obj A)) (k.hom.app (op (p.obj A)) δ(J, p.obj A))) =
    l.hom.app (op (q.obj A)) ((v.L.map k).hom.app (op (q.obj A)) P) := by
  let c := geometricChartComparison p q v d A
  have : IsIso c := geometricChartComparison_isIso p q v d A
  have he : (inv c).hom.app (op (q.obj A)) δ(K, q.obj A) = P := by
    rw [← hP]
    exact congrArg (fun h => h.hom.app (op (q.obj A)) P) (IsIso.hom_inv_id c)
  have h := comparison_apply_eval p q v d A (inv c) (IsIso.hom_inv_id c) N
    (k ≫ v.adj.homEquiv _ _ l)
  rw [← Adjunction.homEquiv_naturality_left, Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left] at h
  exact h.trans (congrArg (fun z => l.hom.app (op (q.obj A))
    ((v.L.map k).hom.app (op (q.obj A)) z)) he)

set_option backward.isDefEq.respectTransparency false in
include hP in
theorem markedChartUnitTransport {B : E} (b : B ⟶ A) :
    (d.hom.app (v.L.obj ŷ(J, p.obj A))).app (op B)
      ((v.adj.unit.app ŷ(J, p.obj A)).hom.app (op (p.obj B))
        ((ŷ(J, p.obj A)).obj.map (p.map b).op δ(J, p.obj A))) =
    (v.L.obj ŷ(J, p.obj A)).obj.map (q.map b).op P := by
  let M := ŷ(J, p.obj A)
  have h := markedChartUnitPoint p q v d A P hP (𝟙 M) (𝟙 (v.L.obj M))
  erw [Adjunction.homEquiv_unit, v.R.map_id, Category.comp_id, v.L.map_id] at h
  have hs : (d.hom.app (v.L.obj M)).app (op A)
      ((v.adj.unit.app M).hom.app (op (p.obj A)) δ(J, p.obj A)) = P := h
  have hn := ConcreteCategory.congr_hom ((v.adj.unit.app M).hom.naturality (p.map b).op)
    δ(J, p.obj A)
  have hd := ConcreteCategory.congr_hom ((d.hom.app (v.L.obj M)).naturality b.op)
    ((v.adj.unit.app M).hom.app (op (p.obj A)) δ(J, p.obj A))
  exact (congrArg ((d.hom.app (v.L.obj M)).app (op B)) hn).trans
    (hd.trans (congrArg ((v.L.obj M).obj.map (q.map b).op) hs))

set_option backward.isDefEq.respectTransparency false in
theorem markedChartPointMate {f g : GeometricMorphism J K} (s : GeometricMorphism.Iso f g)
    (M : Sheaf J (Type w)) :
    f.adj.homEquiv _ _ (s.alpha.hom.app M) ≫ s.beta.hom.app (g.L.obj M) =
      g.adj.unit.app M := by
  rw [Adjunction.homEquiv_unit, Category.assoc]
  exact congrArg (fun a => a.app M) s.unit_compat

set_option backward.isDefEq.respectTransparency false in
include hP in
theorem markedChartPointReindex {E' : Type*} [Category* E'] (L : E' ⥤ E) (u : E' ⥤ C) (z : E' ⥤ D)
    (hu : L ⋙ p = u) (hz : L ⋙ q = z)
    (m : v.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj u.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj z.op)
    (hm : ∀ M N (a : M ⟶ v.R.obj N) x y y', HEq y y' →
        HEq ((m.hom.app N).app x (a.hom.app (u.op.obj x) y))
          ((d.hom.app N).app (L.op.obj x) (a.hom.app (p.op.obj (L.op.obj x)) y')))
    (B : E') (b : L.obj B ⟶ A) (j : u.obj B ⟶ p.obj A) (τ : z.obj B ⟶ q.obj A)
    (hj : HEq (p.map b) j) (hτ : HEq (q.map b) τ)
    (N : Sheaf K (Type w)) (l : v.L.obj ŷ(J, p.obj A) ⟶ N) :
    (m.hom.app N).app (op B)
      ((v.adj.homEquiv _ _ l).hom.app (op (u.obj B))
        ((ŷ(J, p.obj A)).obj.map j.op δ(J, p.obj A))) =
    l.hom.app (op (z.obj B)) ((v.L.obj ŷ(J, p.obj A)).obj.map τ.op P) := by
  subst u z
  cases eq_of_heq hj
  cases eq_of_heq hτ
  let X := ŷ(J, p.obj A)
  let x := X.obj.map (p.map b).op δ(J, p.obj A)
  refine (eq_of_heq (hm X N _ (op B) x x HEq.rfl)).trans ?_
  have h := markedChartUnitTransport p q v d A P hP b
  have hnat := ConcreteCategory.congr_hom
    (congrArg (fun k => k.app (op (L.obj B))) (d.hom.naturality l))
      ((v.adj.unit.app X).hom.app (op (p.obj (L.obj B))) x)
  rw [Adjunction.homEquiv_unit]
  exact hnat.trans (congrArg (l.hom.app (op (q.obj (L.obj B)))) h)

set_option backward.isDefEq.respectTransparency false in
theorem markedChartUnitSquare {C' D' : Type w} [SmallCategory C'] [SmallCategory D']
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    (f : GeometricMorphism J J') (v' : GeometricMorphism J' K') (g : GeometricMorphism K K')
    (s : GeometricMorphism.Iso (f.comp v') (v.comp g)) (X : Sheaf J (Type w)) :
    f.adj.homEquiv _ _ (v'.adj.unit.app (f.L.obj X)) ≫
      s.beta.hom.app (v'.L.obj (f.L.obj X)) =
      v.adj.homEquiv _ _ (g.adj.homEquiv _ _ (s.alpha.inv.app X)) := by
  have h := markedChartPointMate s X
  have he := congrArg (fun a => a ≫ (v.comp g).R.map (s.alpha.inv.app X)) h
  erw [Category.assoc, ← s.beta.hom.naturality, ← Category.assoc,
    ← Adjunction.homEquiv_naturality_right, s.alpha.hom_inv_id_app] at he
  have H : (f.comp v').adj.homEquiv _ _ (𝟙 ((f.comp v').L.obj X)) ≫
      s.beta.hom.app ((f.comp v').L.obj X) =
      (v.comp g).adj.homEquiv _ _ (s.alpha.inv.app X) := he
  change (f.adj.comp v'.adj).homEquiv _ _ (𝟙 _) ≫ _ =
    (v.adj.comp g.adj).homEquiv _ _ _ at H
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv] at H
  change f.adj.homEquiv _ _ (v'.adj.homEquiv _ _ (𝟙 (v'.L.obj (f.L.obj X)))) ≫
    s.beta.hom.app (v'.L.obj (f.L.obj X)) = _ at H
  erw [Adjunction.homEquiv_unit v'.adj, v'.R.map_id, Category.comp_id] at H
  exact H

set_option backward.isDefEq.respectTransparency false in
include hP in
/-- The global inverse image comparison transports the normalized chart point, as detected
by the direct image comparison on the same chart. -/
@[blueprint "HodgeAtoms.Stack.markedChartGlobalPoint"]
theorem markedChartGlobalPoint
    {C' D' : Type w} [SmallCategory C'] [SmallCategory D']
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {E' : Type*} [Category* E'] (p' : E' ⥤ C') (q' : E' ⥤ D')
    (v' : GeometricMorphism J' K')
    (d' : v'.R ⋙ sheafToPresheaf J' (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p'.op ≅
      sheafToPresheaf K' (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q'.op)
    (B : E') (P' : (v'.L.obj ŷ(J', p'.obj B)).obj.obj (op (q'.obj B)))
    (hP' : (geometricChartComparison p' q' v' d' B).hom.app (op (q'.obj B)) P' = δ(K', q'.obj B))
    (f : GeometricMorphism J J') (g : GeometricMorphism K K')
    (s : GeometricMorphism.Iso (f.comp v') (v.comp g))
    (F : C' ⥤ C) [F.IsContinuous J' J] (ε : f.L ≅ F.sheafPushforwardContinuous (Type w) J' J)
    (L : E' ⥤ E) (z : E' ⥤ D)
    (hu : L ⋙ p = p' ⋙ F) (hz : L ⋙ q = z)
    (m : v.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj (p' ⋙ F).op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj z.op)
    (n : g.R ⋙ sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj z.op ≅
      sheafToPresheaf K' (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q'.op)
    (hm : ∀ M N (a : M ⟶ v.R.obj N) x y y', HEq y y' →
        HEq ((m.hom.app N).app x (a.hom.app ((p' ⋙ F).op.obj x) y))
          ((d.hom.app N).app (L.op.obj x) (a.hom.app (p.op.obj (L.op.obj x)) y')))
    (b : L.obj B ⟶ A) (j : F.obj (p'.obj B) ⟶ p.obj A) (τ : z.obj B ⟶ q.obj A)
    (hj : HEq (p.map b) j) (hτ : HEq (q.map b) τ)
    (G : D' ⥤ D) [G.IsContinuous K' K] (e : g.L ≅ G.sheafPushforwardContinuous (Type w) K' K)
    (i : G.obj (q'.obj B) ⟶ z.obj B)
    (hn : ∀ M N (l : g.L.obj M ⟶ N) y,
        (n.hom.app N).app (op B) ((g.adj.homEquiv M N l).hom.app (op (z.obj B)) y) =
          l.hom.app (op (q'.obj B)) ((e.inv.app M).hom.app (op (q'.obj B))
            (M.obj.map i.op y)))
    :
    let X := ŷ(J, p.obj A)
    let x := X.obj.map j.op δ(J, p.obj A)
    let y := (ε.inv.app X).hom.app (op (p'.obj B)) x
    let N := v'.L.obj (f.L.obj X)
    (d'.hom.app N).app (op B) ((v'.adj.unit.app (f.L.obj X)).hom.app (op (p'.obj B)) y) =
      (n.hom.app N).app (op B) ((m.hom.app (g.R.obj N)).app (op B)
        ((s.beta.hom.app N).hom.app (op (F.obj (p'.obj B)))
          ((f.adj.homEquiv _ _ (v'.adj.unit.app (f.L.obj X))).hom.app (op (F.obj (p'.obj B))) x))) →
    ∃ k : ŷ(J', p'.obj B) ⟶ f.L.obj X,
      k.hom.app (op (p'.obj B)) δ(J', p'.obj B) = y ∧
      (s.alpha.hom.app X).hom.app (op (q'.obj B)) ((v'.L.map k).hom.app (op (q'.obj B)) P') =
        (e.inv.app (v.L.obj X)).hom.app (op (q'.obj B)) ((v.L.obj X).obj.map (i ≫ τ).op P) := by
  intro X x y N hs
  obtain ⟨k,hk⟩ := (bijective_eval_sheafify_yoneda (p'.obj B) (f.L.obj X)).surjective y
  change k.hom.app (op (p'.obj B)) δ(J', p'.obj B) = y at hk
  refine ⟨k,hk,?_⟩
  have h₁ := markedChartUnitPoint p' q' v' d' B P' hP' k (𝟙 N)
  erw [Adjunction.homEquiv_unit, v'.R.map_id, Category.comp_id, hk] at h₁
  have h₂ := markedChartUnitSquare v f v' g s X
  have h₃ := markedChartPointReindex p q v d A P hP L (p' ⋙ F) z hu hz m hm B b j τ hj hτ
    (g.R.obj N) (g.adj.homEquiv _ _ (s.alpha.inv.app X))
  have h₄ := hn (v.L.obj X) N (s.alpha.inv.app X) ((v.L.obj X).obj.map τ.op P)
  have hβ := congrArg (fun a => a.hom.app (op (F.obj (p'.obj B))) x) h₂
  have hv : (v'.L.map k).hom.app (op (q'.obj B)) P' =
      (s.alpha.inv.app X).hom.app (op (q'.obj B))
        ((e.inv.app (v.L.obj X)).hom.app (op (q'.obj B)) ((v.L.obj X).obj.map (i ≫ τ).op P)) := by
    rw [op_comp, (v.L.obj X).obj.map_comp, ConcreteCategory.comp_apply]
    exact h₁.symm.trans (hs.trans ((congrArg (fun a => (n.hom.app N).app (op B)
      ((m.hom.app (g.R.obj N)).app (op B) a)) hβ).trans
        ((congrArg ((n.hom.app N).app (op B)) h₃).trans h₄)))
  rw [hv]
  exact congrArg (fun a => a.hom.app (op (q'.obj B))
    ((e.inv.app (v.L.obj X)).hom.app (op (q'.obj B)) ((v.L.obj X).obj.map (i ≫ τ).op P)))
      (s.alpha.inv_hom_id_app X)
end HodgeAtoms.Stack
