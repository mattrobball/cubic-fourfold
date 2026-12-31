module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.isom_torsor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open HodgeAtoms.Stack.QuotientStack
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack

/-- A stack in groupoids `F` with an object `u` over a `G`-scheme `P`, such that isomorphisms of
pullbacks of `u` are translations by `G` and every object is Zariski locally a pullback of `u`,
is equivalent to the quotient stack `[P/G]`. -/
@[blueprint "HodgeAtoms.Stack.torsorPresentation_exists"]
theorem torsorPresentation_exists {S0 : Scheme.{u}} {G P : Over S0} [GrpObj G] [ModObj G P]
    [Smooth G.hom]
    (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    [F.IsStack (Scheme.fppfTopology.over S0)]
    (u : F.obj ⟨op P⟩)
    (θ : ∀ (T : Over S0) (p q : T ⟶ P) (g : T ⟶ G), g • q = p →
      ((F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u))
    (hθnat : ∀ (T T' : Over S0) (a : T' ⟶ T) (p q : T ⟶ P) (g : T ⟶ G) (h : g • q = p)
      (h' : (a ≫ g) • (a ≫ q) = a ≫ p),
      pullHom (θ T p q g h) a (a ≫ p) (a ≫ q) = θ T' (a ≫ p) (a ≫ q) (a ≫ g) h')
    (hθmul : ∀ (T : Over S0) (p q r : T ⟶ P) (g g' : T ⟶ G) (h : g • q = p) (h' : g' • r = q)
      (h'' : (g * g') • r = p), θ T p q g h ≫ θ T q r g' h' = θ T p r (g * g') h'')
    (hθ : ∀ (T : Over S0) (p q : T ⟶ P)
      (φ : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u),
      ∃! g : T ⟶ G, ∃ h : g • q = p, θ T p q g h = φ)
    (hloc : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩) (x : S.left), ∃ U : S.left.Opens, x ∈ U ∧
      ∃ p : Over.mk (U.ι ≫ S.hom) ⟶ P, Nonempty ((F.map p.op.toLoc).toFunctor.obj u ≅
        (F.map (Over.homMk U.ι : Over.mk (U.ι ≫ S.hom) ⟶ S).op.toLoc).toFunctor.obj ξ)) :
    ∃ Θ : F.StrongTrans (quotientSlice G P),
      (∀ T : Over S0, (Θ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      ∀ S : Over S0,
        let Q : F.obj ⟨op S⟩ → QuotientStackObj G P S := fun ξ => (Θ.app ⟨op S⟩).toFunctor.obj ξ
        ∃ α : ∀ ξ : F.obj ⟨op S⟩, (F.map (Q ξ).eps.op.toLoc).toFunctor.obj u ⟶
            (F.map (Q ξ).π.op.toLoc).toFunctor.obj ξ,
          (∀ (ξ : F.obj ⟨op S⟩) (T : Over S0) (t : T ⟶ S) (p : T ⟶ P)
              (β : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map t.op.toLoc).toFunctor.obj ξ),
              ∃! l : T ⟶ (Q ξ).E, ∃ (h1 : l ≫ (Q ξ).π = t) (h2 : l ≫ (Q ξ).eps = p),
                pullHom (α ξ) l p t h2 h1 = β) ∧
          (∀ (ξ : F.obj ⟨op S⟩) (T : Over S0) (g : T ⟶ G) (l : T ⟶ (Q ξ).E) (p : T ⟶ P)
              (t : T ⟶ S) (h : (g • l) ≫ (Q ξ).eps = p) (h' : g • (l ≫ (Q ξ).eps) = p)
              (h1 : (g • l) ≫ (Q ξ).π = t) (h2 : l ≫ (Q ξ).π = t),
              pullHom (α ξ) (g • l) p t h h1 =
                θ T p (l ≫ (Q ξ).eps) g h' ≫ pullHom (α ξ) l (l ≫ (Q ξ).eps) t rfl h2) ∧
          ∀ (ξ ζ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ),
            let w : Q ξ ⟶ Q ζ := (Θ.app ⟨op S⟩).toFunctor.map a
            ∃ (h1 : w.u ≫ (Q ζ).π = (Q ξ).π) (h2 : w.u ≫ (Q ζ).eps = (Q ξ).eps),
              α ξ ≫ (F.map (Q ξ).π.op.toLoc).toFunctor.map a =
                pullHom (α ζ) w.u (Q ξ).eps (Q ξ).π h2 h1 := by
  have X_ex : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩), _ := fun S ξ =>
    isomTorsor_exists F hG u θ hθnat hθmul hθ S ξ (hloc S ξ)
  choose X α huniv hact using X_ex
  -- translations and the maps of a torsor
  have hπ : ∀ (S : Over S0) (x : QuotientStackObj G P S) (T : Over S0) (g : T ⟶ G)
      (l : T ⟶ x.E), (g • l) ≫ x.π = l ≫ x.π := by
    intro S x T g l
    change (lift g l ≫ γ[G, x.E]) ≫ x.π = l ≫ x.π
    rw [Category.assoc, x.isTorsor.actOver, lift_snd_assoc]
  have hε : ∀ (S : Over S0) (x : QuotientStackObj G P S) (T : Over S0) (g : T ⟶ G)
      (l : T ⟶ x.E), (g • l) ≫ x.eps = g • (l ≫ x.eps) := by
    intro S x T g l
    have := x.isEquivariant
    change (lift g l ≫ γ[G, x.E]) ≫ x.eps = lift g (l ≫ x.eps) ≫ γ[G, P]
    rw [Category.assoc, IsModHom.smul_hom]
    exact lift_whiskerLeft_assoc _ _ _ _
  have hmod : ∀ (S : Over S0) (x y : QuotientStackObj G P S) (w : x.E ⟶ y.E),
      (∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ x.E), (g • l) ≫ w = g • (l ≫ w)) → IsModHom G w := by
    intro S x y w h
    refine { smul_hom := ?_ }
    have key := h (G ⊗ x.E) (fst _ _) (snd _ _)
    change (lift (fst G x.E) (snd G x.E) ≫ γ[G, x.E]) ≫ w =
      lift (fst G x.E) (snd G x.E ≫ w) ≫ γ[G, y.E] at key
    rw [lift_fst_snd, Category.id_comp] at key
    exact key
  have hact' : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩) (T : Over S0) (g : T ⟶ G) (l : T ⟶ (X S ξ).E)
      (p q : T ⟶ P) (t : T ⟶ S) (hq : l ≫ (X S ξ).eps = q) (hθ' : g • q = p)
      (h : (g • l) ≫ (X S ξ).eps = p) (h1 : (g • l) ≫ (X S ξ).π = t)
      (h2 : l ≫ (X S ξ).π = t),
      pullHom (α S ξ) (g • l) p t h h1 = θ T p q g hθ' ≫ pullHom (α S ξ) l q t hq h2 := by
    intro S ξ T g l p q t hq hθ' h h1 h2
    subst hq
    exact hact S ξ T g l p t h hθ' h1 h2
  have hext : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩) (T : Over S0) (l l' : T ⟶ (X S ξ).E)
      (p : T ⟶ P) (t : T ⟶ S) (h1 : l ≫ (X S ξ).π = t) (h2 : l ≫ (X S ξ).eps = p)
      (h1' : l' ≫ (X S ξ).π = t) (h2' : l' ≫ (X S ξ).eps = p),
      pullHom (α S ξ) l p t h2 h1 = pullHom (α S ξ) l' p t h2' h1' → l = l' := by
    intro S ξ T l l' p t h1 h2 h1' h2' h
    exact (huniv S ξ T t p _).unique ⟨h1, h2, rfl⟩ ⟨h1', h2', h.symm⟩
  -- the maps induced by morphisms of `F`
  have w_ex : ∀ (S : Over S0) (ξ ζ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ),
      ∃ w : (X S ξ).E ⟶ (X S ζ).E, ∃ (h1 : w ≫ (X S ζ).π = (X S ξ).π)
        (h2 : w ≫ (X S ζ).eps = (X S ξ).eps),
        pullHom (α S ζ) w (X S ξ).eps (X S ξ).π h2 h1 =
          α S ξ ≫ (F.map (X S ξ).π.op.toLoc).toFunctor.map a := by
    intro S ξ ζ a
    exact (huniv S ζ (X S ξ).E (X S ξ).π (X S ξ).eps
      (α S ξ ≫ (F.map (X S ξ).π.op.toLoc).toFunctor.map a)).exists
  choose w hw1 hw2 hw3 using w_ex
  have w_pt : ∀ (S : Over S0) (ξ ζ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ) (T : Over S0)
      (l : T ⟶ (X S ξ).E) (p : T ⟶ P) (t : T ⟶ S) (hp : l ≫ (X S ξ).eps = p)
      (ht : l ≫ (X S ξ).π = t) (hp' : (l ≫ w S ξ ζ a) ≫ (X S ζ).eps = p)
      (ht' : (l ≫ w S ξ ζ a) ≫ (X S ζ).π = t),
      pullHom (α S ζ) (l ≫ w S ξ ζ a) p t hp' ht' =
        pullHom (α S ξ) l p t hp ht ≫ (F.map t.op.toLoc).toFunctor.map a := by
    intro S ξ ζ a T l p t hp ht hp' ht'
    have key : pullHom (pullHom (α S ζ) (w S ξ ζ a) (X S ξ).eps (X S ξ).π (hw2 S ξ ζ a)
          (hw1 S ξ ζ a)) l p t hp ht =
        pullHom (α S ξ ≫ (F.map (X S ξ).π.op.toLoc).toFunctor.map a) l p t hp ht := by
      rw [hw3]
    rw [pullHom_pullHom _ _ _ _ _ p t _ _ hp ht,
      Pseudofunctor.pullHom_comp _ _ l p t t hp ht ht,
      Pseudofunctor.pullHom_map a (X S ξ).π l t ht] at key
    exact key
  have w_id : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩), w S ξ ξ (𝟙 ξ) = 𝟙 _ := by
    intro S ξ
    refine hext S ξ _ _ _ (X S ξ).eps (X S ξ).π (hw1 _ _ _ _) (hw2 _ _ _ _)
      (Category.id_comp _) (Category.id_comp _) ?_
    rw [hw3, CategoryTheory.Functor.map_id, Category.comp_id, pullHom_id]
  have w_comp : ∀ (S : Over S0) (ξ ζ ζ₂ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ) (b : ζ ⟶ ζ₂),
      w S ξ ζ₂ (a ≫ b) = w S ξ ζ a ≫ w S ζ ζ₂ b := by
    intro S ξ ζ ζ₂ a b
    have e1 : (w S ξ ζ a ≫ w S ζ ζ₂ b) ≫ (X S ζ₂).π = (X S ξ).π := by
      rw [Category.assoc, hw1, hw1]
    have e2 : (w S ξ ζ a ≫ w S ζ ζ₂ b) ≫ (X S ζ₂).eps = (X S ξ).eps := by
      rw [Category.assoc, hw2, hw2]
    refine hext S ζ₂ _ _ _ (X S ξ).eps (X S ξ).π (hw1 _ _ _ _) (hw2 _ _ _ _) e1 e2 ?_
    rw [hw3, w_pt S ζ ζ₂ b _ (w S ξ ζ a) (X S ξ).eps (X S ξ).π (hw2 _ _ _ _) (hw1 _ _ _ _) e2 e1,
      hw3, CategoryTheory.Functor.map_comp, Category.assoc]
  have w_smul : ∀ (S : Over S0) (ξ ζ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ) (T : Over S0) (g : T ⟶ G)
      (l : T ⟶ (X S ξ).E), (g • l) ≫ w S ξ ζ a = g • (l ≫ w S ξ ζ a) := by
    intro S ξ ζ a T g l
    have a1 : ((g • l) ≫ w S ξ ζ a) ≫ (X S ζ).π = l ≫ (X S ξ).π := by
      rw [Category.assoc, hw1, hπ]
    have a2 : ((g • l) ≫ w S ξ ζ a) ≫ (X S ζ).eps = (g • l) ≫ (X S ξ).eps := by
      rw [Category.assoc, hw2]
    have b1 : (l ≫ w S ξ ζ a) ≫ (X S ζ).π = l ≫ (X S ξ).π := by
      rw [Category.assoc, hw1]
    have b2 : (l ≫ w S ξ ζ a) ≫ (X S ζ).eps = l ≫ (X S ξ).eps := by
      rw [Category.assoc, hw2]
    have c1 : (g • (l ≫ w S ξ ζ a)) ≫ (X S ζ).π = l ≫ (X S ξ).π := by
      rw [hπ, b1]
    have c2 : (g • (l ≫ w S ξ ζ a)) ≫ (X S ζ).eps = (g • l) ≫ (X S ξ).eps := by
      rw [hε, b2, hε]
    refine hext S ζ T _ _ ((g • l) ≫ (X S ξ).eps) (l ≫ (X S ξ).π) a1 a2 c1 c2 ?_
    rw [w_pt S ξ ζ a T (g • l) _ _ rfl (hπ _ _ _ _ _) a2 a1,
      hact' S ξ T g l _ (l ≫ (X S ξ).eps) _ rfl (hε _ _ _ _ _).symm rfl (hπ _ _ _ _ _) rfl,
      hact' S ζ T g (l ≫ w S ξ ζ a) _ (l ≫ (X S ξ).eps) _ b2 (hε _ _ _ _ _).symm c2 c1 b1,
      w_pt S ξ ζ a T l _ _ rfl rfl b2 b1, Category.assoc]
  let mor (S : Over S0) (ξ ζ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ) : X S ξ ⟶ X S ζ :=
    { u := w S ξ ζ a
      overT := hw1 S ξ ζ a
      isIso := by
        have : IsGroupoid (F.obj ⟨op S⟩) := hG (op S)
        refine ⟨w S ζ ξ (inv a), ?_, ?_⟩
        · rw [← w_comp, IsIso.hom_inv_id, w_id]
        · rw [← w_comp, IsIso.inv_hom_id, w_id]
      equivariant := hmod S _ _ _ (w_smul S ξ ζ a)
      commutes := hw2 S ξ ζ a }
  let Φ (S : Over S0) : F.obj ⟨op S⟩ ⥤ QuotientStackObj G P S :=
    { obj := X S
      map := fun {ξ ζ} a => mor S ξ ζ a
      map_id := fun ξ => QuotientStackHom.ext (w_id S ξ)
      map_comp := fun {ξ ζ ζ₂} a b => QuotientStackHom.ext (w_comp S ξ ζ ζ₂ a b) }
  -- base change
  let cmp (S S' : Over S0) (b : S' ⟶ S) (T : Over S0) (t' : T ⟶ S') (t : T ⟶ S)
      (h : t' ≫ b = t) (ξ : F.obj ⟨op S⟩) :
      (F.map t.op.toLoc).toFunctor.obj ξ ≅
        (F.map t'.op.toLoc).toFunctor.obj ((F.map b.op.toLoc).toFunctor.obj ξ) :=
    (Cat.Hom.toNatIso (F.mapComp' b.op.toLoc t'.op.toLoc t.op.toLoc (by subst h; rfl))).app ξ
  have κ_ex : ∀ (S S' : Over S0) (b : S' ⟶ S) (ξ : F.obj ⟨op S⟩),
      ∃ κ : (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).E ⟶ (X S ξ).E,
        ∃ (h1 : κ ≫ (X S ξ).π = (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π ≫ b)
          (h2 : κ ≫ (X S ξ).eps = (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).eps),
          pullHom (α S ξ) κ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).eps
              ((X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π ≫ b) h2 h1 =
            α S' ((F.map b.op.toLoc).toFunctor.obj ξ) ≫
              (cmp S S' b _ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π _ rfl ξ).inv := by
    intro S S' b ξ
    exact (huniv S ξ _ _ _ _).exists
  choose κ hκ1 hκ2 hκ3 using κ_ex
  have κ_pt : ∀ (S S' : Over S0) (b : S' ⟶ S) (ξ : F.obj ⟨op S⟩) (T : Over S0)
      (l : T ⟶ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).E) (p : T ⟶ P) (t' : T ⟶ S')
      (t : T ⟶ S) (h : t' ≫ b = t)
      (hp : l ≫ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).eps = p)
      (ht : l ≫ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π = t')
      (hp2 : (l ≫ κ S S' b ξ) ≫ (X S ξ).eps = p) (ht2 : (l ≫ κ S S' b ξ) ≫ (X S ξ).π = t),
      pullHom (α S ξ) (l ≫ κ S S' b ξ) p t hp2 ht2 =
        pullHom (α S' ((F.map b.op.toLoc).toFunctor.obj ξ)) l p t' hp ht ≫
          (cmp S S' b T t' t h ξ).inv := by
    intro S S' b ξ T l p t' t h hp ht hp2 ht2
    subst ht h
    have e0 : l ≫ ((X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π ≫ b) =
        (l ≫ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π) ≫ b := (Category.assoc _ _ _).symm
    have key : pullHom (pullHom (α S ξ) (κ S S' b ξ) _ _ (hκ2 S S' b ξ) (hκ1 S S' b ξ)) l p _
          hp e0 =
        pullHom (α S' ((F.map b.op.toLoc).toFunctor.obj ξ) ≫
          (cmp S S' b _ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π _ rfl ξ).inv) l p _
          hp e0 := by
      rw [hκ3]
    rw [pullHom_pullHom _ _ _ _ _ p _ _ _ hp e0,
      Pseudofunctor.pullHom_comp _ _ l p (l ≫ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π) _
        hp rfl e0] at key
    refine key.trans (congrArg (_ ≫ ·) ?_)
    exact Pseudofunctor.pullHom_mapComp'_inv (F := F) b ξ
      (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π _ rfl l _ _ rfl e0
  have κ_smul : ∀ (S S' : Over S0) (b : S' ⟶ S) (ξ : F.obj ⟨op S⟩) (T : Over S0) (g : T ⟶ G)
      (l : T ⟶ (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).E),
      (g • l) ≫ κ S S' b ξ = g • (l ≫ κ S S' b ξ) := by
    intro S S' b ξ T g l
    let Y := X S' ((F.map b.op.toLoc).toFunctor.obj ξ)
    have a1 : ((g • l) ≫ κ S S' b ξ) ≫ (X S ξ).π = (l ≫ Y.π) ≫ b := by
      rw [Category.assoc, hκ1, ← Category.assoc, hπ]
    have a2 : ((g • l) ≫ κ S S' b ξ) ≫ (X S ξ).eps = (g • l) ≫ Y.eps := by
      rw [Category.assoc, hκ2]
    have b1 : (l ≫ κ S S' b ξ) ≫ (X S ξ).π = (l ≫ Y.π) ≫ b := by
      rw [Category.assoc, hκ1, Category.assoc]
    have b2 : (l ≫ κ S S' b ξ) ≫ (X S ξ).eps = l ≫ Y.eps := by
      rw [Category.assoc, hκ2]
    have c1 : (g • (l ≫ κ S S' b ξ)) ≫ (X S ξ).π = (l ≫ Y.π) ≫ b := by
      rw [hπ, b1]
    have c2 : (g • (l ≫ κ S S' b ξ)) ≫ (X S ξ).eps = (g • l) ≫ Y.eps := by
      rw [hε, b2, hε]
    refine hext S ξ T _ _ ((g • l) ≫ Y.eps) ((l ≫ Y.π) ≫ b) a1 a2 c1 c2 ?_
    rw [κ_pt S S' b ξ T (g • l) _ (l ≫ Y.π) _ rfl rfl (hπ _ _ _ _ _) a2 a1,
      hact' S' _ T g l _ (l ≫ Y.eps) _ rfl (hε _ _ _ _ _).symm rfl (hπ _ _ _ _ _) rfl,
      hact' S ξ T g (l ≫ κ S S' b ξ) _ (l ≫ Y.eps) _ b2 (hε _ _ _ _ _).symm c2 c1 b1]
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (κ_pt S S' b ξ T l _ (l ≫ Y.π) _ rfl rfl rfl b2 b1).symm
  let m (S S' : Over S0) (b : S' ⟶ S) (ξ : F.obj ⟨op S⟩) :
      (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).E ⟶ pullback (X S ξ).π b :=
    pullback.lift (κ S S' b ξ) (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π (hκ1 S S' b ξ)
  have m_fst : ∀ S S' b ξ, m S S' b ξ ≫ pullback.fst (X S ξ).π b = κ S S' b ξ :=
    fun S S' b ξ => pullback.lift_fst _ _ _
  have m_snd : ∀ S S' b ξ, m S S' b ξ ≫ pullback.snd (X S ξ).π b =
      (X S' ((F.map b.op.toLoc).toFunctor.obj ξ)).π := fun S S' b ξ => pullback.lift_snd _ _ _
  have pb_fst : ∀ (S S' : Over S0) (b : S' ⟶ S) (x : QuotientStackObj G P S) (T : Over S0)
      (g : T ⟶ G) (z : T ⟶ (pullbackObj b x).E),
      (show T ⟶ pullback x.π b from g • z) ≫ pullback.fst x.π b =
        g • (show T ⟶ x.E from (show T ⟶ pullback x.π b from z) ≫ pullback.fst x.π b) := by
    intro S S' b x T g z
    have key : pullbackSMul x.π b x.isTorsor.actOver ≫ pullback.fst x.π b =
        (G ◁ pullback.fst x.π b) ≫ γ[G, x.E] := pullback.lift_fst _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (lift g z ≫ ·) key).trans
      (lift_whiskerLeft_assoc _ _ _ _))
  have ν_ex : ∀ (S S' : Over S0) (b : S' ⟶ S) (ξ : F.obj ⟨op S⟩),
      ∃ ν : X S' ((F.map b.op.toLoc).toFunctor.obj ξ) ⟶ pullbackObj b (X S ξ),
        ν.u = m S S' b ξ := by
    intro S S' b ξ
    let Y := X S' ((F.map b.op.toLoc).toFunctor.obj ξ)
    let x := X S ξ
    have n_ex := (huniv S' ((F.map b.op.toLoc).toFunctor.obj ξ) (pullback x.π b)
      (pullback.snd x.π b) (pullback.fst x.π b ≫ x.eps)
      (pullHom (α S ξ) (pullback.fst x.π b) (pullback.fst x.π b ≫ x.eps)
          (pullback.snd x.π b ≫ b) rfl pullback.condition ≫
        (cmp S S' b _ (pullback.snd x.π b) _ rfl ξ).hom)).exists
    obtain ⟨n, hn1, hn2, hn3⟩ := n_ex
    have n_pt : ∀ (T : Over S0) (l : T ⟶ pullback x.π b) (z : T ⟶ x.E) (s : T ⟶ S')
        (hz : l ≫ pullback.fst x.π b = z) (hs : l ≫ pullback.snd x.π b = s) (p : T ⟶ P)
        (t : T ⟶ S) (h : s ≫ b = t) (hz1 : z ≫ x.eps = p) (hz2 : z ≫ x.π = t)
        (h1 : (l ≫ n) ≫ Y.π = s) (h2 : (l ≫ n) ≫ Y.eps = p),
        pullHom (α S' ((F.map b.op.toLoc).toFunctor.obj ξ)) (l ≫ n) p s h2 h1 =
          pullHom (α S ξ) z p t hz1 hz2 ≫ (cmp S S' b T s t h ξ).hom := by
      intro T l z s hz hs p t h hz1 hz2 h1 h2
      subst hz hs h hz1
      have e1 : l ≫ (pullback.fst x.π b ≫ x.eps) = (l ≫ pullback.fst x.π b) ≫ x.eps :=
        (Category.assoc _ _ _).symm
      have e2 : l ≫ (pullback.snd x.π b ≫ b) = (l ≫ pullback.snd x.π b) ≫ b :=
        (Category.assoc _ _ _).symm
      have key : pullHom (pullHom (α S' ((F.map b.op.toLoc).toFunctor.obj ξ)) n _ _ hn2 hn1) l
            ((l ≫ pullback.fst x.π b) ≫ x.eps) (l ≫ pullback.snd x.π b) e1 rfl =
          pullHom (pullHom (α S ξ) (pullback.fst x.π b) (pullback.fst x.π b ≫ x.eps)
              (pullback.snd x.π b ≫ b) rfl pullback.condition ≫
            (cmp S S' b _ (pullback.snd x.π b) _ rfl ξ).hom) l
            ((l ≫ pullback.fst x.π b) ≫ x.eps) (l ≫ pullback.snd x.π b) e1 rfl := by
        rw [hn3]
      rw [pullHom_pullHom _ _ _ _ _ _ _ _ _ e1 rfl,
        Pseudofunctor.pullHom_comp _ _ l _ ((l ≫ pullback.snd x.π b) ≫ b) _ e1 e2 rfl,
        pullHom_pullHom _ _ _ _ _ _ _ _ _ e1 e2] at key
      refine key.trans (congrArg (_ ≫ ·) ?_)
      exact Pseudofunctor.pullHom_mapComp'_hom (F := F) b ξ (pullback.snd x.π b) _ rfl l _ _
        rfl e2
    have nm : n ≫ m S S' b ξ = 𝟙 _ := by
      apply pullback.hom_ext
      · rw [Category.assoc, m_fst, Category.id_comp]
        have a1 : (n ≫ κ S S' b ξ) ≫ x.π = pullback.snd x.π b ≫ b := by
          rw [Category.assoc, hκ1, ← Category.assoc, hn1]
        have a2 : (n ≫ κ S S' b ξ) ≫ x.eps = pullback.fst x.π b ≫ x.eps := by
          rw [Category.assoc, hκ2, hn2]
        refine hext S ξ _ _ _ (pullback.fst x.π b ≫ x.eps) (pullback.snd x.π b ≫ b) a1 a2
          pullback.condition rfl ?_
        rw [κ_pt S S' b ξ _ n _ (pullback.snd x.π b) _ rfl hn2 hn1 a2 a1, hn3, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
      · rw [Category.assoc, m_snd, hn1, Category.id_comp]
    have mn : m S S' b ξ ≫ n = 𝟙 _ := by
      have a1 : (m S S' b ξ ≫ n) ≫ Y.π = Y.π := by
        rw [Category.assoc, hn1, m_snd]
      have a2 : (m S S' b ξ ≫ n) ≫ Y.eps = Y.eps := by
        rw [Category.assoc, hn2, ← Category.assoc, m_fst, hκ2]
      refine hext S' _ _ _ _ Y.eps Y.π a1 a2 (Category.id_comp _) (Category.id_comp _) ?_
      rw [n_pt _ (m S S' b ξ) (κ S S' b ξ) Y.π (m_fst _ _ _ _) (m_snd _ _ _ _) Y.eps (Y.π ≫ b)
        rfl (hκ2 _ _ _ _) (hκ1 _ _ _ _) a1 a2, hκ3, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, pullHom_id]
    refine ⟨{ u := m S S' b ξ
              overT := m_snd S S' b ξ
              isIso := ⟨n, mn, nm⟩
              equivariant := hmod S' _ (pullbackObj b x) _ (fun T g l => ?_)
              commutes := ?_ }, rfl⟩
    · change (g • l) ≫ m S S' b ξ =
        (g • (show T ⟶ (pullbackObj b x).E from l ≫ m S S' b ξ) :
          T ⟶ (pullbackObj b x).E)
      apply pullback.hom_ext
      · refine Eq.trans ?_ (pb_fst S S' b x T g (l ≫ m S S' b ξ)).symm
        rw [Category.assoc, m_fst]
        change (g • l) ≫ κ S S' b ξ = g • ((l ≫ m S S' b ξ) ≫ pullback.fst x.π b)
        rw [Category.assoc, m_fst, κ_smul]
      · refine Eq.trans ?_ (hπ S' (pullbackObj b x) T g (l ≫ m S S' b ξ)).symm
        change ((g • l) ≫ m S S' b ξ) ≫ pullback.snd x.π b =
          (l ≫ m S S' b ξ) ≫ pullback.snd x.π b
        rw [Category.assoc, Category.assoc, m_snd, hπ]
    · change m S S' b ξ ≫ (pullback.fst x.π b ≫ x.eps) = Y.eps
      rw [← Category.assoc, m_fst, hκ2]
  choose ν hν using ν_ex
  -- naturality of the base change isomorphisms
  have ν_nat : ∀ (S S' : Over S0) (b : S' ⟶ S) (ξ ζ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ),
      mor S' _ _ ((F.map b.op.toLoc).toFunctor.map a) ≫ ν S S' b ζ =
        ν S S' b ξ ≫ pullbackHom b (mor S ξ ζ a) := by
    intro S S' b ξ ζ a
    refine QuotientStackHom.ext ?_
    let Y := X S' ((F.map b.op.toLoc).toFunctor.obj ξ)
    let v := w S' _ _ ((F.map b.op.toLoc).toFunctor.map a)
    have key : v ≫ m S S' b ζ = m S S' b ξ ≫
        pullback.map (X S ξ).π b (X S ζ).π b (w S ξ ζ a) (𝟙 _) (𝟙 _)
          (by rw [Category.comp_id, hw1]) (by simp) := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, m_fst, pullback.lift_fst, ← Category.assoc, m_fst]
        have a1 : (v ≫ κ S S' b ζ) ≫ (X S ζ).π = Y.π ≫ b := by
          rw [Category.assoc, hκ1, ← Category.assoc, hw1]
        have a2 : (v ≫ κ S S' b ζ) ≫ (X S ζ).eps = Y.eps := by
          rw [Category.assoc, hκ2, hw2]
        have c1 : (κ S S' b ξ ≫ w S ξ ζ a) ≫ (X S ζ).π = Y.π ≫ b := by
          rw [Category.assoc, hw1, hκ1]
        have c2 : (κ S S' b ξ ≫ w S ξ ζ a) ≫ (X S ζ).eps = Y.eps := by
          rw [Category.assoc, hw2, hκ2]
        refine hext S ζ _ _ _ Y.eps (Y.π ≫ b) a1 a2 c1 c2 ?_
        rw [κ_pt S S' b ζ _ v _ Y.π _ rfl (hw2 _ _ _ _) (hw1 _ _ _ _) a2 a1,
          w_pt S ξ ζ a _ (κ S S' b ξ) _ _ (hκ2 _ _ _ _) (hκ1 _ _ _ _) c2 c1, hκ3, hw3,
          Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·)
          ((Cat.Hom.toNatIso (F.mapComp' b.op.toLoc Y.π.op.toLoc (Y.π ≫ b).op.toLoc
            rfl)).inv.naturality a)
      · rw [Category.assoc, Category.assoc, m_snd, pullback.lift_snd, ← Category.assoc, m_snd,
          Category.comp_id, hw1]
    change v ≫ (ν S S' b ζ).u = (ν S S' b ξ).u ≫
      pullback.map (X S ξ).π b (X S ζ).π b (w S ξ ζ a) (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hw1]) (by simp)
    rw [hν, hν]
    exact key
  have cmp_id : ∀ (S T : Over S0) (t : T ⟶ S) (h : t ≫ 𝟙 S = t) (ξ : F.obj ⟨op S⟩),
      (cmp S S (𝟙 S) T t t h ξ).inv =
        (F.map t.op.toLoc).toFunctor.map ((F.mapId ⟨op S⟩).hom.toNatTrans.app ξ) := by
    intro S T t h ξ
    change (F.mapComp' (𝟙 _) t.op.toLoc t.op.toLoc (Category.id_comp _)).inv.toNatTrans.app ξ = _
    rw [Pseudofunctor.mapComp'_id_comp_inv]
    simp
  have cmp_comp : ∀ (S1 S2 S3 : Over S0) (b1 : S2 ⟶ S1) (b2 : S3 ⟶ S2) (T : Over S0)
      (t3 : T ⟶ S3) (t2 : T ⟶ S2) (t1 : T ⟶ S1) (h2 : t3 ≫ b2 = t2) (h1 : t2 ≫ b1 = t1)
      (h : t3 ≫ (b2 ≫ b1) = t1) (ξ : F.obj ⟨op S1⟩),
      (F.map t3.op.toLoc).toFunctor.map
          ((F.mapComp b1.op.toLoc b2.op.toLoc).hom.toNatTrans.app ξ) ≫
        (cmp S2 S3 b2 T t3 t2 h2 ((F.map b1.op.toLoc).toFunctor.obj ξ)).inv ≫
          (cmp S1 S2 b1 T t2 t1 h1 ξ).inv =
        (cmp S1 S3 (b2 ≫ b1) T t3 t1 h ξ).inv := by
    intro S1 S2 S3 b1 b2 T t3 t2 t1 h2 h1 h ξ
    have key := Pseudofunctor.map_mapComp'_hom_app_comp_mapComp'_inv_app F b1.op.toLoc
      b2.op.toLoc t3.op.toLoc (b1.op.toLoc ≫ b2.op.toLoc) t2.op.toLoc t1.op.toLoc rfl
      (by subst h2; rfl) (by subst h; rfl) (by subst h1 h2; rfl) ξ
    rw [Pseudofunctor.mapComp'_eq_mapComp] at key
    refine (Category.assoc _ _ _).symm.trans ((key =≫ _).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (_ ≫ ·) (Cat.Hom.hom_inv_id_toNatTrans_app _ _)).trans (Category.comp_id _)
  -- the pseudonatural transformation
  let νI (S S' : Over S0) (b : S' ⟶ S) (ξ : F.obj ⟨op S⟩) :
      X S' ((F.map b.op.toLoc).toFunctor.obj ξ) ≅ pullbackObj b (X S ξ) :=
    (Groupoid.isoEquivHom _ _).symm (ν S S' b ξ)
  let Θ : F.StrongTrans (quotientSlice G P) :=
    { app := fun a => (Φ a.as.unop).toCatHom
      naturality := fun {a b} f => Cat.Hom.isoMk (NatIso.ofComponents
        (fun ξ => νI a.as.unop b.as.unop f.as.unop ξ)
        (fun {ξ ζ} g => ν_nat a.as.unop b.as.unop f.as.unop ξ ζ g))
      naturality_naturality := by
        intro a b f g ω
        obtain rfl := LocallyDiscrete.eq_of_hom ω
        obtain rfl : ω = 𝟙 _ := Subsingleton.elim _ _
        rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
        apply Cat.Hom₂.ext
        ext ξ
        refine QuotientStackHom.ext ?_
        change w b.as.unop _ _ (𝟙 ((F.map f).toFunctor.obj ξ)) ≫
          (ν a.as.unop b.as.unop f.as.unop ξ).u = (ν a.as.unop b.as.unop f.as.unop ξ).u ≫ 𝟙 _
        rw [w_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      naturality_id := by
        intro a
        apply Cat.Hom₂.ext
        ext ξ
        refine QuotientStackHom.ext ?_
        let S := a.as.unop
        let e : (F.map (𝟙 S).op.toLoc).toFunctor.obj ξ ⟶ ξ :=
          (F.mapId ⟨op S⟩).hom.toNatTrans.app ξ
        let Y := X S ((F.map (𝟙 S).op.toLoc).toFunctor.obj ξ)
        have key : κ S S (𝟙 S) ξ = w S _ ξ e := by
          have a1 : κ S S (𝟙 S) ξ ≫ (X S ξ).π = Y.π := by
            rw [hκ1, Category.comp_id]
          refine hext S ξ _ _ _ Y.eps Y.π a1 (hκ2 _ _ _ _) (hw1 _ _ _ _) (hw2 _ _ _ _) ?_
          have k := κ_pt S S (𝟙 S) ξ _ (𝟙 Y.E) Y.eps Y.π Y.π (Category.comp_id _)
            (Category.id_comp _) (Category.id_comp _)
            (by rw [Category.id_comp, hκ2]) (by rw [Category.id_comp, a1])
          have hid : ∀ (l : Y.E ⟶ (X S ξ).E) (_ : l = κ S S (𝟙 S) ξ) (h2 : l ≫ (X S ξ).eps = Y.eps)
              (h1 : l ≫ (X S ξ).π = Y.π),
              pullHom (α S ξ) l Y.eps Y.π h2 h1 =
                α S _ ≫ (cmp S S (𝟙 S) Y.E Y.π Y.π (Category.comp_id _) ξ).inv := by
            intro l hl h2 h1
            subst hl
            rw [← pullHom_id (α S ((F.map (𝟙 S).op.toLoc).toFunctor.obj ξ))]
            have h3 : ∀ (l' : Y.E ⟶ (X S ξ).E) (_ : l' = 𝟙 Y.E ≫ κ S S (𝟙 S) ξ)
                (h4 : l' ≫ (X S ξ).eps = Y.eps) (h5 : l' ≫ (X S ξ).π = Y.π)
                (h6 : (𝟙 Y.E ≫ κ S S (𝟙 S) ξ) ≫ (X S ξ).eps = Y.eps)
                (h7 : (𝟙 Y.E ≫ κ S S (𝟙 S) ξ) ≫ (X S ξ).π = Y.π),
                pullHom (α S ξ) l' Y.eps Y.π h4 h5 =
                  pullHom (α S ξ) (𝟙 Y.E ≫ κ S S (𝟙 S) ξ) Y.eps Y.π h6 h7 := by
              intro l' hl' h4 h5 h6 h7
              subst hl'
              rfl
            exact (h3 _ (Category.id_comp _).symm _ _ (by rw [Category.id_comp, hκ2])
              (by rw [Category.id_comp, a1])).trans k
          rw [hid _ rfl, hw3, cmp_id]
          all_goals rfl
        change (ν S S (𝟙 S) ξ).u ≫ pullback.fst (X S ξ).π (𝟙 S) =
          w S _ ξ e ≫ 𝟙 _ ≫ 𝟙 _
        exact (congrArg (· ≫ pullback.fst (X S ξ).π (𝟙 S)) (hν S S (𝟙 S) ξ)).trans
          ((m_fst _ _ _ _).trans (key.trans
            ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))))
      naturality_comp := by
        intro a b c f g
        apply Cat.Hom₂.ext
        ext ξ
        refine QuotientStackHom.ext ?_
        let S1 := a.as.unop
        let S2 := b.as.unop
        let S3 := c.as.unop
        let b1 : S2 ⟶ S1 := f.as.unop
        let b2 : S3 ⟶ S2 := g.as.unop
        let ξ1 := (F.map b1.op.toLoc).toFunctor.obj ξ
        let e : (F.map (b2 ≫ b1).op.toLoc).toFunctor.obj ξ ⟶
            (F.map b2.op.toLoc).toFunctor.obj ξ1 :=
          (F.mapComp b1.op.toLoc b2.op.toLoc).hom.toNatTrans.app ξ
        let Y := X S3 ((F.map (b2 ≫ b1).op.toLoc).toFunctor.obj ξ)
        let v := w S3 _ ((F.map b2.op.toLoc).toFunctor.obj ξ1) e
        change (ν S1 S3 (b2 ≫ b1) ξ).u ≫
            (pullbackLeftPullbackSndIso (X S1 ξ).π b1 b2).inv =
          v ≫ 𝟙 _ ≫ (ν S2 S3 b2 ξ1).u ≫ 𝟙 _ ≫
            pullback.map (X S2 ξ1).π b2 (pullback.snd (X S1 ξ).π b1) b2 (ν S1 S2 b1 ξ).u (𝟙 _)
              (𝟙 _) (by rw [Category.comp_id]; exact (ν S1 S2 b1 ξ).overT.symm) (by simp) ≫ 𝟙 _
        simp only [Category.id_comp, hν]
        have l1 : (pullbackLeftPullbackSndIso (X S1 ξ).π b1 b2).inv ≫
            pullback.fst (pullback.snd (X S1 ξ).π b1) b2 ≫ pullback.fst (X S1 ξ).π b1 =
              pullback.fst (X S1 ξ).π (b2 ≫ b1) := pullbackLeftPullbackSndIso_inv_fst _ _ _
        have l2 : (pullbackLeftPullbackSndIso (X S1 ξ).π b1 b2).inv ≫
            pullback.fst (pullback.snd (X S1 ξ).π b1) b2 ≫ pullback.snd (X S1 ξ).π b1 =
              pullback.snd (X S1 ξ).π (b2 ≫ b1) ≫ b2 := pullbackLeftPullbackSndIso_inv_fst_snd _ _ _
        have l3 : (pullbackLeftPullbackSndIso (X S1 ξ).π b1 b2).inv ≫
            pullback.snd (pullback.snd (X S1 ξ).π b1) b2 = pullback.snd (X S1 ξ).π (b2 ≫ b1) :=
          pullbackLeftPullbackSndIso_inv_snd_snd _ _ _
        have hv1 : v ≫ (X S3 ((F.map b2.op.toLoc).toFunctor.obj ξ1)).π = Y.π := hw1 _ _ _ _
        have hv2 : v ≫ (X S3 ((F.map b2.op.toLoc).toFunctor.obj ξ1)).eps = Y.eps := hw2 _ _ _ _
        have kk : κ S1 S3 (b2 ≫ b1) ξ = v ≫ κ S2 S3 b2 ξ1 ≫ κ S1 S2 b1 ξ := by
          let Z := X S3 ((F.map b2.op.toLoc).toFunctor.obj ξ1)
          let W := X S2 ξ1
          have d1 : (v ≫ κ S2 S3 b2 ξ1) ≫ W.π = Y.π ≫ b2 := by
            rw [Category.assoc, hκ1, ← Category.assoc, hv1]
          have d2 : (v ≫ κ S2 S3 b2 ξ1) ≫ W.eps = Y.eps := by
            rw [Category.assoc, hκ2, hv2]
          have a1 : ((v ≫ κ S2 S3 b2 ξ1) ≫ κ S1 S2 b1 ξ) ≫ (X S1 ξ).π = Y.π ≫ (b2 ≫ b1) := by
            rw [Category.assoc, hκ1, ← Category.assoc, d1]
            exact Category.assoc _ _ _
          have a2 : ((v ≫ κ S2 S3 b2 ξ1) ≫ κ S1 S2 b1 ξ) ≫ (X S1 ξ).eps = Y.eps := by
            rw [Category.assoc, hκ2, d2]
          rw [← Category.assoc]
          refine hext S1 ξ _ _ _ Y.eps (Y.π ≫ (b2 ≫ b1)) (hκ1 _ _ _ _) (hκ2 _ _ _ _) a1 a2 ?_
          have e3 : (Y.π ≫ b2) ≫ b1 = Y.π ≫ (b2 ≫ b1) := Category.assoc _ _ _
          rw [hκ3, κ_pt S1 S2 b1 ξ _ (v ≫ κ S2 S3 b2 ξ1) _ (Y.π ≫ b2) _ e3 d2 d1 a2 a1,
            κ_pt S2 S3 b2 ξ1 _ v _ Y.π (Y.π ≫ b2) rfl hv2 hv1 d2 d1, hw3, Category.assoc,
            Category.assoc]
          exact congrArg (_ ≫ ·)
            (cmp_comp S1 S2 S3 b1 b2 Y.E Y.π (Y.π ≫ b2) _ rfl e3 rfl ξ).symm
        have key : m S1 S3 (b2 ≫ b1) ξ ≫ (pullbackLeftPullbackSndIso (X S1 ξ).π b1 b2).inv =
            v ≫ m S2 S3 b2 ξ1 ≫
              pullback.map (X S2 ξ1).π b2 (pullback.snd (X S1 ξ).π b1) b2 (m S1 S2 b1 ξ) (𝟙 _)
                (𝟙 _) ((Category.comp_id _).trans (m_snd _ _ _ _).symm) (by simp) := by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · simp only [Category.assoc, l1, pullback.lift_fst]
              rw [m_fst, reassoc_of% (m_fst S2 S3 b2 ξ1), m_fst]
              exact kk
            · simp only [Category.assoc, l2, pullback.lift_fst]
              rw [reassoc_of% (m_snd S1 S3 (b2 ≫ b1) ξ), reassoc_of% (m_fst S2 S3 b2 ξ1), m_snd,
                hκ1, reassoc_of% hv1]
          · simp only [Category.assoc, l3, pullback.lift_snd, Category.comp_id]
            rw [m_snd, m_snd, hv1]
        exact key
    }
  -- equivalence on each fibre
  have cover : ∀ (S : Over S0) (x : QuotientStackObj G P S),
      Sieve.ofArrows (fun _ : PUnit.{u + 1} => x.E) (fun _ => x.π) ∈
        (Scheme.fppfTopology.over S0) S := by
    intro S x
    rw [GrothendieckTopology.mem_over_iff]
    have : Sieve.ofArrows (fun _ : PUnit.{u + 1} => x.E.left) (fun _ => x.π.left) ∈
        Scheme.fppfTopology S.left := by
      refine Precoverage.generate_mem_toGrothendieck ?_
      rw [Presieve.ofArrows_pUnit]
      have : Flat x.π.left := x.isTorsor.isFlat
      have : Surjective x.π.left := x.isTorsor.isSurjective
      have : LocallyOfFinitePresentation x.π.left := x.isTorsor.locallyOfFinitePresentation
      exact Scheme.Hom.singleton_mem_fppfPrecoverage x.π.left
    refine Scheme.fppfTopology.superset_covering ?_ this
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro Y f ⟨⟨⟩⟩
    refine ⟨x.E, x.π, 𝟙 _, Sieve.ofArrows_mk _ _ PUnit.unit, ?_⟩
    simp
  have hequiv : ∀ S : Over S0, (Φ S).IsEquivalence := by
    intro S
    have hGS : IsGroupoid (F.obj ⟨op S⟩) := hG (op S)
    have descend : ∀ (ξ ζ : F.obj ⟨op S⟩) (x : QuotientStackObj G P S)
        (φ : (F.map x.π.op.toLoc).toFunctor.obj ξ ⟶ (F.map x.π.op.toLoc).toFunctor.obj ζ),
        (∀ (T : Over S0) (l1 l2 : T ⟶ x.E) (t : T ⟶ S) (h1 : l1 ≫ x.π = t) (h2 : l2 ≫ x.π = t),
          pullHom φ l1 t t h1 h1 = pullHom φ l2 t t h2 h2) →
        ∃ a : ξ ⟶ ζ, (F.map x.π.op.toLoc).toFunctor.map a = φ := by
      intro ξ ζ x φ hφ
      let D := F.toDescentData (fun _ : PUnit.{u + 1} => x.π)
      have ff := F.fullyFaithfulToDescentData (fun _ : PUnit.{u + 1} => x.π) (cover S x)
      let Φ' : D.obj ξ ⟶ D.obj ζ :=
        { hom := fun _ => φ
          comm := by
            intro T q i₁ i₂ f₁ f₂ hf₁ hf₂
            have h := hφ T f₁ f₂ q hf₁ hf₂
            simp only [pullHom] at h
            change (F.map f₁.op.toLoc).toFunctor.map φ ≫
                (F.mapComp' x.π.op.toLoc f₁.op.toLoc q.op.toLoc _).inv.toNatTrans.app ζ ≫
                (F.mapComp' x.π.op.toLoc f₂.op.toLoc q.op.toLoc _).hom.toNatTrans.app ζ =
              ((F.mapComp' x.π.op.toLoc f₁.op.toLoc q.op.toLoc _).inv.toNatTrans.app ξ ≫
                (F.mapComp' x.π.op.toLoc f₂.op.toLoc q.op.toLoc _).hom.toNatTrans.app ξ) ≫
                  (F.map f₂.op.toLoc).toFunctor.map φ
            have h' := congrArg (fun z =>
              (F.mapComp' x.π.op.toLoc f₁.op.toLoc q.op.toLoc
                  (by subst hf₁; rfl)).inv.toNatTrans.app ξ ≫ z ≫
                (F.mapComp' x.π.op.toLoc f₂.op.toLoc q.op.toLoc
                  (by subst hf₂; rfl)).hom.toNatTrans.app ζ) h
            simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app_assoc,
              Cat.Hom.inv_hom_id_toNatTrans_app] at h'
            exact h'.trans ((congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))).trans
              (Category.assoc _ _ _).symm) }
      refine ⟨ff.preimage Φ', ?_⟩
      exact congrArg (fun ψ => ψ.hom PUnit.unit) (ff.map_preimage Φ')
    have faithful : (Φ S).Faithful := by
      refine ⟨fun {ξ ζ} a a' h => ?_⟩
      have hu : w S ξ ζ a = w S ξ ζ a' := congrArg QuotientStackHom.u h
      have hw : α S ξ ≫ (F.map (X S ξ).π.op.toLoc).toFunctor.map a =
          α S ξ ≫ (F.map (X S ξ).π.op.toLoc).toFunctor.map a' := by
        rw [← hw3, ← hw3]
        have key : ∀ (l : (X S ξ).E ⟶ (X S ζ).E) (_ : l = w S ξ ζ a)
            (h2 : l ≫ (X S ζ).eps = (X S ξ).eps) (h1 : l ≫ (X S ζ).π = (X S ξ).π),
            pullHom (α S ζ) l _ _ h2 h1 =
              pullHom (α S ζ) (w S ξ ζ a) _ _ (hw2 _ _ _ _) (hw1 _ _ _ _) := by
          intro l hl h2 h1
          subst hl
          rfl
        exact (key _ hu.symm _ _).symm
      have : IsGroupoid (F.obj ⟨op (X S ξ).E⟩) := hG _
      have h' := (cancel_epi (α S ξ)).1 hw
      have ff := F.fullyFaithfulToDescentData (fun _ : PUnit.{u + 1} => (X S ξ).π)
        (cover S (X S ξ))
      apply ff.map_injective
      ext i
      exact h'
    have full : (Φ S).Full := by
      refine ⟨fun {ξ ζ} v => ?_⟩
      let x := X S ξ
      have : IsGroupoid (F.obj ⟨op x.E⟩) := hG _
      have v1 : v.u ≫ (X S ζ).π = x.π := v.overT
      have v2 : v.u ≫ (X S ζ).eps = x.eps := v.commutes
      let φ := inv (α S ξ) ≫ pullHom (α S ζ) v.u x.eps x.π v2 v1
      have hφα : α S ξ ≫ φ = pullHom (α S ζ) v.u x.eps x.π v2 v1 := by
        simp [φ]
      have v_smul : ∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ x.E),
          (g • l) ≫ v.u = g • (show T ⟶ (X S ζ).E from l ≫ v.u) := by
        intro T g l
        have := v.equivariant
        change (lift g l ≫ γ[G, x.E]) ≫ v.u = lift g (l ≫ v.u) ≫ γ[G, (X S ζ).E]
        rw [Category.assoc, IsModHom.smul_hom]
        exact lift_whiskerLeft_assoc _ _ _ _
      have hl : ∀ (T : Over S0) (l : T ⟶ x.E) (p : T ⟶ P) (t : T ⟶ S) (h2 : l ≫ x.eps = p)
          (h1 : l ≫ x.π = t) (h2' : (l ≫ v.u) ≫ (X S ζ).eps = p)
          (h1' : (l ≫ v.u) ≫ (X S ζ).π = t),
          pullHom (α S ξ) l p t h2 h1 ≫ pullHom φ l t t h1 h1 =
            pullHom (α S ζ) (l ≫ v.u) p t h2' h1' := by
        intro T l p t h2 h1 h2' h1'
        rw [← Pseudofunctor.pullHom_comp _ _ l p t t h2 h1 h1, hφα,
          pullHom_pullHom _ _ _ _ _ p t _ _ h2 h1]
      have hdesc : ∀ (T : Over S0) (l1 l2 : T ⟶ x.E) (t : T ⟶ S) (h1 : l1 ≫ x.π = t)
          (h2 : l2 ≫ x.π = t), pullHom φ l1 t t h1 h1 = pullHom φ l2 t t h2 h2 := by
        intro T l1 l2 t h1 h2
        have := x.isTorsor
        obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) x.π l2 l1 (h2.trans h1.symm)
        change g • l2 = l1 at hg
        subst hg
        have : IsGroupoid (F.obj ⟨op T⟩) := hG (op T)
        have a1 : ((g • l2) ≫ v.u) ≫ (X S ζ).π = t := by rw [Category.assoc, v1, h1]
        have a2 : ((g • l2) ≫ v.u) ≫ (X S ζ).eps = (g • l2) ≫ x.eps := by
          rw [Category.assoc, v2]
        have b1 : (l2 ≫ v.u) ≫ (X S ζ).π = t := by rw [Category.assoc, v1, h2]
        have b2 : (l2 ≫ v.u) ≫ (X S ζ).eps = l2 ≫ x.eps := by rw [Category.assoc, v2]
        have c1 : (g • (show T ⟶ (X S ζ).E from l2 ≫ v.u)) ≫ (X S ζ).π = t := by
          rw [hπ, b1]
        have c2 : (g • (show T ⟶ (X S ζ).E from l2 ≫ v.u)) ≫ (X S ζ).eps =
            (g • l2) ≫ x.eps := by
          rw [hε, b2, hε]
        have k1 := hl T (g • l2) _ t rfl h1 a2 a1
        have k2 := hl T l2 _ t rfl h2 b2 b1
        have k3 : pullHom (α S ζ) ((g • l2) ≫ v.u) ((g • l2) ≫ x.eps) t a2 a1 =
            θ T ((g • l2) ≫ x.eps) (l2 ≫ x.eps) g (hε _ _ _ _ _).symm ≫
              pullHom (α S ζ) (l2 ≫ v.u) (l2 ≫ x.eps) t b2 b1 := by
          have key : ∀ (l : T ⟶ (X S ζ).E)
              (_ : l = g • (show T ⟶ (X S ζ).E from l2 ≫ v.u))
              (h3 : l ≫ (X S ζ).eps = (g • l2) ≫ x.eps) (h4 : l ≫ (X S ζ).π = t),
              pullHom (α S ζ) l ((g • l2) ≫ x.eps) t h3 h4 =
                θ T ((g • l2) ≫ x.eps) (l2 ≫ x.eps) g (hε _ _ _ _ _).symm ≫
                  pullHom (α S ζ) (l2 ≫ v.u) (l2 ≫ x.eps) t b2 b1 := by
            intro l hl' h3 h4
            subst hl'
            exact hact' S ζ T g (l2 ≫ v.u) _ (l2 ≫ x.eps) t b2 (hε _ _ _ _ _).symm c2 c1 b1
          exact key _ (v_smul T g l2) a2 a1
        rw [k3, ← k2, hact' S ξ T g l2 _ (l2 ≫ x.eps) t rfl (hε _ _ _ _ _).symm rfl h1 h2] at k1
        simp only [Category.assoc] at k1
        exact (cancel_epi _).1 ((cancel_epi _).1 k1)
      obtain ⟨a, ha⟩ := descend ξ ζ x φ hdesc
      refine ⟨a, QuotientStackHom.ext ?_⟩
      change w S ξ ζ a = v.u
      refine hext S ζ _ _ _ x.eps x.π (hw1 _ _ _ _) (hw2 _ _ _ _) v1 v2 ?_
      rw [hw3, ← hφα]
      exact congrArg (α S ξ ≫ ·) ha
    have essSurj : (Φ S).EssSurj := by
      refine ⟨fun x => ?_⟩
      have := x.isTorsor
      have torsor_g : ∀ (T : Over S0) (f₁ f₂ : T ⟶ x.E), f₁ ≫ x.π = f₂ ≫ x.π →
          ∃ g : T ⟶ G, g • f₂ = f₁ := by
        intro T f₁ f₂ h
        obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) x.π f₂ f₁ h.symm
        exact ⟨g, hg⟩
      have torsor_unique : ∀ (T : Over S0) (f : T ⟶ x.E) (g g' : T ⟶ G), g • f = g' • f →
          g = g' := by
        intro T f g g' h
        obtain ⟨g0, -, huni⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) x.π f (g' • f)
          (hπ _ _ _ _ _).symm
        exact (huni g h).trans (huni g' rfl).symm
      choose γg hγg using fun (T : Over S0) (f₁ f₂ : T ⟶ x.E) (h : f₁ ≫ x.π = f₂ ≫ x.π) =>
        torsor_g T f₁ f₂ h
      have γε : ∀ (T : Over S0) (f₁ f₂ : T ⟶ x.E) (h : f₁ ≫ x.π = f₂ ≫ x.π),
          γg T f₁ f₂ h • (f₂ ≫ x.eps) = f₁ ≫ x.eps := by
        intro T f₁ f₂ h
        rw [← hε, hγg]
      let eu := (F.map x.eps.op.toLoc).toFunctor.obj u
      let cu (T : Over S0) (f : T ⟶ x.E) :
          (F.map (f ≫ x.eps).op.toLoc).toFunctor.obj u ≅
            (F.map f.op.toLoc).toFunctor.obj eu :=
        (Cat.Hom.toNatIso (F.mapComp' x.eps.op.toLoc f.op.toLoc (f ≫ x.eps).op.toLoc rfl)).app u
      let dhom (T : Over S0) (f₁ f₂ : T ⟶ x.E) (h : f₁ ≫ x.π = f₂ ≫ x.π) :
          (F.map f₁.op.toLoc).toFunctor.obj eu ⟶ (F.map f₂.op.toLoc).toFunctor.obj eu :=
        (cu T f₁).inv ≫ θ T (f₁ ≫ x.eps) (f₂ ≫ x.eps) (γg T f₁ f₂ h) (γε T f₁ f₂ h) ≫
          (cu T f₂).hom
      have θcongr : ∀ (T : Over S0) (p q : T ⟶ P) (g g' : T ⟶ G) (_ : g = g') (k : g • q = p)
          (k' : g' • q = p), θ T p q g k = θ T p q g' k' := by
        intro T p q g g' h k k'
        subst h
        rfl
      have hθone : ∀ (T : Over S0) (q : T ⟶ P) (h : (1 : T ⟶ G) • q = q),
          θ T q q 1 h = 𝟙 _ := by
        intro T q h
        have : IsGroupoid (F.obj ⟨op T⟩) := hG (op T)
        have h1 : ((1 : T ⟶ G) * 1) • q = q := by rw [mul_one, h]
        have h2 := hθmul T q q q 1 1 h h h1
        rw [θcongr T q q _ 1 (mul_one _) h1 h] at h2
        exact (cancel_epi (θ T q q 1 h)).1 (h2.trans (Category.comp_id _).symm)
      let D : F.DescentData (fun _ : PUnit.{u + 1} => x.π) :=
        { obj := fun _ => eu
          hom := fun T q _ _ f₁ f₂ hf₁ hf₂ => dhom T f₁ f₂ (hf₁.trans hf₂.symm)
          pullHom_hom := by
            intro T' T a q q' hq _ _ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
            subst hgf₁ hgf₂
            have h12 : f₁ ≫ x.π = f₂ ≫ x.π := hf₁.trans hf₂.symm
            have h12' : (a ≫ f₁) ≫ x.π = (a ≫ f₂) ≫ x.π := by
              rw [Category.assoc, Category.assoc, h12]
            have e1 : a ≫ (f₁ ≫ x.eps) = (a ≫ f₁) ≫ x.eps := (Category.assoc _ _ _).symm
            have e2 : a ≫ (f₂ ≫ x.eps) = (a ≫ f₂) ≫ x.eps := (Category.assoc _ _ _).symm
            have hg : a ≫ γg T f₁ f₂ h12 = γg T' (a ≫ f₁) (a ≫ f₂) h12' := by
              apply torsor_unique T' (a ≫ f₂)
              rw [hγg, ← ModObj.comp_smul, hγg]
            have k' : (a ≫ γg T f₁ f₂ h12) • ((a ≫ f₂) ≫ x.eps) = (a ≫ f₁) ≫ x.eps := by
              rw [hg, γε]
            have hθa : pullHom (θ T (f₁ ≫ x.eps) (f₂ ≫ x.eps) (γg T f₁ f₂ h12) (γε T f₁ f₂ h12))
                a ((a ≫ f₁) ≫ x.eps) ((a ≫ f₂) ≫ x.eps) e1 e2 =
                  θ T' ((a ≫ f₁) ≫ x.eps) ((a ≫ f₂) ≫ x.eps) (γg T' (a ≫ f₁) (a ≫ f₂) h12')
                    (γε _ _ _ _) := by
              have key : ∀ (p' q'' : T' ⟶ P) (hp : a ≫ (f₁ ≫ x.eps) = p')
                  (hq' : a ≫ (f₂ ≫ x.eps) = q'') (k : (a ≫ γg T f₁ f₂ h12) • q'' = p'),
                  pullHom (θ T (f₁ ≫ x.eps) (f₂ ≫ x.eps) (γg T f₁ f₂ h12) (γε T f₁ f₂ h12))
                    a p' q'' hp hq' = θ T' p' q'' (a ≫ γg T f₁ f₂ h12) k := by
                intro p' q'' hp hq' k
                subst hp hq'
                exact hθnat _ _ _ _ _ _ _ _
              rw [key _ _ e1 e2 k', θcongr T' _ _ _ _ hg k' (γε _ _ _ _)]
            have c1 : pullHom (cu T f₁).inv a (a ≫ f₁) ((a ≫ f₁) ≫ x.eps) rfl e1 =
                (cu T' (a ≫ f₁)).inv :=
              Pseudofunctor.pullHom_mapComp'_inv (F := F) x.eps u f₁ _ rfl a (a ≫ f₁)
                ((a ≫ f₁) ≫ x.eps) rfl e1
            have c2 : pullHom (cu T f₂).hom a ((a ≫ f₂) ≫ x.eps) (a ≫ f₂) e2 rfl =
                (cu T' (a ≫ f₂)).hom :=
              Pseudofunctor.pullHom_mapComp'_hom (F := F) x.eps u f₂ _ rfl a (a ≫ f₂)
                ((a ≫ f₂) ≫ x.eps) rfl e2
            change pullHom ((cu T f₁).inv ≫
                θ T (f₁ ≫ x.eps) (f₂ ≫ x.eps) (γg T f₁ f₂ h12) (γε T f₁ f₂ h12) ≫
                  (cu T f₂).hom) a (a ≫ f₁) (a ≫ f₂) rfl rfl = dhom T' (a ≫ f₁) (a ≫ f₂) h12'
            rw [Pseudofunctor.pullHom_comp _ _ a (a ≫ f₁) ((a ≫ f₁) ≫ x.eps) (a ≫ f₂) rfl e1 rfl,
              Pseudofunctor.pullHom_comp _ _ a ((a ≫ f₁) ≫ x.eps) ((a ≫ f₂) ≫ x.eps) (a ≫ f₂)
                e1 e2 rfl, c1, hθa, c2]
          hom_self := by
            intro T q _ f hf
            have hg : γg T f f rfl = 1 := by
              apply torsor_unique T f
              rw [hγg, one_smul]
            change (cu T f).inv ≫ θ T (f ≫ x.eps) (f ≫ x.eps) (γg T f f rfl) (γε _ _ _ _) ≫
              (cu T f).hom = 𝟙 _
            rw [θcongr T _ _ _ _ hg (γε _ _ _ _) (one_smul _ _), hθone, Category.id_comp,
              Iso.inv_hom_id]
          hom_comp := by
            intro T q _ _ _ f₁ f₂ f₃ hf₁ hf₂ hf₃
            have h12 : f₁ ≫ x.π = f₂ ≫ x.π := hf₁.trans hf₂.symm
            have h23 : f₂ ≫ x.π = f₃ ≫ x.π := hf₂.trans hf₃.symm
            have h13 : f₁ ≫ x.π = f₃ ≫ x.π := hf₁.trans hf₃.symm
            have hg : γg T f₁ f₂ h12 * γg T f₂ f₃ h23 = γg T f₁ f₃ h13 := by
              apply torsor_unique T f₃
              rw [mul_smul, hγg, hγg, hγg]
            have k : (γg T f₁ f₂ h12 * γg T f₂ f₃ h23) • (f₃ ≫ x.eps) = f₁ ≫ x.eps := by
              rw [hg, γε]
            change ((cu T f₁).inv ≫ θ T _ _ (γg T f₁ f₂ h12) (γε _ _ _ _) ≫ (cu T f₂).hom) ≫
                ((cu T f₂).inv ≫ θ T _ _ (γg T f₂ f₃ h23) (γε _ _ _ _) ≫ (cu T f₃).hom) =
              (cu T f₁).inv ≫ θ T _ _ (γg T f₁ f₃ h13) (γε _ _ _ _) ≫ (cu T f₃).hom
            rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
              reassoc_of% (hθmul T _ _ _ _ _ (γε T f₁ f₂ h12) (γε T f₂ f₃ h23) k),
              θcongr T _ _ _ _ hg k (γε _ _ _ _)] }
      have : (F.toDescentData (fun _ : PUnit.{u + 1} => x.π)).IsEquivalence :=
        F.isEquivalence_toDescentData (fun _ : PUnit.{u + 1} => x.π) (cover S x)
      obtain ⟨ξ, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
        (F := F.toDescentData (fun _ : PUnit.{u + 1} => x.π)) D
      let β : eu ⟶ (F.map x.π.op.toLoc).toFunctor.obj ξ := e.inv.hom PUnit.unit
      have hβ : ∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ x.E) (p q : T ⟶ P) (t : T ⟶ S)
          (h2 : (g • l) ≫ x.eps = p) (h1 : (g • l) ≫ x.π = t) (k2 : l ≫ x.eps = q)
          (k1 : l ≫ x.π = t) (hθ' : g • q = p),
          pullHom β (g • l) p t h2 h1 = θ T p q g hθ' ≫ pullHom β l q t k2 k1 := by
        intro T g l p q t h2 h1 k2 k1 hθ'
        subst h2 k2
        have h12 : (g • l) ≫ x.π = l ≫ x.π := hπ _ _ _ _ _
        have hg : γg T (g • l) l h12 = g := by
          apply torsor_unique T l
          rw [hγg]
        have comm := e.inv.comm t (i₁ := PUnit.unit) (i₂ := PUnit.unit) (g • l) l h1 k1
        change (F.map (g • l).op.toLoc).toFunctor.map β ≫
            (F.mapComp' x.π.op.toLoc (g • l).op.toLoc t.op.toLoc _).inv.toNatTrans.app ξ ≫
            (F.mapComp' x.π.op.toLoc l.op.toLoc t.op.toLoc _).hom.toNatTrans.app ξ =
          dhom T (g • l) l h12 ≫ (F.map l.op.toLoc).toFunctor.map β at comm
        have k3 : θ T ((g • l) ≫ x.eps) (l ≫ x.eps) (γg T (g • l) l h12) (γε _ _ _ _) =
            θ T ((g • l) ≫ x.eps) (l ≫ x.eps) g hθ' := θcongr T _ _ _ _ hg _ _
        have comm' := congrArg (fun z => (cu T (g • l)).hom ≫ z ≫
          (F.mapComp' x.π.op.toLoc l.op.toLoc t.op.toLoc
            (by subst k1; rfl)).inv.toNatTrans.app ξ) comm
        simp only [dhom, k3, Category.assoc, Iso.hom_inv_id_assoc,
          Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id] at comm'
        exact comm'
      obtain ⟨k, ⟨k1, k2, k3⟩, -⟩ := huniv S ξ x.E x.π x.eps β
      have kβ : ∀ (T : Over S0) (l : T ⟶ x.E) (p : T ⟶ P) (t : T ⟶ S) (h2 : l ≫ x.eps = p)
          (h1 : l ≫ x.π = t) (h2' : (l ≫ k) ≫ (X S ξ).eps = p)
          (h1' : (l ≫ k) ≫ (X S ξ).π = t),
          pullHom (α S ξ) (l ≫ k) p t h2' h1' = pullHom β l p t h2 h1 := by
        intro T l p t h2 h1 h2' h1'
        rw [← k3, pullHom_pullHom _ _ _ _ _ p t _ _ h2 h1]
      have k_smul : ∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ x.E),
          (g • l) ≫ k = g • (show T ⟶ (X S ξ).E from l ≫ k) := by
        intro T g l
        have a1 : ((g • l) ≫ k) ≫ (X S ξ).π = l ≫ x.π := by rw [Category.assoc, k1, hπ]
        have a2 : ((g • l) ≫ k) ≫ (X S ξ).eps = (g • l) ≫ x.eps := by rw [Category.assoc, k2]
        have b1 : (l ≫ k) ≫ (X S ξ).π = l ≫ x.π := by rw [Category.assoc, k1]
        have b2 : (l ≫ k) ≫ (X S ξ).eps = l ≫ x.eps := by rw [Category.assoc, k2]
        have c1 : (g • (show T ⟶ (X S ξ).E from l ≫ k)) ≫ (X S ξ).π = l ≫ x.π := by
          rw [hπ, b1]
        have c2 : (g • (show T ⟶ (X S ξ).E from l ≫ k)) ≫ (X S ξ).eps = (g • l) ≫ x.eps := by
          rw [hε, b2, hε]
        refine hext S ξ T _ _ ((g • l) ≫ x.eps) (l ≫ x.π) a1 a2 c1 c2 ?_
        rw [kβ T (g • l) _ _ rfl (hπ _ _ _ _ _) a2 a1,
          hβ T g l _ (l ≫ x.eps) _ rfl (hπ _ _ _ _ _) rfl rfl (hε _ _ _ _ _).symm,
          hact' S ξ T g (l ≫ k) _ (l ≫ x.eps) _ b2 (hε _ _ _ _ _).symm c2 c1 b1,
          kβ T l _ _ rfl rfl b2 b1]
      have : IsIso k := by
        have := (X S ξ).isTorsor
        exact isIso_of_torsor_hom (G := G) x.π (X S ξ).π k k1 k_smul
      let v : x ⟶ X S ξ :=
        { u := k
          overT := k1
          isIso := this
          equivariant := hmod S x (X S ξ) k k_smul
          commutes := k2 }
      exact ⟨ξ, ⟨(asIso v).symm⟩⟩
    exact {}
  refine ⟨Θ, fun T => hequiv T, fun S => ⟨α S, huniv S, hact S, fun ξ ζ a => ?_⟩⟩
  exact ⟨hw1 S ξ ζ a, hw2 S ξ ζ a, (hw3 S ξ ζ a).symm⟩

end HodgeAtoms.Stack
