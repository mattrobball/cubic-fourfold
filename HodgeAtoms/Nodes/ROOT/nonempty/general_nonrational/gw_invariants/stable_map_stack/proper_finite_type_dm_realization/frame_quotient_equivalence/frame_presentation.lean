module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_presentation
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

universe u w

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped MonObj Bicategory

namespace HodgeAtoms.Stack

/-- Let the objects of a stack in groupoids `F` carry `G`-torsors of frames. If there is a framed
object `u` over a `G`-scheme `P` of which every framed object is a unique pullback, then `F` is
equivalent to `[P/G]`, and the torsor of an object is its torsor of frames. -/
@[blueprint "HodgeAtoms.Stack.framePresentation_exists"]
theorem framePresentation_exists {S0 : Scheme.{u}} {G P : Over S0} [GrpObj G] [ModObj G P]
    [Smooth G.hom]
    (F : LocallyDiscrete (Over S0)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S0)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    [F.IsStack (Scheme.fppfTopology.over S0)]
    (Fr : ∀ T : Over S0, F.obj ⟨op T⟩ → Type w)
    (push : ∀ (T : Over S0) (X Y : F.obj ⟨op T⟩), (X ⟶ Y) → Fr T X → Fr T Y)
    (pull : ∀ (T' T : Over S0) (a : T' ⟶ T) (X : F.obj ⟨op T⟩), Fr T X →
      Fr T' ((F.map a.op.toLoc).toFunctor.obj X))
    (push_id : ∀ T X (φ : Fr T X), push T X X (𝟙 X) φ = φ)
    (push_comp : ∀ T X Y Z (f : X ⟶ Y) (g : Y ⟶ Z) (φ : Fr T X),
      push T X Z (f ≫ g) φ = push T Y Z g (push T X Y f φ))
    (pull_push : ∀ T' T (a : T' ⟶ T) X Y (f : X ⟶ Y) (φ : Fr T X),
      pull T' T a Y (push T X Y f φ) =
        push T' _ _ ((F.map a.op.toLoc).toFunctor.map f) (pull T' T a X φ))
    (pull_comp : ∀ T'' T' T (a : T' ⟶ T) (b : T'' ⟶ T') X (φ : Fr T X),
      pull T'' T (b ≫ a) X φ =
        push T'' _ _ ((F.mapComp a.op.toLoc b.op.toLoc).inv.toNatTrans.app X)
          (pull T'' T' b _ (pull T' T a X φ)))
    (act : ∀ (T : Over S0) (X : F.obj ⟨op T⟩), (T ⟶ G) → Fr T X → Fr T X)
    (act_mul : ∀ T X (g g' : T ⟶ G) (φ : Fr T X), act T X (g * g') φ = act T X g (act T X g' φ))
    (push_act : ∀ T X Y (f : X ⟶ Y) (g : T ⟶ G) (φ : Fr T X),
      push T X Y f (act T X g φ) = act T Y g (push T X Y f φ))
    (pull_act : ∀ T' T (a : T' ⟶ T) X (g : T ⟶ G) (φ : Fr T X),
      pull T' T a X (act T X g φ) = act T' _ (a ≫ g) (pull T' T a X φ))
    (torsor : ∀ T X (φ ψ : Fr T X), ∃! g : T ⟶ G, act T X g ψ = φ)
    (u : F.obj ⟨op P⟩) (φu : Fr P u)
    (huniv : ∀ T X (φ : Fr T X), ∃! p : T ⟶ P,
      ∃ f : (F.map p.op.toLoc).toFunctor.obj u ⟶ X, push T _ _ f (pull T P p u φu) = φ)
    (hrigid : ∀ T X (p : T ⟶ P) (f f' : (F.map p.op.toLoc).toFunctor.obj u ⟶ X),
      push T _ _ f (pull T P p u φu) = push T _ _ f' (pull T P p u φu) → f = f')
    (haction : ∀ (T : Over S0) (g : T ⟶ G) (q : T ⟶ P),
      ∃ f : (F.map (g • q).op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u,
        push T _ _ f (pull T P (g • q) u φu) = act T _ g (pull T P q u φu))
    (hloc : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩) (x : S.left), ∃ U : S.left.Opens, x ∈ U ∧
      Nonempty (Fr (Over.mk (U.ι ≫ S.hom))
        ((F.map (Over.homMk U.ι : Over.mk (U.ι ≫ S.hom) ⟶ S).op.toLoc).toFunctor.obj ξ))) :
    ∃ Θ : F.StrongTrans (quotientSlice G P),
      (∀ T : Over S0, (Θ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      ∀ S : Over S0,
        let Q : F.obj ⟨op S⟩ → QuotientStackObj G P S := fun ξ => (Θ.app ⟨op S⟩).toFunctor.obj ξ
        ∃ τ : ∀ ξ : F.obj ⟨op S⟩, Fr (Q ξ).E ((F.map (Q ξ).π.op.toLoc).toFunctor.obj ξ),
          let tr : ∀ (ξ : F.obj ⟨op S⟩) (T : Over S0) (t : T ⟶ S) (l : T ⟶ (Q ξ).E),
              l ≫ (Q ξ).π = t → Fr T ((F.map t.op.toLoc).toFunctor.obj ξ) := fun ξ T t l h =>
            push T _ _ ((F.mapComp' (Q ξ).π.op.toLoc l.op.toLoc t.op.toLoc
              (by subst h; rfl)).inv.toNatTrans.app ξ) (pull T _ l _ (τ ξ))
          (∀ ξ (T : Over S0) (t : T ⟶ S) (φ : Fr T ((F.map t.op.toLoc).toFunctor.obj ξ)),
              ∃! l : T ⟶ (Q ξ).E, ∃ h : l ≫ (Q ξ).π = t, tr ξ T t l h = φ) ∧
          (∀ ξ (T : Over S0) (g : T ⟶ G) (l : T ⟶ (Q ξ).E),
              ∃ h : (g • l) ≫ (Q ξ).π = l ≫ (Q ξ).π,
                tr ξ T _ (g • l) h = act T _ g (tr ξ T _ l rfl)) ∧
          (∀ ξ, ∃ α : (F.map (Q ξ).eps.op.toLoc).toFunctor.obj u ⟶
              (F.map (Q ξ).π.op.toLoc).toFunctor.obj ξ,
              push (Q ξ).E _ _ α (pull (Q ξ).E P (Q ξ).eps u φu) = τ ξ) ∧
          ∀ (ξ ζ : F.obj ⟨op S⟩) (a : ξ ⟶ ζ),
            let v : Q ξ ⟶ Q ζ := (Θ.app ⟨op S⟩).toFunctor.map a
            ∃ h : v.u ≫ (Q ζ).π = (Q ξ).π,
              tr ζ (Q ξ).E (Q ξ).π v.u h =
                push (Q ξ).E _ _ ((F.map (Q ξ).π.op.toLoc).toFunctor.map a) (τ ξ) := by
  have pull_comp' : ∀ (T'' T' T : Over S0) (a : T' ⟶ T) (b : T'' ⟶ T') (c : T'' ⟶ T)
      (h : b ≫ a = c) (X : F.obj ⟨op T⟩) (φ : Fr T X),
      pull T'' T c X φ =
        push T'' _ _ ((F.mapComp' a.op.toLoc b.op.toLoc c.op.toLoc
          (by subst h; rfl)).inv.toNatTrans.app X) (pull T'' T' b _ (pull T' T a X φ)) := by
    intro T'' T' T a b c h X φ
    subst h
    rw [pull_comp]
    have key : F.mapComp' a.op.toLoc b.op.toLoc (b ≫ a).op.toLoc rfl =
        F.mapComp a.op.toLoc b.op.toLoc := F.mapComp'_eq_mapComp _ _
    exact congrArg (fun e => push T'' _ _ (e.inv.toNatTrans.app X)
      (pull T'' T' b _ (pull T' T a X φ))) key.symm
  have hom_inv : ∀ (T : Over S0) (X Y : F.obj ⟨op T⟩) (e : X ≅ Y) (φ : Fr T Y),
      push T X Y e.hom (push T Y X e.inv φ) = φ := by
    intro T X Y e φ
    rw [← push_comp, e.inv_hom_id, push_id]
  -- the translation isomorphisms
  have θex : ∀ (T : Over S0) (p q : T ⟶ P) (g : T ⟶ G), g • q = p →
      ∃ f : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u,
        push T _ _ f (pull T P p u φu) = act T _ g (pull T P q u φu) := by
    intro T p q g h
    subst h
    exact haction T g q
  choose θ hθspec using θex
  have hθuniq : ∀ (T : Over S0) (p q : T ⟶ P) (g : T ⟶ G) (h : g • q = p)
      (f : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u),
      push T _ _ f (pull T P p u φu) = act T _ g (pull T P q u φu) → f = θ T p q g h := by
    intro T p q g h f hf
    exact hrigid T _ p f _ (hf.trans (hθspec T p q g h).symm)
  have hθnat : ∀ (T T' : Over S0) (a : T' ⟶ T) (p q : T ⟶ P) (g : T ⟶ G) (h : g • q = p)
      (h' : (a ≫ g) • (a ≫ q) = a ≫ p),
      pullHom (θ T p q g h) a (a ≫ p) (a ≫ q) = θ T' (a ≫ p) (a ≫ q) (a ≫ g) h' := by
    intro T T' a p q g h h'
    refine hθuniq _ _ _ _ _ _ ?_
    rw [pull_comp' T' T P p a (a ≫ p) rfl u φu, pull_comp' T' T P q a (a ≫ q) rfl u φu]
    change push T' _ _ ((F.mapComp' p.op.toLoc a.op.toLoc (a ≫ p).op.toLoc rfl).hom.toNatTrans.app u
        ≫ (F.map a.op.toLoc).toFunctor.map (θ T p q g h) ≫
          (F.mapComp' q.op.toLoc a.op.toLoc (a ≫ q).op.toLoc rfl).inv.toNatTrans.app u)
        (push T' _ _ ((F.mapComp' p.op.toLoc a.op.toLoc (a ≫ p).op.toLoc rfl).inv.toNatTrans.app u)
          (pull T' T a _ (pull T P p u φu))) =
      act T' _ (a ≫ g)
        (push T' _ _ ((F.mapComp' q.op.toLoc a.op.toLoc (a ≫ q).op.toLoc rfl).inv.toNatTrans.app u)
          (pull T' T a _ (pull T P q u φu)))
    rw [push_comp, push_comp]
    have e1 := hom_inv T' _ _ ((Cat.Hom.toNatIso (F.mapComp' p.op.toLoc a.op.toLoc
      (a ≫ p).op.toLoc rfl)).app u) (pull T' T a _ (pull T P p u φu))
    change push T' _ _ _ (push T' _ _ _ (pull T' T a _ (pull T P p u φu))) = _ at e1
    erw [e1, ← pull_push, hθspec, pull_act, push_act]
    rfl
  have hθmul : ∀ (T : Over S0) (p q r : T ⟶ P) (g g' : T ⟶ G) (h : g • q = p) (h' : g' • r = q)
      (h'' : (g * g') • r = p), θ T p q g h ≫ θ T q r g' h' = θ T p r (g * g') h'' := by
    intro T p q r g g' h h' h''
    refine hθuniq _ _ _ _ _ _ ?_
    rw [push_comp, hθspec, push_act, hθspec, act_mul]
  have hθ : ∀ (T : Over S0) (p q : T ⟶ P)
      (φ : (F.map p.op.toLoc).toFunctor.obj u ⟶ (F.map q.op.toLoc).toFunctor.obj u),
      ∃! g : T ⟶ G, ∃ h : g • q = p, θ T p q g h = φ := by
    intro T p q φ
    obtain ⟨g, hg, huni⟩ := torsor T _ (push T _ _ φ (pull T P p u φu)) (pull T P q u φu)
    have hp : g • q = p := by
      obtain ⟨f, hf⟩ := haction T g q
      exact (huniv T _ (push T _ _ φ (pull T P p u φu))).unique ⟨f, hf.trans hg⟩ ⟨φ, rfl⟩
    refine ⟨g, ⟨hp, (hθuniq T p q g hp φ hg.symm).symm⟩, fun g' hg' => ?_⟩
    obtain ⟨h', e⟩ := hg'
    exact huni g' ((hθspec T p q g' h').symm.trans (congrArg (fun f => push T _ _ f _) e))
  have hloc' : ∀ (S : Over S0) (ξ : F.obj ⟨op S⟩) (x : S.left), ∃ U : S.left.Opens, x ∈ U ∧
      ∃ p : Over.mk (U.ι ≫ S.hom) ⟶ P, Nonempty ((F.map p.op.toLoc).toFunctor.obj u ≅
        (F.map (Over.homMk U.ι : Over.mk (U.ι ≫ S.hom) ⟶ S).op.toLoc).toFunctor.obj ξ) := by
    intro S ξ x
    obtain ⟨U, hx, ⟨φ⟩⟩ := hloc S ξ x
    obtain ⟨p, ⟨f, -⟩, -⟩ := huniv _ _ φ
    have : IsGroupoid (F.obj ⟨op (Over.mk (U.ι ≫ S.hom))⟩) := hG _
    exact ⟨U, hx, p, ⟨asIso f⟩⟩
  obtain ⟨Θ, hequiv, hΘ⟩ := torsorPresentation_exists F hG u θ hθnat hθmul hθ hloc'
  refine ⟨Θ, hequiv, fun S => ?_⟩
  intro Q
  obtain ⟨α, huE, heq, hnat⟩ := hΘ S
  let τ (ξ : F.obj ⟨op S⟩) : Fr (Q ξ).E ((F.map (Q ξ).π.op.toLoc).toFunctor.obj ξ) :=
    push (Q ξ).E _ _ (α ξ) (pull (Q ξ).E P (Q ξ).eps u φu)
  refine ⟨τ, ?_⟩
  intro tr
  have key : ∀ (ξ : F.obj ⟨op S⟩) (T : Over S0) (l : T ⟶ (Q ξ).E) (p : T ⟶ P) (t : T ⟶ S)
      (h2 : l ≫ (Q ξ).eps = p) (h1 : l ≫ (Q ξ).π = t),
      tr ξ T t l h1 = push T _ _ (pullHom (α ξ) l p t h2 h1) (pull T P p u φu) := by
    intro ξ T l p t h2 h1
    change push T _ _ ((F.mapComp' (Q ξ).π.op.toLoc l.op.toLoc t.op.toLoc _).inv.toNatTrans.app ξ)
        (pull T _ l _ (push (Q ξ).E _ _ (α ξ) (pull (Q ξ).E P (Q ξ).eps u φu))) = _
    rw [pull_comp' T (Q ξ).E P (Q ξ).eps l p h2 u φu, pull_push]
    change _ = push T _ _
      ((F.mapComp' (Q ξ).eps.op.toLoc l.op.toLoc p.op.toLoc (by subst h2; rfl)).hom.toNatTrans.app u
        ≫ (F.map l.op.toLoc).toFunctor.map (α ξ) ≫
          (F.mapComp' (Q ξ).π.op.toLoc l.op.toLoc t.op.toLoc
            (by subst h1; rfl)).inv.toNatTrans.app ξ)
      (push T _ _ ((F.mapComp' (Q ξ).eps.op.toLoc l.op.toLoc p.op.toLoc
          (by subst h2; rfl)).inv.toNatTrans.app u)
        (pull T (Q ξ).E l _ (pull (Q ξ).E P (Q ξ).eps u φu)))
    rw [push_comp, push_comp]
    have e1 := hom_inv T _ _ ((Cat.Hom.toNatIso (F.mapComp' (Q ξ).eps.op.toLoc l.op.toLoc
      p.op.toLoc (by subst h2; rfl))).app u)
      (pull T (Q ξ).E l _ (pull (Q ξ).E P (Q ξ).eps u φu))
    change push T _ _ _ (push T _ _ _ (pull T (Q ξ).E l _ (pull (Q ξ).E P (Q ξ).eps u φu))) = _
      at e1
    erw [e1]
    rfl
  -- translations of points of the torsors
  have hπ : ∀ (x : QuotientStackObj G P S) (T : Over S0) (g : T ⟶ G) (l : T ⟶ x.E),
      (g • l) ≫ x.π = l ≫ x.π := by
    intro x T g l
    change (lift g l ≫ γ[G, x.E]) ≫ x.π = l ≫ x.π
    rw [Category.assoc, x.isTorsor.actOver, lift_snd_assoc]
  have hε : ∀ (x : QuotientStackObj G P S) (T : Over S0) (g : T ⟶ G) (l : T ⟶ x.E),
      (g • l) ≫ x.eps = g • (l ≫ x.eps) := by
    intro x T g l
    have := x.isEquivariant
    change (lift g l ≫ γ[G, x.E]) ≫ x.eps = lift g (l ≫ x.eps) ≫ γ[G, P]
    rw [Category.assoc, IsModHom.smul_hom]
    exact lift_whiskerLeft_assoc _ _ _ _
  refine ⟨fun ξ T t φ => ?_, fun ξ T g l => ?_, fun ξ => ⟨α ξ, rfl⟩, fun ξ ζ a => ?_⟩
  · obtain ⟨p, ⟨β, hβ⟩, hpu⟩ := huniv T _ φ
    obtain ⟨l, ⟨h1, h2, h3⟩, hlu⟩ := huE ξ T t p β
    refine ⟨l, ⟨h1, ?_⟩, fun l' hl' => ?_⟩
    · rw [key ξ T l p t h2 h1, h3, hβ]
    · obtain ⟨h1', h'⟩ := hl'
      rw [key ξ T l' _ t rfl h1'] at h'
      have hp : l' ≫ (Q ξ).eps = p := hpu _ ⟨_, h'⟩
      refine hlu l' ⟨h1', hp, ?_⟩
      refine hrigid T _ p _ _ ?_
      rw [hβ]
      have k2 := key ξ T l' p t hp h1'
      have k1 := key ξ T l' _ t rfl h1'
      exact k2.symm.trans (k1.trans h')
  · refine ⟨hπ _ _ _ _, ?_⟩
    have h' : g • (l ≫ (Q ξ).eps) = (g • l) ≫ (Q ξ).eps := (hε _ _ _ _).symm
    rw [key ξ T (g • l) _ _ rfl (hπ _ _ _ _), key ξ T l _ _ rfl rfl,
      heq ξ T g l _ _ rfl h' (hπ _ _ _ _) rfl, push_comp, hθspec, push_act]
  · obtain ⟨h1, h2, h3⟩ := hnat ξ ζ a
    refine ⟨h1, ?_⟩
    rw [key ζ (Q ξ).E _ (Q ξ).eps (Q ξ).π h2 h1, ← h3, push_comp]

end HodgeAtoms.Stack
