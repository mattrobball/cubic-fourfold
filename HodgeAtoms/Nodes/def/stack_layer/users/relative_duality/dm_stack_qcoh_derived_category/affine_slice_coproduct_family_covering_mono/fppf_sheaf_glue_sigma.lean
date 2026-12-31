module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.glue_sheaf.underlying.presheaf_glue

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Glue small-valued fppf sheaves over the summands of a disjoint union of schemes. -/
@[blueprint "fppf_sheaf_glue_sigma"]
theorem fppfSheaf_glue_sigma {I : Type v} [Small.{u} I]
    (X : I → Scheme.{u}) (F : I → Sheaf Scheme.fppfTopology.{u} (Type u))
    (q : ∀ i, (F i).obj ⟶ yoneda.obj (X i)) :
    ∃ (S : Sheaf Scheme.fppfTopology.{u} (Type u)) (p : S.obj ⟶ yoneda.obj (∐ X))
      (j : ∀ i, F i ⟶ S), ∀ i, IsPullback (j i).hom (q i) p (yoneda.map (Sigma.ι X i)) := by
  classical
  have cover : Sieve.ofArrows X (Sigma.ι X) ∈ Scheme.fppfTopology (∐ X) :=
    Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _
      (sigmaOpenCover X).mem_grothendieckTopology
  -- A sheaf has exactly one section on an empty scheme.
  let pt (A : Sheaf Scheme.fppfTopology.{u} (Type u)) (V : Scheme.{u}) [IsEmpty V] :=
    Types.isTerminalEquivUnique _
      (A.isTerminalOfBotCover V (Scheme.bot_mem_grothendieckTopology V))
  have empty_ext {V : Scheme.{u}} [IsEmpty V] {Z : Scheme.{u}ᵒᵖ ⥤ Type u}
      (b : Z ⟶ yoneda.obj V) (A : Sheaf Scheme.fppfTopology.{u} (Type u))
      (f g : Z ⟶ A.obj) : f = g := by
    ext T x
    let v : T.unop ⟶ V := b.app T x
    have : IsEmpty T.unop := ⟨fun t => isEmptyElim (v t)⟩
    exact ((pt A T.unop).uniq _).trans ((pt A T.unop).uniq _).symm
  -- Off the diagonal the overlap is empty, so the transition is forced.
  have off (V : Scheme.{u}) (i k : I) (g : V ⟶ X i) (h : V ⟶ X k)
      (w : g ≫ Sigma.ι X i = h ≫ Sigma.ι X k) (e : i ≠ k) : IsEmpty V :=
    isEmpty_of_commSq_sigmaι_of_ne (g := X) (a := g) (b := h) ⟨w⟩ e
  let φ (V : Scheme.{u}) (i k : I) (g : V ⟶ X i) (h : V ⟶ X k)
      (w : g ≫ Sigma.ι X i = h ≫ Sigma.ι X k) :
      pullback (q i) (yoneda.map g) ⟶ pullback (q k) (yoneda.map h) :=
    if e : i = k then by
      subst k
      obtain rfl := (cancel_mono (Sigma.ι X i)).mp w
      exact 𝟙 _
    else by
      have := off V i k g h w e
      let z : yoneda.obj V ⟶ (F k).obj := yonedaEquiv.symm (pt (F k) V).default
      have hz : z ≫ q k = yoneda.map h :=
        empty_ext (𝟙 (yoneda.obj V)) (Scheme.fppfTopology.yoneda.obj (X k)) _ _
      exact pullback.lift (pullback.snd _ _ ≫ z) (pullback.snd _ _)
        (by rw [Category.assoc, hz])
  have hid (V : Scheme.{u}) (i : I) (g : V ⟶ X i)
      (w : g ≫ Sigma.ι X i = g ≫ Sigma.ι X i) : φ V i i g g w = 𝟙 _ := by
    dsimp only [φ]
    rw [dite_eq_left rfl]
  have hs (V : Scheme.{u}) (i k : I) (g : V ⟶ X i) (h : V ⟶ X k)
      (w : g ≫ Sigma.ι X i = h ≫ Sigma.ι X k) :
      φ V i k g h w ≫ pullback.snd _ _ = pullback.snd _ _ := by
    by_cases e : i = k
    · subst k
      obtain rfl := (cancel_mono (Sigma.ι X i)).mp w
      exact (congrArg (fun z => z ≫ pullback.snd (q i) (yoneda.map g))
        (hid V i g w)).trans (Category.id_comp _)
    · simp only [φ, dite_eq_right e, pullback.lift_snd]
  refine (fppfPresheafDescentGlue (Sigma.ι X) cover (fun i => (F i).obj) q
    (fun i => (isSheaf_iff_isSheaf_of_type _ _).mp (F i).property) φ hs ?_ (fun V i g => hid V i g rfl) ?_).elim ?_
  · intro V W r i k g h w
    by_cases e : i = k
    · subst k
      obtain rfl := (cancel_mono (Sigma.ι X i)).mp w
      rw [hid W i (r ≫ g) rfl, hid V i g w, Category.id_comp, Category.comp_id]
    have := off V i k g h w e
    apply pullback.hom_ext
    · exact empty_ext (pullback.snd (q i) (yoneda.map (r ≫ g)) ≫ yoneda.map r) (F k) _ _
    · dsimp only [pullback.map]
      rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hs,
        Category.assoc, hs, pullback.lift_snd]
  · intro V i k l g h b w₁ w₂
    by_cases e : i = k
    · subst k
      obtain rfl := (cancel_mono (Sigma.ι X i)).mp w₁
      exact (congrArg (fun z => z ≫ φ V i l g b w₂)
        (hid V i g w₁)).trans (Category.id_comp _)
    have := off V i k g h w₁ e
    apply pullback.hom_ext
    · exact empty_ext (pullback.snd (q i) (yoneda.map g)) (F l) _ _
    · rw [Category.assoc, hs, hs, hs]
  · intro Y hY
    obtain ⟨p, a, hY, hpb, -⟩ := hY
    exact ⟨⟨Y, hY⟩, p, fun i => ObjectProperty.homMk (a i), hpb⟩

end HodgeAtoms.Stack
