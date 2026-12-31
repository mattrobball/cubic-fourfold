module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Algebra.Group.Equiv.Basic

public section

open CategoryTheory Opposite

namespace HodgeAtoms

universe u v w u₁ u₂ u₃ u₄ u₅ u₆ u₇

/-- Two elements of a presheaf which both represent it are related by a unique isomorphism. -/
theorem exists_iso_of_bijective_presheaf_map {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type w)
    {U V : C} (s : P.obj (op U)) (t : P.obj (op V))
    (hs : ∀ W : C, Function.Bijective (fun a : W ⟶ U => P.map a.op s))
    (ht : ∀ W : C, Function.Bijective (fun a : W ⟶ V => P.map a.op t)) :
    ∃ e : U ≅ V, P.map e.hom.op t = s := by
  have hcomp : ∀ {A B C' : C} (a : A ⟶ B) (b : B ⟶ C') (x : P.obj (op C')),
      P.map (a ≫ b).op x = P.map a.op (P.map b.op x) := fun a b x => by
    rw [op_comp, P.map_comp]
    rfl
  have hid : ∀ (A : C) (x : P.obj (op A)), P.map (𝟙 A).op x = x := fun A x => by
    rw [op_id, P.map_id]
    rfl
  obtain ⟨α, hα⟩ := (ht U).2 s
  obtain ⟨β, hβ⟩ := (hs V).2 t
  replace hα : P.map α.op t = s := hα
  replace hβ : P.map β.op s = t := hβ
  refine ⟨⟨α, β, (hs U).1 ?_, (ht V).1 ?_⟩, hα⟩
  · change P.map (α ≫ β).op s = P.map (𝟙 U).op s
    rw [hcomp, hid, hβ, hα]
  · change P.map (β ≫ α).op t = P.map (𝟙 V).op t
    rw [hcomp, hid, hα, hβ]

/-- Restricting a representing element along an isomorphism gives a representing element. -/
theorem bijective_presheaf_map_of_isIso {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Type w)
    {U V : C} (s : P.obj (op U))
    (hs : ∀ W : C, Function.Bijective (fun a : W ⟶ U => P.map a.op s))
    (e : V ⟶ U) [IsIso e] (W : C) :
    Function.Bijective (fun a : W ⟶ V => P.map a.op (P.map e.op s)) := by
  have h : (fun a : W ⟶ V => P.map a.op (P.map e.op s)) =
      (fun b : W ⟶ U => P.map b.op s) ∘ (fun a => a ≫ e) := by
    funext a
    change _ = P.map (a ≫ e).op s
    rw [op_comp, P.map_comp]
    rfl
  rw [h]
  exact (hs W).comp ⟨fun _ _ hab => (cancel_mono e).1 hab, fun b => ⟨b ≫ inv e, by simp⟩⟩

/-- A universal property of extension of scalars is carried along additive equivalences which
match the scalar actions and the two maps. -/
theorem existsUnique_semilinear_of_addEquiv
    {M : Type u₁} {M' : Type u₂} {N : Type u₃} {N' : Type u₄} [AddCommGroup M]
    [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N'] (σ : M ≃+ N) (σ' : M' ≃+ N')
    {C : Type u₅} {D : Type u₆} (sM : C → M → M) (sN : C → N → N)
    (hσ : ∀ c x, σ (sM c x) = sN c (σ x)) (sM' : D → M' → M') (sN' : D → N' → N')
    (hσ' : ∀ d x, σ' (sM' d x) = sN' d (σ' x)) (a : C → D) (κ : M → M') (pub : N → N')
    (hκ : ∀ x, σ' (κ x) = pub (σ x)) (T : Type u₇) [AddCommGroup T] (sT : D → T → T)
    (huniv : ∀ g : M → T, (∀ x y, g (x + y) = g x + g y) →
      (∀ c x, g (sM c x) = sT (a c) (g x)) →
      ∃! g' : M' → T, (∀ x y, g' (x + y) = g' x + g' y) ∧
        (∀ d z, g' (sM' d z) = sT d (g' z)) ∧ ∀ x, g' (κ x) = g x)
    (g : N → T) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ c n, g (sN c n) = sT (a c) (g n)) :
    ∃! g' : N' → T, (∀ x y, g' (x + y) = g' x + g' y) ∧
      (∀ d w, g' (sN' d w) = sT d (g' w)) ∧ ∀ n, g' (pub n) = g n := by
  obtain ⟨g', ⟨g'add, g's, g'κ⟩, g'uniq⟩ := huniv (fun x => g (σ x))
    (fun x y => by rw [map_add, hadd]) (fun c x => by rw [hσ, hsmul])
  have hs : ∀ d w, σ'.symm (sN' d w) = sM' d (σ'.symm w) := fun d w => by
    apply σ'.injective
    rw [hσ', σ'.apply_symm_apply, σ'.apply_symm_apply]
  refine ⟨fun w => g' (σ'.symm w), ⟨fun x y => ?_, fun d w => ?_, fun n => ?_⟩, ?_⟩
  · change g' (σ'.symm (x + y)) = _
    rw [map_add]
    exact g'add _ _
  · change g' (σ'.symm (sN' d w)) = _
    rw [hs]
    exact g's _ _
  · obtain ⟨x, rfl⟩ := σ.surjective n
    change g' (σ'.symm (pub (σ x))) = _
    rw [← hκ, σ'.symm_apply_apply]
    exact g'κ x
  · intro g'' ⟨g''add, g''s, g''g⟩
    have h := g'uniq (fun z => g'' (σ' z)) ⟨fun x y => (congrArg g'' (map_add σ' x y)).trans
      (g''add _ _), fun d z => (congrArg g'' (hσ' d z)).trans (g''s _ _),
      fun x => (congrArg g'' (hκ x)).trans (g''g _)⟩
    funext w
    have := congrFun h (σ'.symm w)
    rwa [σ'.apply_symm_apply] at this

end HodgeAtoms
