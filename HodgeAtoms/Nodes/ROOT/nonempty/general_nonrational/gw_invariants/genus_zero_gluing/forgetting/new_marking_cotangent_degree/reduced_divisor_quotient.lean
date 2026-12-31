module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.AlgebraicGeometry.Scheme.ZeroLocusComponents

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- A function vanishing on a reduced principal Cartier divisor is uniquely
divisible by its equation, even on a nonaffine open. -/
@[blueprint "HodgeAtoms.Stack.existsUniqueQuotientOfReducedDivisor"]
theorem existsUniqueQuotientOfReducedDivisor {X : Scheme.{u}} {W : X.Opens}
    (a b : Γ(X, W))
    (hb : ∀ (x : X) (hx : x ∈ W),
      IsSMulRegular (X.presheaf.stalk x) (X.presheaf.germ W x hx b) ∧
      (Ideal.span {X.presheaf.germ W x hx b}).IsRadical)
    (hz : X.basicOpen a ≤ X.basicOpen b) :
    ∃! h : Γ(X, W), a = b * h := by
  classical
  have loc (x : W) : ∃ (U : X.Opens) (_ : x.val ∈ U) (i : U ⟶ W) (s : Γ(X, U)),
      X.presheaf.map i.op a = X.presheaf.map i.op b * s := by
    have ha : X.presheaf.germ W x.val x.property a ∈
        Ideal.span {X.presheaf.germ W x.val x.property b} := by
      rw [← (hb x x.property).2.radical, Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro I ⟨hle, hp⟩
      let q : Spec (X.presheaf.stalk x.val) := ⟨I, hp⟩
      by_contra hn
      exact (TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff x.property b q).mp
        (hz ((TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_mem_basicOpen_iff
          x.property a q).mpr hn)) (hle (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨V, hx, s, hs⟩ := X.presheaf.exists_germ_eq t
    let i : W ⊓ V ⟶ W := homOfLE inf_le_left
    let j : W ⊓ V ⟶ V := homOfLE inf_le_right
    have he : X.presheaf.germ W x x.property a =
        X.presheaf.germ (W ⊓ V) x ⟨x.property, hx⟩
          (X.presheaf.map i.op b * X.presheaf.map j.op s) := by
      erw [map_mul, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply, hs, ht]
    obtain ⟨U, hU, l, k, h⟩ := X.presheaf.germ_eq (V := W ⊓ V) x.val x.property ⟨x.property, hx⟩ _ _ he
    refine ⟨U, hU, l, X.presheaf.map k.op (X.presheaf.map j.op s), ?_⟩
    rw [h, map_mul, ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
    rfl
  choose U cover i s hs using loc
  have hg (x : W) (y : X) (hy : y ∈ U x) :
      X.presheaf.germ W y ((i x).le hy) a =
        X.presheaf.germ W y ((i x).le hy) b * X.presheaf.germ (U x) y hy (s x) := by
    have h := congrArg (X.presheaf.germ (U x) y hy) (hs x)
    rwa [map_mul, X.presheaf.germ_res_apply, X.presheaf.germ_res_apply] at h
  have compat : TopCat.Presheaf.IsCompatible X.presheaf U s := by
    intro x y
    apply TopCat.Presheaf.section_ext X.sheaf
    intro t ht
    erw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    apply (hb t ((i x).le ht.1)).1
    exact (hg x t ht.1).symm.trans (hg y t ht.2)
  have hcov : W ≤ iSup U := fun x hx => (le_iSup U (⟨x,hx⟩ : W)) (cover ⟨x,hx⟩)
  obtain ⟨h0, hh, -⟩ := X.sheaf.existsUnique_gluing' U W i hcov s compat
  let h : Γ(X, W) := h0
  have he : a = b * h := by
    apply TopCat.Presheaf.section_ext X.sheaf
    intro x hx
    have e := hg ⟨x,hx⟩ x (cover ⟨x,hx⟩)
    erw [← hh, X.presheaf.germ_res_apply] at e
    erw [map_mul]
    exact e
  refine ⟨h, he, fun t ht => ?_⟩
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  apply (hb x hx).1
  have e := congrArg (X.presheaf.germ W x hx) (ht.symm.trans he)
  rwa [map_mul, map_mul] at e

end HodgeAtoms.Stack
