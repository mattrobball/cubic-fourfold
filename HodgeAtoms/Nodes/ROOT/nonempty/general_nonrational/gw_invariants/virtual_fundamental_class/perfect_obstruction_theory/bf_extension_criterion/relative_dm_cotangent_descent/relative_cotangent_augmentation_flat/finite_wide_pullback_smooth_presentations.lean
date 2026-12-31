module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_pullback

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

/-- Stability of properties of projections read on étale presentations under
finite wide pullback over a scheme, in particular for smooth projections. -/
@[blueprint "finite_wide_pullback_smooth_presentations"]
theorem finiteWidePullbackPresentations {I : Type} [Finite I]
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
    {T : Scheme.{u}} (hT : P (𝟙 T)) (Z : I → SchemePresheaf.{u}) (q : ∀ i, Z i ⟶ yoneda.obj T)
    (hZ : ∀ i, IsAlgebraicSpace (Z i))
    (hq : ∀ i, HoldsViaSome P (q i)) :
    IsAlgebraicSpace (widePullback (yoneda.obj T) Z q) ∧
      HoldsViaSome P (WidePullback.base q) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Nat.card I = n := ⟨Nat.card I, rfl⟩
  revert Z
  induction n using Nat.strong_induction_on generalizing I with | _ n ih
  intro Z q hZ hq
  rcases isEmpty_or_nonempty I with hI | hI
  · let l := WidePullback.lift (arrows := q) (𝟙 (yoneda.obj T))
      (fun i => isEmptyElim i) (fun i => isEmptyElim i)
    have lb : l ≫ WidePullback.base q = 𝟙 _ := by
      unfold l
      rw [WidePullback.lift_base]
    have bl : WidePullback.base q ≫ l = 𝟙 _ := by
      apply WidePullback.hom_ext
      · intro i
        exact isEmptyElim i
      · rw [Category.assoc, lb, Category.comp_id, Category.id_comp]
    let e : yoneda.obj T ≅ widePullback (yoneda.obj T) Z q :=
      ⟨l, WidePullback.base q, lb, bl⟩
    refine ⟨IsAlgebraicSpace.of_iso e (.yoneda_obj T), ?_⟩
    apply (holdsViaSome_iff_exists _).mpr
    let _ : IsIso l := ⟨WidePullback.base q, lb, bl⟩
    refine ⟨⟨T, l, EtaleAtlas.of_isIso l⟩, ?_⟩
    change P (yoneda.preimage (l ≫ WidePullback.base q))
    rw [lb, Functor.preimage_id]
    exact hT
  let i : I := Classical.choice hI
  let J := {j : I // j ≠ i}
  let Z' := fun j : J => Z j.val
  let q' : ∀ j : J, Z' j ⟶ yoneda.obj T := fun j => q j.val
  have lt : Nat.card J < n := by
    rw [← hn]
    exact Finite.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp)
  obtain ⟨hZ', hq'⟩ := ih (I := J) (Nat.card J) lt rfl Z' q'
    (fun j => hZ j.val) (fun j => hq j.val)
  let r := WidePullback.lift (arrows := q') (WidePullback.base q)
    (fun j => WidePullback.π q j.val) (fun j => WidePullback.π_arrow q j.val)
  have hr (j : J) : r ≫ WidePullback.π q' j = WidePullback.π q j.val := by
    unfold r
    rw [WidePullback.lift_π]
  have hb : r ≫ WidePullback.base q' = WidePullback.base q := by
    unfold r
    rw [WidePullback.lift_base]
  have pb : IsPullback r (WidePullback.π q i) (WidePullback.base q') (q i) := by
    refine IsPullback.of_isLimit' ⟨hb.trans (WidePullback.π_arrow q i).symm⟩ ?_
    apply PullbackCone.isLimitAux'
    intro s
    let legs (j : I) : s.pt ⟶ Z j :=
      if h : j = i then s.snd ≫ eqToHom (congrArg Z h.symm)
      else s.fst ≫ WidePullback.π q' ⟨j, h⟩
    have hi : legs i = s.snd := by simp [legs]
    have hj (j : J) : legs j.val = s.fst ≫ WidePullback.π q' j := by
      rcases j with ⟨j, hj⟩
      simp only [legs, dite_eq_right hj]
    have hc (j : I) : legs j ≫ q j = s.fst ≫ WidePullback.base q' := by
      by_cases h : j = i
      · subst j
        rw [hi, s.condition]
      · rw [hj ⟨j, h⟩, Category.assoc]
        exact congrArg (s.fst ≫ ·) (WidePullback.π_arrow q' ⟨j, h⟩)
    let l := WidePullback.lift (arrows := q) (s.fst ≫ WidePullback.base q') legs hc
    have hl (j : I) : l ≫ WidePullback.π q j = legs j :=
      WidePullback.lift_π q _ legs hc j
    have lb : l ≫ WidePullback.base q = s.fst ≫ WidePullback.base q' :=
      WidePullback.lift_base q _ legs hc
    refine ⟨l, ?_, (hl i).trans hi, ?_⟩
    · change l ≫ r = s.fst
      apply WidePullback.hom_ext
      · intro j
        rw [Category.assoc, hr, hl, hj]
      · rw [Category.assoc, hb, lb]
    · intro m h₁ h₂
      change m ≫ r = s.fst at h₁
      change m ≫ WidePullback.π q i = s.snd at h₂
      refine WidePullback.hom_ext q m l ?_ ?_
      · intro j
        rw [hl]
        by_cases h : j = i
        · subst j
          exact h₂.trans hi.symm
        · rw [hj ⟨j, h⟩, ← hr ⟨j, h⟩, ← Category.assoc, h₁]
      · rw [lb, ← hb, ← Category.assoc, h₁]
  refine ⟨IsAlgebraicSpace.of_iso pb.isoPullback.symm
    (isAlgebraicSpace_pullback _ _ hZ' (hZ i) (.yoneda_obj T)), ?_⟩
  rw [← hb]
  exact holdsViaSome_of_isPullback pb hq' (hq i)

end HodgeAtoms.Stack
