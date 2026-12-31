module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) Point
/-- Evaluation at a good pair is bijective when the stable-range comparisons are
isomorphisms and the pullback diagrams commute on triple overlaps. -/
@[blueprint "edidin_graham_equivariant_chow_evaluation"]
theorem edidinGrahamEquivariantChow_evaluation_bijective {t : ℕ} {v d : ℤ}
    {Q : StackOver S} {q : StackOver.Hom Q (BT t)}
    (h : EdidinGrahamChowComparisons q v d) :
    let I := EdidinGrahamStablePair (K := K) t v d
    let A : I → Type (u + 1) := fun a =>
      rationalChowGroup (a.mixed q).X (v + a.pair.dimension - t)
    let B : I → I → Type (u + 1) := fun a b =>
      rationalChowGroup (a.common b q).X (v + a.pair.dimension - t + b.pair.dimension)
    let f : ∀ a b, A a → B a b := fun a b => h.fstPullback a b
    let g : ∀ a b, A b → B a b := fun a b => h.sndPullback a b
    (∀ a b, Function.Bijective (f a b)) →
    (∀ a b, Function.Bijective (g a b)) →
    (∀ a b c : I,
      let abToQuotient : StackOver.Hom (a.common b q) Q :=
        CategoryStruct.comp (obj := Over (schemeStack S))
          (X := (a.common b q).toOver) (Y := (a.mixed q).toOver) (Z := Q.toOver)
          (a.commonFst b q) (a.toQuotient q)
      let W := StackOver.twoFibreProduct abToQuotient (c.toQuotient q)
      let C := rationalChowGroup W.X
        (v + a.pair.dimension - t + b.pair.dimension + c.pair.dimension)
      ∃ (ab : B a b →ₗ[ℚ] C) (ac : B a c →ₗ[ℚ] C) (bc : B b c →ₗ[ℚ] C),
        Function.Injective ac ∧
        (∀ x, ab (f a b x) = ac (f a c x)) ∧
        (∀ x, ab (g a b x) = bc (f b c x)) ∧
        (∀ x, ac (g a c x) = bc (g b c x))) →
    ∀ a : I, Function.Bijective
      (fun (x : edidinGrahamEquivariantChowGroup h) => x.val a) := by
  intro I A B f g fstBijective sndBijective triple a
  let transport : ∀ a b, A a ≃ A b := fun a b =>
    (Equiv.ofBijective (f a b) (fstBijective a b)).trans
      (Equiv.ofBijective (g a b) (sndBijective a b)).symm
  have pullback_transport (b c : I) (x : A b) :
      g b c (transport b c x) = f b c x :=
    (Equiv.ofBijective (g b c) (sndBijective b c)).apply_symm_apply _
  have cocycle (a b c : I) (x : A a) :
      transport b c (transport a b x) = transport a c x := by
    obtain ⟨ab, ac, bc, injective, fromA, fromB, fromC⟩ := triple a b c
    apply (sndBijective a c).injective
    apply injective
    calc
      ac (g a c (transport b c (transport a b x))) =
          bc (g b c (transport b c (transport a b x))) := fromC _
      _ = bc (f b c (transport a b x)) :=
        congrArg bc (pullback_transport b c (transport a b x))
      _ = ab (g a b (transport a b x)) := (fromB _).symm
      _ = ab (f a b x) := congrArg ab (pullback_transport a b x)
      _ = ac (f a c x) := fromA _
      _ = ac (g a c (transport a c x)) := (congrArg ac (pullback_transport a c x)).symm
  have compatibility (x : edidinGrahamEquivariantChowGroup h) (b c : I) :
      transport b c (x.val b) = x.val c := by
    apply (sndBijective b c).injective
    exact (pullback_transport b c (x.val b)).trans (x.property b c)
  have diagonal (x : A a) : transport a a x = x := by
    apply (transport a a).injective
    exact cocycle a a a x
  refine ⟨?_, ?_⟩
  · intro x y eq
    apply Subtype.ext
    funext b
    exact (compatibility x a b).symm.trans ((congrArg (transport a b) eq).trans
      (compatibility y a b))
  · intro x
    refine ⟨⟨fun b => transport a b x, ?_⟩, diagonal x⟩
    intro b c
    change f b c (transport a b x) = g b c (transport a c x)
    rw [← pullback_transport b c (transport a b x), cocycle a b c x]

end HodgeAtoms.Stack
