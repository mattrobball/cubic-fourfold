module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.stage
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.pair_exists

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- A chosen stable pair for degree `i` which is also stable for degree `i - j`. -/
def chosenStablePair (Z : AffineEquivariantDMStack k r) (j : ℕ) (i : ℤ) :
    EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension :=
  Classical.choose (exists_stablePair_both Z j i)

/-- The chosen stable pair is stable for degree `i - j`. -/
theorem chosenStablePair_spec (Z : AffineEquivariantDMStack k r) (j : ℕ) (i : ℤ) :
    Z.toStackOver.chowDimension - (i - (j : ℤ)) < (chosenStablePair Z j i).codim :=
  Classical.choose_spec (exists_stablePair_both Z j i)

/-- The testwise family of the equivariant Chern operation: on each test source, the
total map assembled from the stage Chern operations at the chosen pairs (zero on the
empty source). -/
def chernFamily (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ) :
    EquivariantChowOperators X :=
  open scoped Classical in
  fun a =>
    if h : Nonempty (GeometricPoint a.source.toStackOver.X) then
      equivariantChowTotalMap a.source a.source (fun i => i - (j : ℤ))
        (fun i => stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
          a.source
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action
              a.hom).left E)
          j i h (chosenStablePair a.source j i) (chosenStablePair_spec a.source j i))
    else 0

/-- The value of the Chern family on a homogeneous class, at any stable pair: evaluation
at the pair identifies it with the stage Chern operation computed at that pair. -/
theorem chernFamily_apply_lof
    (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (a : EquivariantChowTest X) (i : ℤ)
    (ha : Nonempty (GeometricPoint a.source.toStackOver.X))
    (b : EdidinGrahamStablePair (K := k) r i a.source.toStackOver.chowDimension)
    (hb : a.source.toStackOver.chowDimension - (i - (j : ℤ)) < (b.codim : ℤ))
    (x : EquivariantChowGroup a.source i) :
    chernFamily X E j a (inc[a.source, i] x) =
      inc[a.source, i - (j : ℤ)]
        (stageChern (Classical.choose (equivariantChernOperations_compatible (K := k)))
          a.source
          (stackFiniteLocallyFree_pullback
            (stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action
              a.hom).left E)
          j i ha b hb x) := by
  have h := stageChern_independent
    (Classical.choose_spec (equivariantChernOperations_compatible (K := k))).2.2.2.2 a.source
    (stackFiniteLocallyFree_pullback
      (stackActionQuotientMap Tgrp a.source.stack X.stack a.source.action X.action a.hom).left E)
    j i ha (chosenStablePair a.source j i) b (chosenStablePair_spec a.source j i) hb
  unfold chernFamily
  rw [dite_eq_left ha, equivariantChowTotalMap_lof]
  exact congrArg _ (LinearMap.congr_fun h x)

/-- The Chern family is homogeneous of degree `-j` at every test: on the `i`-th graded
piece it lands in the `(i - j)`-th piece (and is zero on the empty source). -/
theorem chernFamily_homogeneous
    (X : AffineEquivariantDMStack k r)
    (E : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp X.stack X.action).X) (j : ℕ)
    (a : EquivariantChowTest X) (i : ℤ) (y : EquivariantChowGroup a.source i) :
    ∃ z : EquivariantChowGroup a.source (i - (j : ℤ)),
      chernFamily X E j a (inc[a.source, i] y) = inc[a.source, i - (j : ℤ)] z := by
  by_cases ha : Nonempty (GeometricPoint a.source.toStackOver.X)
  · exact ⟨_, chernFamily_apply_lof X E j a i ha (chosenStablePair a.source j i)
      (chosenStablePair_spec a.source j i) y⟩
  · refine ⟨0, ?_⟩
    have h0 : chernFamily X E j a = 0 := by
      unfold chernFamily
      exact dite_eq_right ha
    rw [h0, map_zero]
    rfl

end HodgeAtoms.Stack
