module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed

import HodgeAtoms.Nodes.«def».chow.eg_mixed_comparison_geometry
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "Tgrp" t => TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
local notation "T" t => Grp.X (Tgrp t)
local notation "BT" t => quotientStackOver (T t) Point

/-- For a coherent split-torus action on a separated finite-type Deligne–Mumford stack over a
field, the Edidin–Graham mixed-space comparison hypotheses hold in every degree `v` (with integer
dimension parameter `d` given by the supremum in `ℤ` of the local dimensions at geometric points
when that set is nonempty and bounded above, and `d = 0` otherwise, in particular when `X` has no
geometric point), and when `X` has a geometric point the pairwise comparisons are bijective with
compatible triple overlaps so that evaluation at every stable good pair is bijective. -/
@[blueprint "equivariant_chow_stable_evaluation"]
theorem equivariantChow_stableEvaluation (t : ℕ)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (Tgrp t)) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (v : ℤ) :
    let X₀ := StackOver.ofSlice X.val X.property.1 X.property.2
    let q := stackActionQuotientForget (Tgrp t) X A
    let d : ℤ := sSup {m : ℤ | ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x m}
    ∃ h : EdidinGrahamChowComparisons q v d,
      Nonempty (GeometricPoint X₀.X) →
        let I := EdidinGrahamStablePair (K := K) t v d
        let A_fam : I → Type (u + 1) := fun a =>
          rationalChowGroup (a.mixed q).X (v + a.pair.dimension - t)
        let B_fam : I → I → Type (u + 1) := fun a b =>
          rationalChowGroup (a.common b q).X (v + a.pair.dimension - t + b.pair.dimension)
        let f : ∀ a b, A_fam a → B_fam a b := fun a b => h.fstPullback a b
        let g : ∀ a b, A_fam b → B_fam a b := fun a b => h.sndPullback a b
        (∀ a b, Function.Bijective (f a b)) ∧
        (∀ a b, Function.Bijective (g a b)) ∧
        (∀ a b c : I,
          let abToQuotient : StackOver.Hom (a.common b q) (stackActionQuotient (Tgrp t) X A) :=
            CategoryStruct.comp (obj := Over (schemeStack S))
              (X := (a.common b q).toOver) (Y := (a.mixed q).toOver)
              (Z := (stackActionQuotient (Tgrp t) X A).toOver)
              (a.commonFst b q) (a.toQuotient q)
          let W := StackOver.twoFibreProduct abToQuotient (c.toQuotient q)
          let C := rationalChowGroup W.X
            (v + a.pair.dimension - t + b.pair.dimension + c.pair.dimension)
          ∃ (ab : B_fam a b →ₗ[ℚ] C) (ac : B_fam a c →ₗ[ℚ] C) (bc : B_fam b c →ₗ[ℚ] C),
            Function.Injective ac ∧
            (∀ x, ab (f a b x) = ac (f a c x)) ∧
            (∀ x, ab (g a b x) = bc (f b c x)) ∧
            (∀ x, ac (g a c x) = bc (g b c x))) := by
  let h := egMixedComparisonGeometry t X A hX v
  refine ⟨h, ?_⟩
  intro hx
  obtain ⟨hf, hg⟩ := egPairPullbacksBijective t X A hX v h hx
  exact ⟨hf, hg, egTripleChowPullbacks t X A hX v h hx⟩

end HodgeAtoms.Stack
