module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction_reduction
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.uniqueness.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Quot" n:max Z:max => stackActionQuotient (Torus n) (Z).stack (Z).action
set_option quotPrecheck false in
local notation "Mixed" a:max Z:max =>
  (a).mixed (stackActionQuotientForget (Torus s) (Z).stack (Z).action)
set_option quotPrecheck false in
local notation "Underlying" n:max A:max B:max f:max =>
  (coherentActionUnderlyingMap (Torus n) (A).stack (A).action (B).stack (B).action f).left

/-- Induced tests at positive codimension supply witnesses in every degree
and detect equality of restriction maps. -/
theorem hr_existsUnique_of_indep (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r)
    (hindep : ∀ (j : ℤ) (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)),
      HRIndep ρ Y j hY)
    (hdeg_all : ∀ (j : ℤ)
      (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X))
      (a : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension)
      (w : EquivariantChowTest Y) (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
      (e : StackOver.Hom (Quot r w.source) (Mixed a (Y.restrictGroup ρ)))
      (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence),
      IsEquivariantChowInducedTest ρ
        (EquivariantChowTest.mk (Y.restrictGroup ρ) (𝟙 (Y.restrictGroup ρ).action.action)) a w e →
      s ≤ a.pair.dimension + r)
    (hflat_all : ∀ (j : ℤ)
      (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X))
      (t : HRTuple ρ Y j hY), HRTupleFlat ρ Y j hY t) :
    ∃! R : ∀ j : ℤ, EquivariantChowGroup Y j →ₗ[ℚ] EquivariantChowGroup (Y.restrictGroup ρ) j,
      ∀ (j : ℤ) (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X))
        (a : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension)
        (w : EquivariantChowTest Y) (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
        (e : StackOver.Hom (Quot r w.source) (Mixed a (Y.restrictGroup ρ)))
        (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence),
        IsEquivariantChowInducedTest ρ
          (EquivariantChowTest.mk (Y.restrictGroup ρ) (𝟙 (Y.restrictGroup ρ).action.action)) a w e →
        let F := equivariantChowInducedTestComparison (Y.restrictGroup ρ) w.source j a hY hW e he
        ∃ (d : ℕ) (hf : IsFlatMorphismDMStacks (Underlying r w.source Y w.hom))
          (hd : IsPureRelativeDimensionDMStacks (Underlying r w.source Y w.hom) d),
          (d : ℤ) = (a.pair.dimension : ℤ) - s + r ∧
          ∀ x : EquivariantChowGroup Y j,
            HEq (F.toFun ((R j).toFun x))
              ((equivariantChowFlatPullback w.source Y w.hom hf d hd j).toFun x) := by
  classical
  let Z := Y.restrictGroup ρ
  by_cases hY : Nonempty (GeometricPoint Z.toStackOver.X)
  · have hne (j : ℤ) : ∃ t : HRTuple ρ Y j hY, HRTupleFlat ρ Y j hY t := by
      let n := (Z.toStackOver.chowDimension - j).toNat + 1
      have hn : Z.toStackOver.chowDimension - j < (n : ℤ) := by unfold n; omega
      let a : EdidinGrahamStablePair (K := k) s j Z.toStackOver.chowDimension :=
        mkStandardStablePair j _ n hn
      obtain ⟨w, hW, e, he, hi⟩ := exists_inducedTest_of_pos_codim ρ Y
        (EquivariantChowTest.mk Z (𝟙 Z.action.action)) j a hY (Nat.succ_pos _)
      let t : HRTuple ρ Y j hY :=
        ⟨a, w, hW, e, he, hi, hdeg_all j hY a w hW e he hi⟩
      exact ⟨t, hflat_all j hY t⟩
    obtain ⟨R, hR⟩ := hr_exists_of_indep ρ Y hY hne (fun j => hindep j hY)
      hdeg_all (fun j => hflat_all j hY)
    refine ⟨R, hR, ?_⟩
    intro R' hR'
    funext j
    obtain ⟨t, _⟩ := hne j
    obtain ⟨d, hf, hd, heq, h⟩ := hR j hY t.a t.w t.hW t.e t.he t.hind
    obtain ⟨d', hf', hd', heq', h'⟩ := hR' j hY t.a t.w t.hW t.e t.he t.hind
    have hdd : d' = d := Nat.cast_injective (heq'.trans heq.symm)
    subst d'
    apply LinearMap.ext
    intro x
    apply (equivariantChowInducedTestComparison Z t.w.source j t.a hY t.hW t.e t.he).injective
    exact eq_of_heq ((h' x).trans (h x).symm)
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro j hYj
      exact (hY hYj).elim
    · intro R _
      funext j
      apply LinearMap.ext
      intro x
      exact (equivariantChowGroup_subsingleton Z j hY).elim _ _

end HodgeAtoms.Stack
