module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists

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

/-- A stable pair, an induced test at that pair, the quotient equivalence, and
the equivariance witness, in degree `j` for a stack `Y` with nonempty restricted group action.

The field `hdeg` records that the relative dimension `dim a - s + r` is nonnegative (which
holds for any tuple carried by an actual induced test, since its free open is nonempty). -/
structure HRTuple (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ)
    (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)) where
  a : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension
  w : EquivariantChowTest Y
  hW : Nonempty (GeometricPoint w.source.toStackOver.X)
  e : StackOver.Hom (Quot r w.source) (Mixed a (Y.restrictGroup ρ))
  he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence
  hind : IsEquivariantChowInducedTest ρ
    (EquivariantChowTest.mk (Y.restrictGroup ρ) (𝟙 (Y.restrictGroup ρ).action.action)) a w e
  hdeg : s ≤ a.pair.dimension + r

/-- The induced-test comparison at a tuple. -/
def HRTuple.F {ρ : Torus s ⟶ Torus r} {Y : AffineEquivariantDMStack k r} {j : ℤ}
    {hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)}
    (t : HRTuple ρ Y j hY) :
    EquivariantChowGroup (Y.restrictGroup ρ) j ≃ₗ[ℚ]
      EquivariantChowGroup t.w.source (j + (t.a.pair.dimension : ℤ) - s + r) :=
  equivariantChowInducedTestComparison (Y.restrictGroup ρ) t.w.source j t.a hY t.hW t.e t.he

/-- The relative dimension of a tuple as a natural number. -/
def HRTuple.dim {ρ : Torus s ⟶ Torus r} {Y : AffineEquivariantDMStack k r} {j : ℤ}
    {hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)}
    (t : HRTuple ρ Y j hY) : ℕ :=
  t.a.pair.dimension + r - s

theorem HRTuple.dim_cast {ρ : Torus s ⟶ Torus r} {Y : AffineEquivariantDMStack k r} {j : ℤ}
    {hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)}
    (t : HRTuple ρ Y j hY) : (t.dim : ℤ) = (t.a.pair.dimension : ℤ) - s + r := by
  unfold dim
  have := t.hdeg
  omega

/-- The degree-`j + t.dim` transport of the induced-test comparison at a tuple. -/
def HRTuple.F' {ρ : Torus s ⟶ Torus r} {Y : AffineEquivariantDMStack k r} {j : ℤ}
    {hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)}
    (t : HRTuple ρ Y j hY) :
    EquivariantChowGroup (Y.restrictGroup ρ) j ≃ₗ[ℚ]
      EquivariantChowGroup t.w.source (j + (t.dim : ℤ)) :=
  (HRTuple.F t).trans
    (LinearEquiv.cast (R := ℚ)
      (M := fun m : ℤ => ↥(EquivariantChowGroup t.w.source m))
      (show j + (t.a.pair.dimension : ℤ) - s + r = j + (t.dim : ℤ) by
        have := HRTuple.dim_cast t
        omega))

/-- The tuple-independence statement: any two tuples at degree `j` yield the same element of
the restricted equivariant Chow group when both are evaluated at the flat pullback of `x`
along the induced test, for every choice of relative-dimension witnesses. -/
def HRIndep (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ)
    (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X)) : Prop :=
  ∀ (t₁ t₂ : HRTuple ρ Y j hY) (x : EquivariantChowGroup Y j)
    (hf₁ : IsFlatMorphismDMStacks (Underlying r t₁.w.source Y t₁.w.hom))
    (hd₁ : IsPureRelativeDimensionDMStacks (Underlying r t₁.w.source Y t₁.w.hom) t₁.dim)
    (hf₂ : IsFlatMorphismDMStacks (Underlying r t₂.w.source Y t₂.w.hom))
    (hd₂ : IsPureRelativeDimensionDMStacks (Underlying r t₂.w.source Y t₂.w.hom) t₂.dim),
    (HRTuple.F' t₁).symm
        ((equivariantChowFlatPullback t₁.w.source Y t₁.w.hom hf₁ t₁.dim hd₁ j) x) =
      (HRTuple.F' t₂).symm
        ((equivariantChowFlatPullback t₂.w.source Y t₂.w.hom hf₂ t₂.dim hd₂ j) x)

/-- The flatness and pure relative dimension of the underlying morphism of an induced test. -/
def HRTupleFlat (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ)
    (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X))
    (t : HRTuple ρ Y j hY) : Prop :=
  IsFlatMorphismDMStacks (Underlying r t.w.source Y t.w.hom) ∧
    IsPureRelativeDimensionDMStacks (Underlying r t.w.source Y t.w.hom) t.dim

/-- **Reduction**: in the nonempty case, given tuple existence with flatness in every degree,
tuple independence, and the degree/flatness facts for arbitrary tuples, a
homological restriction with the stated characterization exists. -/
theorem hr_exists_of_indep (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r)
    (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X))
    (hne : ∀ j : ℤ, ∃ t : HRTuple ρ Y j hY, HRTupleFlat ρ Y j hY t)
    (hindep : ∀ j : ℤ, HRIndep ρ Y j hY)
    (hdeg_all : ∀ (j : ℤ)
      (hY : Nonempty (GeometricPoint (Y.restrictGroup ρ).toStackOver.X))
      (a : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension)
      (w : EquivariantChowTest Y) (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
      (e : StackOver.Hom (Quot r w.source) (Mixed a (Y.restrictGroup ρ)))
      (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence),
      IsEquivariantChowInducedTest ρ
        (EquivariantChowTest.mk (Y.restrictGroup ρ) (𝟙 (Y.restrictGroup ρ).action.action)) a w e →
      s ≤ a.pair.dimension + r)
    (hflat_all : ∀ (j : ℤ) (t : HRTuple ρ Y j hY), HRTupleFlat ρ Y j hY t) :
    ∃ R : ∀ j : ℤ, EquivariantChowGroup Y j →ₗ[ℚ] EquivariantChowGroup (Y.restrictGroup ρ) j,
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
  have hT : ∀ j : ℤ, HRTupleFlat ρ Y j hY (Classical.choose (hne j)) :=
    fun j => Classical.choose_spec (hne j)
  let T : ∀ j : ℤ, HRTuple ρ Y j hY := fun j => Classical.choose (hne j)
  let R : ∀ j : ℤ, EquivariantChowGroup Y j →ₗ[ℚ] EquivariantChowGroup (Y.restrictGroup ρ) j :=
    fun j => ((HRTuple.F' (T j)).symm : _ →ₗ[ℚ] _).comp
      (equivariantChowFlatPullback (T j).w.source Y (T j).w.hom
        (hT j).1 (T j).dim (hT j).2 j)
  refine ⟨R, ?_⟩
  intro j hY' a w hW e he hind F
  have hdeg : s ≤ a.pair.dimension + r := hdeg_all j hY' a w hW e he hind
  let t₂ : HRTuple ρ Y j hY' :=
    { a := a, w := w, hW := hW, e := e, he := he, hind := hind, hdeg := hdeg }
  have hF : F = HRTuple.F t₂ := rfl
  have hflat₂ : HRTupleFlat ρ Y j hY' t₂ := hflat_all j t₂
  refine ⟨t₂.dim, hflat₂.1, hflat₂.2, HRTuple.dim_cast t₂, fun x => ?_⟩
  -- tuple independence identifies R j x with the inverse at t₂
  have hind : (HRTuple.F' t₂).symm
      ((equivariantChowFlatPullback t₂.w.source Y t₂.w.hom hflat₂.1 t₂.dim hflat₂.2 j) x) =
      (HRTuple.F' (T j)).symm
        ((equivariantChowFlatPullback (T j).w.source Y (T j).w.hom (hT j).1 (T j).dim (hT j).2 j) x) :=
    hindep j t₂ (T j) x hflat₂.1 hflat₂.2 (hT j).1 (hT j).2
  have hRx : R j x = (HRTuple.F' t₂).symm
      ((equivariantChowFlatPullback t₂.w.source Y t₂.w.hom hflat₂.1 t₂.dim hflat₂.2 j) x) :=
    hind.symm
  have hval : (HRTuple.F' t₂) (R j x) =
      (equivariantChowFlatPullback t₂.w.source Y t₂.w.hom hflat₂.1 t₂.dim hflat₂.2 j) x := by
    rw [hRx, LinearEquiv.apply_symm_apply]
  -- F' = F followed by the degree-transport cast
  have hdeg_eq : j + (t₂.a.pair.dimension : ℤ) - s + r = j + (t₂.dim : ℤ) := by
    have := HRTuple.dim_cast t₂
    omega
  have hcast : cast (congrArg (fun m : ℤ => ↥(EquivariantChowGroup t₂.w.source m)) hdeg_eq)
      (F (R j x)) = (equivariantChowFlatPullback t₂.w.source Y t₂.w.hom hflat₂.1 t₂.dim hflat₂.2 j) x := by
    have := hval
    simpa [hF, HRTuple.F', LinearEquiv.trans_apply, LinearEquiv.cast_apply] using this
  exact cast_eq_iff_heq.mp hcast

end HodgeAtoms.Stack

