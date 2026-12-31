module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.Topology.KrullDimension
import TauCeti.RingTheory.MvPolynomial.Ideal
import StacksFrontier.RingTheory.Equidimensional.FlatLocal
import StacksFrontier.Topology.Dimension.UnionDimension
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The locus where `k` distinct coordinates of affine space all vanish has codimension at
least `k`. -/
theorem topologicalKrullDim_coordinate_vanishing_le {K n κ : Type u} [Field K] [Finite n]
    [Finite κ] (f : κ → n) (hf : Function.Injective f) :
    topologicalKrullDim (⋂ j, ((AffineSpace n (Spec (CommRingCat.of K))).basicOpen
        (AffineSpace.coord (Spec (CommRingCat.of K)) (f j)) : Set (AffineSpace n
          (Spec (CommRingCat.of K))))ᶜ : Set (AffineSpace n (Spec (CommRingCat.of K)))) ≤
      ((Nat.card n - Nat.card κ : ℕ) : WithBot ℕ∞) := by
  let e := AffineSpace.SpecIso n (CommRingCat.of K)
  let I : Ideal (MvPolynomial n K) := Ideal.span (MvPolynomial.X '' Set.range f)
  have hcoord : ∀ i : n, (AffineSpace n (Spec (CommRingCat.of K))).basicOpen
      (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
        e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen (MvPolynomial.X i) := by
    intro i
    have h1 : e.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n K))).inv
        (MvPolynomial.X i)) = AffineSpace.coord (Spec (CommRingCat.of K)) i := by
      have h0 := AffineSpace.SpecIso_inv_appTop_coord (n := n) (CommRingCat.of K) i
      refine (congrArg e.hom.appTop h0).symm.trans ?_
      change (e.inv.appTop ≫ e.hom.appTop) (AffineSpace.coord (Spec (CommRingCat.of K)) i) = _
      rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]
      rfl
    rw [← h1]
    exact (Scheme.preimage_basicOpen_top e.hom _).symm.trans
      (congrArg (e.hom ⁻¹ᵁ ·) (basicOpen_eq_of_affine _))
  have himage : e.hom.homeomorph '' (⋂ j, ((AffineSpace n (Spec (CommRingCat.of K))).basicOpen
      (AffineSpace.coord (Spec (CommRingCat.of K)) (f j)) : Set (AffineSpace n
        (Spec (CommRingCat.of K))))ᶜ) =
      PrimeSpectrum.zeroLocus (I : Set (MvPolynomial n K)) := by
    ext p
    obtain ⟨q, rfl⟩ := e.hom.homeomorph.surjective p
    rw [e.hom.homeomorph.injective.mem_set_image]
    change _ ↔ (I : Set (MvPolynomial n K)) ⊆
      ((show PrimeSpectrum (MvPolynomial n K) from e.hom q).asIdeal : Set (MvPolynomial n K))
    rw [SetLike.coe_subset_coe]
    simp only [I, Ideal.span_le, Set.mem_iInter, Set.mem_compl_iff,
      Set.image_subset_iff, Set.range_subset_iff, Set.mem_preimage]
    refine forall_congr' fun j => ?_
    rw [hcoord]
    exact not_not
  have hdim : ringKrullDim (MvPolynomial n K ⧸ I) =
      ((Nat.card n - Nat.card κ : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.quotientSpanXImageEquiv K (Set.range f)).toRingEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add]
    congr 2
    change (Nat.card ((Set.range f)ᶜ : Set n)) = _
    rw [Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_range_of_injective hf]
  rw [← hdim, ← Stacks.topologicalKrullDim_zeroLocus I, ← himage]
  exact (IsHomeomorph.topologicalKrullDim_eq _ (e.hom.homeomorph.image _).isHomeomorph).le

end HodgeAtoms.Stack
