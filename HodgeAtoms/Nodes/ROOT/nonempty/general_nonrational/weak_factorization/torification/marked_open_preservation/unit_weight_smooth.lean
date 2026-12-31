module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import TauCeti.Algebra.Polynomial.Laurent.Smooth
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# A good quotient of an affine scheme with an invertible function of weight one is smooth
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

/-- A graded ring with a unit of degree one is a Laurent polynomial ring over its degree-zero part,
hence smooth over it. -/
private theorem smooth_of_graded_unit {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedRing 𝒜] (hinj : Function.Injective (algebraMap R A))
    (h0 : ∀ a, a ∈ 𝒜 0 ↔ ∃ r, algebraMap R A r = a)
    (u : Aˣ) (hu : ∀ n : ℤ, ((u ^ n : Aˣ) : A) ∈ 𝒜 n) : Algebra.Smooth R A := by
  classical
  let φ : AddMonoidAlgebra R ℤ →ₐ[R] A :=
    AddMonoidAlgebra.lift R A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u))
  have hsingle : ∀ (n : ℤ) (r : R),
      φ (AddMonoidAlgebra.single n r) = r • ((u ^ n : Aˣ) : A) := by
    intro n r
    exact AddMonoidAlgebra.lift_single _ _ _
  have hsur : Function.Surjective φ := by
    intro a
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => exact ⟨0, map_zero φ⟩
    | @homogeneous n a =>
      have h1 : (a : A) * ((u ^ (-n) : Aˣ) : A) ∈ 𝒜 0 := by
        have := SetLike.mul_mem_graded a.2 (hu (-n))
        rwa [add_neg_cancel] at this
      obtain ⟨r, hr⟩ := (h0 _).1 h1
      refine ⟨AddMonoidAlgebra.single n r, ?_⟩
      rw [hsingle, Algebra.smul_def, hr, mul_assoc, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, mul_one]
    | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p + q, by rw [map_add, hp, hq]⟩
  have hinjφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hterm : ∀ n : ℤ, p.coeff n • ((u ^ n : Aˣ) : A) ∈ 𝒜 n := fun n =>
      (𝒜 n).smul_mem _ (hu n)
    have hsum : φ p = ∑ n ∈ p.coeff.support, p.coeff n • ((u ^ n : Aˣ) : A) := by
      exact AddMonoidAlgebra.lift_apply _ _
    ext n
    by_cases hn : n ∈ p.coeff.support
    · have h2 : (DirectSum.decompose 𝒜 (φ p) n : A) = p.coeff n • ((u ^ n : Aˣ) : A) := by
        rw [hsum, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
        rw [Finset.sum_eq_single_of_mem n hn]
        · exact DirectSum.decompose_of_mem_same 𝒜 (hterm n)
        · intro m _ hm
          exact DirectSum.decompose_of_mem_ne 𝒜 (hterm m) hm
      rw [hp, DirectSum.decompose_zero] at h2
      have h3 : algebraMap R A (p.coeff n) * ((u ^ n : Aˣ) : A) = 0 := by
        rw [← Algebra.smul_def, ← h2]
        rfl
      rw [Units.mul_left_eq_zero] at h3
      exact (hinj (h3.trans (map_zero _).symm)).trans rfl
    · exact Finsupp.notMem_support_iff.1 hn
  have : Algebra.Smooth R (AddMonoidAlgebra R ℤ) :=
    inferInstanceAs (Algebra.Smooth R (LaurentPolynomial R))
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofBijective φ ⟨hinjφ, hsur⟩)

/-- Let an affine scheme over a field have an action of the multiplicative group and an affine good
quotient with affine target. If it carries an invertible function of weight one, then the quotient
morphism is smooth. -/
theorem smooth_of_isUnit_weight_one (K : Type) [Field K]
    (D R : Over (Spec (CommRingCat.of K))) [IsAffine D.left] [IsAffine R.left]
    [ModObj (multiplicativeGroupScheme K).X D] (q : D ⟶ R)
    (hinv : (γ[(multiplicativeGroupScheme K).X, D]).left ≫ q.left =
      (snd (multiplicativeGroupScheme K).X D).left ≫ q.left)
    (hgood : affineGoodQuotient (multiplicativeGroupScheme K).X D R inferInstance q
      (by ext; exact hinv))
    (h : Γ(D.left, ⊤)) (hu : IsUnit h) (hw : IsWeightFunction K D 1 h) : Smooth q.left := by
  rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
  let : Algebra Γ(R.left, ⊤) Γ(D.left, ⊤) := q.left.appTop.hom.toAlgebra
  change (algebraMap Γ(R.left, ⊤) Γ(D.left, ⊤)).Smooth
  rw [RingHom.smooth_algebraMap]
  obtain ⟨𝒜, h𝒜, h0, hwt⟩ := exists_weight_grading K D R q hinv hgood fun _ => rfl
  have : GradedRing 𝒜 := h𝒜
  have hinj : Function.Injective (algebraMap Γ(R.left, ⊤) Γ(D.left, ⊤)) :=
    (affineGoodQuotient_sectionwise (multiplicativeGroupScheme K).X D R q hinv hgood ⊤).1
  obtain ⟨u, rfl⟩ := hu
  refine smooth_of_graded_unit 𝒜 hinj h0 u fun n => (hwt _ _).2 ?_
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    simpa using hw.pow k
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    simpa using hw.units_inv.pow k

end HodgeAtoms
