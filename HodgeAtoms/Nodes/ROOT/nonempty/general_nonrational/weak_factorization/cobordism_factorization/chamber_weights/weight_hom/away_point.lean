module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Away
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom

public section

open AlgebraicGeometry CategoryTheory Polynomial HomogeneousLocalization

namespace HodgeAtoms

universe u

/-- On the chart `D₊(f)` with `f` of degree one, a homogeneous element `a` of degree `n`
lies in the prime of the image of `y` exactly when `a / f ^ n` lies in the prime `y`. -/
private theorem mem_awayι_iff {S σ : Type u} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : S} (hf : f ∈ 𝒜 1)
    (y : Spec (CommRingCat.of (Away 𝒜 f))) (n : ℕ) (a : S) (ha : a ∈ 𝒜 (n • 1)) :
    a ∈ (Proj.awayι 𝒜 f hf Nat.one_pos y).asHomogeneousIdeal.toIdeal ↔
      Away.mk 𝒜 hf n a ha ∈ y.asIdeal := by
  set q := Proj.awayι 𝒜 f hf Nat.one_pos y with hq
  have hfq : f ∉ q.asHomogeneousIdeal.toIdeal := by
    have h : q ∈ (Proj.awayι 𝒜 f hf Nat.one_pos).opensRange := ⟨y, rfl⟩
    rw [Proj.opensRange_awayι] at h
    exact h
  have haf : a * f ∈ 𝒜 (n • 1 + 1) := SetLike.mul_mem_graded ha hf
  have h1 : a ∈ q.asHomogeneousIdeal.toIdeal ↔ a * f ∈ q.asHomogeneousIdeal.toIdeal :=
    ⟨fun h => Ideal.mul_mem_right _ _ h, fun h => (q.isPrime.mem_or_mem h).resolve_right hfq⟩
  have h2 := congrArg (fun U => y ∈ U)
    (Proj.awayι_preimage_basicOpen 𝒜 hf Nat.one_pos haf (Nat.succ_pos (n • 1)))
  have h3 : Away.isLocalizationElem hf haf = Away.mk 𝒜 hf n a ha := by
    apply val_injective
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [smul_eq_mul, mul_one, pow_one, pow_succ, OneMemClass.coe_one, one_mul]
    ring
  rw [h3] at h2
  have h4 : (a * f ∉ q.asHomogeneousIdeal.toIdeal) = (Away.mk 𝒜 hf n a ha ∉ y.asIdeal) := h2
  rw [h1]
  exact not_iff_not.mp (Iff.of_eq h4)

/-- A ring map `ψ` out of the chart `D₊(ι v)` which is `ev` on scalars and `ℓ` on the
fractions `ι w / ι v` evaluates a homogeneous `a / (ι v) ^ n` as the coefficient of `Φ a`. -/
private theorem weight_hom_eq_C_away {A M k : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] [CommRing k] (ev : A →+* k) (ℓ : M → k) (v : M)
    (ht : SymmetricAlgebra.ι A M v ∈ _root_.SymmetricAlgebra.grading A M 1)
    (ψ : Away (_root_.SymmetricAlgebra.grading A M) (SymmetricAlgebra.ι A M v) →+* k)
    (hψa : ∀ (a : A) (h : algebraMap A (SymmetricAlgebra A M) a ∈
        _root_.SymmetricAlgebra.grading A M (0 • 1)),
      ψ (Away.mk (_root_.SymmetricAlgebra.grading A M) ht 0 _ h) = ev a)
    (hψι : ∀ (w : M) (h : SymmetricAlgebra.ι A M w ∈
        _root_.SymmetricAlgebra.grading A M (1 • 1)),
      ψ (Away.mk (_root_.SymmetricAlgebra.grading A M) ht 1 _ h) = ℓ w)
    (Φ : SymmetricAlgebra A M →+* k[X])
    (hΦa : ∀ a, Φ (algebraMap A (SymmetricAlgebra A M) a) = C (ev a))
    (hΦι : ∀ w, Φ (SymmetricAlgebra.ι A M w) = C (ℓ w) * X)
    (n : ℕ) (a : SymmetricAlgebra A M)
    (ha : a ∈ _root_.SymmetricAlgebra.grading A M (n • 1)) :
    Φ a = C (ψ (Away.mk (_root_.SymmetricAlgebra.grading A M) ht n a ha)) * X ^ n := by
  have hmem : ∀ (m : ℕ) (b : SymmetricAlgebra A M),
      b ∈ LinearMap.range (SymmetricAlgebra.ι A M) ^ m →
        b ∈ _root_.SymmetricAlgebra.grading A M (m • 1) := fun m b hb => by
    rw [smul_eq_mul, mul_one]
    exact hb
  have key : ∀ (m : ℕ) (b : SymmetricAlgebra A M)
      (hb : b ∈ LinearMap.range (SymmetricAlgebra.ι A M) ^ m),
      Φ b = C (ψ (Away.mk (_root_.SymmetricAlgebra.grading A M) ht m b (hmem m b hb))) *
        X ^ m := by
    intro m b hb
    induction hb using Submodule.pow_induction_on_left' with
    | algebraMap r => rw [hΦa, pow_zero, mul_one, hψa r]
    | add x y i hx hy ihx ihy =>
      have hadd : Away.mk (_root_.SymmetricAlgebra.grading A M) ht i (x + y)
            (hmem i _ (add_mem hx hy)) =
          Away.mk (_root_.SymmetricAlgebra.grading A M) ht i x (hmem i x hx) +
            Away.mk (_root_.SymmetricAlgebra.grading A M) ht i y (hmem i y hy) := by
        apply val_injective
        rw [val_add, Away.val_mk, Away.val_mk, Away.val_mk, Localization.add_mk_self]
      rw [map_add, ihx, ihy, hadd, map_add, map_add, add_mul]
    | mem_mul m hm i x hx ih =>
      obtain ⟨w, rfl⟩ := hm
      have hw : SymmetricAlgebra.ι A M w ∈ _root_.SymmetricAlgebra.grading A M (1 • 1) :=
        SymmetricAlgebra.ι_mem_grading_one w
      have hmul : ∀ h, Away.mk (_root_.SymmetricAlgebra.grading A M) ht (i + 1)
            (SymmetricAlgebra.ι A M w * x) h =
          Away.mk (_root_.SymmetricAlgebra.grading A M) ht 1 (SymmetricAlgebra.ι A M w) hw *
            Away.mk (_root_.SymmetricAlgebra.grading A M) ht i x (hmem i x hx) := by
        intro h
        apply val_injective
        rw [val_mul, Away.val_mk, Away.val_mk, Away.val_mk, Localization.mk_mul]
        congr 1
        exact Subtype.ext (show SymmetricAlgebra.ι A M v ^ (i + 1) =
          SymmetricAlgebra.ι A M v ^ 1 * SymmetricAlgebra.ι A M v ^ i by
            rw [pow_one, pow_succ'])
      change _ = C (ψ (Away.mk (_root_.SymmetricAlgebra.grading A M) ht (i + 1)
        (SymmetricAlgebra.ι A M w * x) _)) * X ^ (i + 1)
      rw [map_mul, hΦι, ih, hmul, map_mul, hψι w hw, map_mul, pow_succ']
      ring
  have ha' : a ∈ LinearMap.range (SymmetricAlgebra.ι A M) ^ n := by
    rw [smul_eq_mul, mul_one] at ha
    exact ha
  exact key n a ha'

/-- The prime of a point of the chart `D₊(ι v)` with residue map `ψ` is the kernel of the
ring map to the polynomial ring determined by the values of `ψ` on `ι w / ι v`. -/
theorem asHomogeneousIdeal_awayι_eq_ker {A M k : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] [CommRing k] (ev : A →+* k) (ℓ : M → k) (v : M)
    (ht : SymmetricAlgebra.ι A M v ∈ _root_.SymmetricAlgebra.grading A M 1)
    (y : Spec (CommRingCat.of
      (Away (_root_.SymmetricAlgebra.grading A M) (SymmetricAlgebra.ι A M v))))
    (ψ : Away (_root_.SymmetricAlgebra.grading A M) (SymmetricAlgebra.ι A M v) →+* k)
    (hy : y.asIdeal = RingHom.ker ψ)
    (hψa : ∀ (a : A) (h : algebraMap A (SymmetricAlgebra A M) a ∈
        _root_.SymmetricAlgebra.grading A M (0 • 1)),
      ψ (Away.mk (_root_.SymmetricAlgebra.grading A M) ht 0 _ h) = ev a)
    (hψι : ∀ (w : M) (h : SymmetricAlgebra.ι A M w ∈
        _root_.SymmetricAlgebra.grading A M (1 • 1)),
      ψ (Away.mk (_root_.SymmetricAlgebra.grading A M) ht 1 _ h) = ℓ w)
    (Φ : SymmetricAlgebra A M →+* k[X])
    (hΦa : ∀ a, Φ (algebraMap A (SymmetricAlgebra A M) a) = C (ev a))
    (hΦι : ∀ w, Φ (SymmetricAlgebra.ι A M w) = C (ℓ w) * X) :
    (Proj.awayι (_root_.SymmetricAlgebra.grading A M) (SymmetricAlgebra.ι A M v) ht
      Nat.one_pos y).asHomogeneousIdeal.toIdeal = RingHom.ker Φ := by
  set 𝒜 := _root_.SymmetricAlgebra.grading A M with h𝒜
  set q := Proj.awayι 𝒜 (SymmetricAlgebra.ι A M v) ht Nat.one_pos y with hq
  have hdeg : ∀ (x : SymmetricAlgebra A M) (n : ℕ),
      (DirectSum.decompose 𝒜 x n : SymmetricAlgebra A M) ∈ 𝒜 (n • 1) := fun x n => by
    rw [smul_eq_mul, mul_one]
    exact (DirectSum.decompose 𝒜 x n).2
  have hΦ := weight_hom_eq_C_away ev ℓ v ht ψ hψa hψι Φ hΦa hΦι
  have hcoeff : ∀ (x : SymmetricAlgebra A M) (n : ℕ),
      (Φ x).coeff n = (Φ (DirectSum.decompose 𝒜 x n : SymmetricAlgebra A M)).coeff n := by
    intro x n
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | @homogeneous i m =>
      by_cases h : i = n
      · subst h
        rw [DirectSum.decompose_of_mem_same 𝒜 m.2]
      · have hm : (m : SymmetricAlgebra A M) ∈ 𝒜 (i • 1) := by
          rw [smul_eq_mul, mul_one]
          exact m.2
        rw [DirectSum.decompose_of_mem_ne 𝒜 m.2 h, map_zero, coeff_zero, hΦ i _ hm,
          coeff_C_mul_X_pow, if_neg (Ne.symm h)]
    | add a b ha hb =>
      rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, map_add, map_add,
        coeff_add, coeff_add, ha, hb]
  have hmem : ∀ (x : SymmetricAlgebra A M) (n : ℕ),
      (DirectSum.decompose 𝒜 x n : SymmetricAlgebra A M) ∈ q.asHomogeneousIdeal.toIdeal ↔
        (Φ x).coeff n = 0 := by
    intro x n
    rw [hq, mem_awayι_iff 𝒜 ht y n _ (hdeg x n), hy, RingHom.mem_ker, hcoeff x n,
      hΦ n _ (hdeg x n), coeff_C_mul_X_pow, if_pos rfl]
  ext x
  rw [q.asHomogeneousIdeal.isHomogeneous.mem_iff, RingHom.mem_ker, Polynomial.ext_iff]
  exact forall_congr' fun n => by rw [coeff_zero]; exact hmem x n

/-- The prime of the point of `Proj (Sym M)` given by a ring map `f : Sym M → k` to a field
with `f (ι v) = 1` is the kernel of the homogeneous version of `f` with values in `k[X]`. -/
theorem asHomogeneousIdeal_point_eq_ker {A M k : Type u} [CommRing A] [AddCommGroup M]
    [Module A M] [Field k] (f : SymmetricAlgebra A M →+* k) (v : M)
    (ht : SymmetricAlgebra.ι A M v ∈ _root_.SymmetricAlgebra.grading A M 1)
    (hu : IsUnit (f (SymmetricAlgebra.ι A M v))) (hv : f (SymmetricAlgebra.ι A M v) = 1)
    (Φ : SymmetricAlgebra A M →+* k[X])
    (hΦa : ∀ a, Φ (algebraMap A (SymmetricAlgebra A M) a) =
      C (f (algebraMap A (SymmetricAlgebra A M) a)))
    (hΦι : ∀ w, Φ (SymmetricAlgebra.ι A M w) = C (f (SymmetricAlgebra.ι A M w)) * X) :
    (Stacks.ProjPoint.point (_root_.SymmetricAlgebra.grading A M) f (SymmetricAlgebra.ι A M v)
      ht Nat.one_pos hu (⊥ : PrimeSpectrum k)).asHomogeneousIdeal.toIdeal = RingHom.ker Φ := by
  have hunit : hu.unit = 1 := Units.ext (by rw [IsUnit.unit_spec, hv, Units.val_one])
  have heval : ∀ (n : ℕ) (a : SymmetricAlgebra A M)
      (ha : a ∈ _root_.SymmetricAlgebra.grading A M (n • 1)),
      Stacks.ProjPoint.awayEval (_root_.SymmetricAlgebra.grading A M) f
        (SymmetricAlgebra.ι A M v) hu (Away.mk _ ht n a ha) = f a := fun n a ha => by
    rw [Stacks.ProjPoint.awayEval_mk, hunit, inv_one, one_pow, Units.val_one, mul_one]
  exact asHomogeneousIdeal_awayι_eq_ker (f.comp (algebraMap A (SymmetricAlgebra A M)))
    (fun w => f (SymmetricAlgebra.ι A M w)) v ht
    (Spec.map (CommRingCat.ofHom (Stacks.ProjPoint.awayEval (_root_.SymmetricAlgebra.grading A M)
      f (SymmetricAlgebra.ι A M v) hu)) (⊥ : PrimeSpectrum k))
    (Stacks.ProjPoint.awayEval (_root_.SymmetricAlgebra.grading A M) f
      (SymmetricAlgebra.ι A M v) hu)
    rfl (fun a h => heval 0 _ h) (fun w h => heval 1 _ h) Φ hΦa hΦι

end HodgeAtoms
