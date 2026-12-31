module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import StacksFrontier.RingTheory.GradedAlgebra.WeightedHomogeneousPresentation
public import StacksFrontier.RingTheory.MvPolynomial.HomogeneousBasis
public import TauCeti.RingTheory.GradedAlgebra.Basic
public import TauCeti.LinearAlgebra.Projection.LeftInverse
public import TauCeti.Algebra.Module.Projective.Complement
public import TauCeti.RingTheory.GradedAlgebra.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.LinearAlgebra.Basis.SumExtend
public import TauCeti.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.LocalProperties.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.fibre_criterion_algebra

public section

universe u

namespace HodgeAtoms.Stack
open scoped TensorProduct

theorem quadric_generation_of_pencil {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] (e : ℕ) (he : 1 ≤ e)
    (hdim : ∀ m, Module.finrank K (G m) = m * e + 1)
    (s0 s1 : A) (h0 : s0 ∈ G 1) (h1 : s1 ∈ G 1)
    (hreg : ∀ m, ∀ c ∈ G m, s0 * c = 0 → s1 * c = 0 → c = 0)
    (hsyz : ∀ m, ∀ a ∈ G (m + 1), ∀ b ∈ G (m + 1), s0 * a + s1 * b = 0 →
      ∃ c ∈ G m, a = s1 * c ∧ b = -(s0 * c))
    {r : ℕ} (x : Fin r → A) (hx : ∀ i, x i ∈ G 1) (hli : LinearIndependent K x)
    (hspan : Submodule.span K (Set.range x) = G 1) :
    Function.Surjective (MvPolynomial.aeval (R := K) x) ∧
    RingHom.ker (MvPolynomial.aeval (R := K) x) =
      Ideal.span {q | q ∈ MvPolynomial.homogeneousSubmodule (Fin r) K 2 ∧
        MvPolynomial.aeval x q = 0} := by
  classical
  let φ : MvPolynomial (Fin r) K →ₐ[K] A := MvPolynomial.aeval (R := K) x
  let 𝒜 : ℕ → Submodule K (MvPolynomial (Fin r) K) :=
    fun m => MvPolynomial.homogeneousSubmodule (Fin r) K m
  haveI h𝒜grad : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  haveI hfinG : ∀ m, Module.Finite K (G m) := fun m =>
    Module.finite_of_finrank_eq_succ (n := m * e) (by simpa using hdim m)
  have hφ_hom : ∀ {m : ℕ} {q : MvPolynomial (Fin r) K},
      q ∈ 𝒜 m → φ q ∈ G m := by
    intro m q hq
    have hq' : q.IsWeightedHomogeneous (1 : Fin r → ℕ) m := by
      simpa [MvPolynomial.IsHomogeneous, 𝒜] using hq
    exact Stacks.MvPolynomial.aeval_mem_of_isWeightedHomogeneous G x (1 : Fin r → ℕ)
      (by simpa using hx) hq'
  -- G 0 is the image of the scalars.
  have hG0_top : Submodule.map (Algebra.linearMap K A) (⊤ : Submodule K K) = G 0 := by
    haveI : Nontrivial (G 0) := Module.nontrivial_of_finrank_eq_succ (n := 0) (by simpa using hdim 0)
    haveI : Nontrivial A := ⟨by
      obtain ⟨x0, x1, hx01⟩ := exists_pair_ne (G 0)
      exact ⟨(x0 : A), (x1 : A), fun h => hx01 (Subtype.ext h)⟩⟩
    have halg_inj : Function.Injective (algebraMap K A) := by
      intro a b hab
      have hzero : a - b = 0 := by
        by_contra hne
        have hsub : algebraMap K A (a - b) = 0 := by rw [map_sub, hab, sub_self]
        have h1 : (1 : A) = 0 := by
          calc (1 : A) = algebraMap K A (a - b) * algebraMap K A (a - b)⁻¹ := by
                rw [← map_mul, mul_inv_cancel₀ hne, map_one]
            _ = 0 := by rw [hsub, zero_mul]
        exact zero_ne_one h1.symm
      exact sub_eq_zero.mp hzero
    have hle : Submodule.map (Algebra.linearMap K A) (⊤ : Submodule K K) ≤ G 0 := by
      rw [Submodule.map_le_iff_le_comap]
      intro c _
      exact SetLike.algebraMap_mem_graded G c
    have hfr_map : Module.finrank K
        (Submodule.map (Algebra.linearMap K A) (⊤ : Submodule K K)) = 1 := by
      rw [← LinearMap.range_eq_map]
      simpa using LinearMap.finrank_range_of_inj (f := Algebra.linearMap K A) halg_inj
    have hfr_eq : Module.finrank K
        (Submodule.map (Algebra.linearMap K A) (⊤ : Submodule K K)) =
        Module.finrank K (G 0) := by
      rw [hfr_map, hdim 0]
      simp
    exact Submodule.eq_of_le_of_finrank_eq hle hfr_eq
  -- s0 and s1 are linearly independent.
  have hnot_scalar0 : ∀ l : K, s1 ≠ l • s0 := by
    intro l hrel
    have hG1_le : G 1 ≤ Submodule.span K ({s0} : Set A) := by
      intro y hy
      have ha : l • y ∈ G 1 := (G 1).smul_mem l hy
      have hb : -y ∈ G 1 := (G 1).neg_mem hy
      have hrelA : s1 = algebraMap K A l * s0 := by rw [hrel, Algebra.smul_def]
      have hzero : s0 * (l • y) + s1 * (-y) = 0 := by
        rw [Algebra.smul_def l y, hrelA]
        ring
      obtain ⟨c, hc, _, hcneg⟩ := hsyz 0 (l • y) ha (-y) hb hzero
      have hy_eq : y = s0 * c := by
        have h := neg_injective hcneg
        simpa using h
      have hc_range : (c : A) ∈
          Submodule.map (Algebra.linearMap K A) (⊤ : Submodule K K) := by
        rw [hG0_top]
        exact hc
      obtain ⟨r, -, hcr⟩ := Submodule.mem_map.mp hc_range
      change algebraMap K A r = (c : A) at hcr
      refine (Submodule.mem_span_singleton).mpr ⟨r, ?_⟩
      rw [hy_eq, Algebra.smul_def, hcr]
      ring
    have hfr_mono : Module.finrank K (G 1) ≤
        Module.finrank K (Submodule.span K ({s0} : Set A)) :=
      Submodule.finrank_mono hG1_le
    have hfr_span : Module.finrank K (Submodule.span K ({s0} : Set A)) ≤ 1 := by
      have h := finrank_span_le_card (R := K) ({s0} : Set A)
      simpa using h
    have hdim1 : Module.finrank K (G 1) = 1 * e + 1 := hdim 1
    omega
  have hnot_scalar1 : ∀ l : K, s0 ≠ l • s1 := by
    intro l hrel
    have hG1_le : G 1 ≤ Submodule.span K ({s1} : Set A) := by
      intro y hy
      have ha : -y ∈ G 1 := (G 1).neg_mem hy
      have hb : l • y ∈ G 1 := (G 1).smul_mem l hy
      have hrelA : s0 = algebraMap K A l * s1 := by rw [hrel, Algebra.smul_def]
      have hzero : s0 * (-y) + s1 * (l • y) = 0 := by
        rw [Algebra.smul_def l y, hrelA]
        ring
      obtain ⟨c, hc, hcy, _⟩ := hsyz 0 (-y) ha (l • y) hb hzero
      have hy_eq : y = s1 * (-c) := by
        have h : -y = s1 * c := hcy
        have := congrArg Neg.neg h
        simpa [neg_mul] using this
      have hc_range : (c : A) ∈
          Submodule.map (Algebra.linearMap K A) (⊤ : Submodule K K) := by
        rw [hG0_top]
        exact hc
      obtain ⟨r, -, hcr⟩ := Submodule.mem_map.mp hc_range
      change algebraMap K A r = (c : A) at hcr
      refine (Submodule.mem_span_singleton).mpr ⟨-r, ?_⟩
      rw [hy_eq, ← hcr, Algebra.smul_def, map_neg]
      ring
    have hfr_mono : Module.finrank K (G 1) ≤
        Module.finrank K (Submodule.span K ({s1} : Set A)) :=
      Submodule.finrank_mono hG1_le
    have hfr_span : Module.finrank K (Submodule.span K ({s1} : Set A)) ≤ 1 := by
      have h := finrank_span_le_card (R := K) ({s1} : Set A)
      simpa using h
    have hdim1 : Module.finrank K (G 1) = 1 * e + 1 := hdim 1
    omega
  have hs_indep_A : LinearIndependent K ![s0, s1] := by
    rw [LinearIndependent.pair_iff]
    intro c0 c1 hsum
    have hc1 : c1 = 0 := by
      by_contra hne
      have h1 : c1 • s1 = -(c0 • s0) := by
        have h := congrArg (fun z => z - c0 • s0) hsum
        simpa using h
      have h2 : s1 = -((c1⁻¹ * c0) • s0) := by
        have h3 := congrArg (fun z => c1⁻¹ • z) h1
        simp only [smul_smul, smul_neg] at h3
        rw [inv_mul_cancel₀ hne, one_smul] at h3
        simpa [smul_smul] using h3
      have hrel : s1 = (-(c1⁻¹ * c0)) • s0 := by
        rw [h2, neg_smul]
      exact hnot_scalar0 _ hrel
    subst c1
    have hsum0 : c0 • s0 = 0 := by simpa using hsum
    have hc0 : c0 = 0 := by
      by_contra hne
      have hs0 : s0 = 0 := by
        have h := congrArg (fun z => c0⁻¹ • z) hsum0
        simpa [smul_smul, inv_mul_cancel₀ hne] using h
      exact hnot_scalar1 0 (by simpa using hs0)
    exact ⟨hc0, rfl⟩
  have hs_indep_G : LinearIndependent K ![ (⟨s0, h0⟩ : G 1), (⟨s1, h1⟩ : G 1)] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have hA : a • s0 + b • s1 = 0 := by
      have := congrArg (fun z : G 1 => (z : A)) h
      simpa using this
    exact (LinearIndependent.pair_iff.mp hs_indep_A) a b hA
  -- degreewise surjectivity of the evaluation map
  have honto0 : ∀ y ∈ G 0, ∃ p ∈ 𝒜 0, φ p = y := by
    intro y hy
    have hy' : y ∈ Submodule.map (Algebra.linearMap K A) (⊤ : Submodule K K) := by
      rw [hG0_top]
      exact hy
    obtain ⟨c, -, hc⟩ := Submodule.mem_map.mp hy'
    refine ⟨MvPolynomial.C c, ?_, ?_⟩
    · rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.isHomogeneous_C (Fin r) c
    · change MvPolynomial.aeval (R := K) x (MvPolynomial.C c) = y
      rw [MvPolynomial.aeval_C]
      exact hc
  have honto1 : ∀ y ∈ G 1, ∃ p ∈ 𝒜 1, φ p = y := by
    intro y hy
    have hy' : y ∈ Submodule.span K (Set.range x) := by rwa [hspan]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K (v := x)).mp hy'
    refine ⟨∑ i, c i • (MvPolynomial.X i : MvPolynomial (Fin r) K), ?_, ?_⟩
    · show (∑ i, c i • (MvPolynomial.X i : MvPolynomial (Fin r) K)) ∈
          MvPolynomial.homogeneousSubmodule (Fin r) K 1
      rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [map_sum]
      simp only [map_smul, φ, MvPolynomial.aeval_X]
      exact hc
  -- the dimension count step
  have hstep_surj : ∀ m ≥ 1, ∀ y ∈ G (m + 1),
      ∃ a ∈ G m, ∃ b ∈ G m, y = s0 * a + s1 * b := by
    intro m hm y hy
    let μ : (G m × G m) →ₗ[K] G (m + 1) :=
      { toFun := fun ab =>
          ⟨s0 * (ab.1 : A) + s1 * (ab.2 : A), by
            have hm1 : s0 * (ab.1 : A) ∈ G (1 + m) :=
              SetLike.mul_mem_graded h0 ab.1.2
            have hm2 : s1 * (ab.2 : A) ∈ G (1 + m) :=
              SetLike.mul_mem_graded h1 ab.2.2
            have hsum := (G (1 + m)).add_mem hm1 hm2
            simpa [Nat.add_comm] using hsum⟩
        map_add' := by
          intro a b
          ext
          simp [mul_add, add_assoc, add_left_comm, add_comm]
        map_smul' := by
          intro c a
          ext
          simp [Algebra.smul_def, mul_assoc, mul_comm]
          ring }
    let ι : G (m - 1) →ₗ[K] (G m × G m) :=
      { toFun := fun c =>
          (⟨s1 * (c : A), by
              have hm1 : 1 + (m - 1) = m := by omega
              have hmem := SetLike.mul_mem_graded h1 c.2
              rwa [hm1] at hmem⟩,
            ⟨-(s0 * (c : A)), by
              have hm1 : 1 + (m - 1) = m := by omega
              have hmem := SetLike.mul_mem_graded h0 c.2
              rw [hm1] at hmem
              exact (G m).neg_mem hmem⟩)
        map_add' := by
          intro a b
          ext
          · simp [mul_add]
          · simp [mul_add]
            ring
        map_smul' := by
          intro c a
          ext <;> simp [Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] }
    have hι_inj : Function.Injective ι := by
      intro c d hcd
      have h1eq : s1 * (c : A) = s1 * (d : A) := by
        have := congrArg (fun z : G m × G m => (z.1 : A)) hcd
        simpa [ι] using this
      have h0eq : s0 * (c : A) = s0 * (d : A) := by
        have := congrArg (fun z : G m × G m => (z.2 : A)) hcd
        have hneg : -(s0 * (c : A)) = -(s0 * (d : A)) := by simpa [ι] using this
        exact neg_injective hneg
      let e : G (m - 1) := c - d
      have hs0e : s0 * (e : A) = 0 := by
        simp [e, mul_sub, h0eq]
      have hs1e : s1 * (e : A) = 0 := by
        simp [e, mul_sub, h1eq]
      have he0 : e = 0 := Subtype.ext (hreg (m - 1) (e : A) e.2 hs0e hs1e)
      exact sub_eq_zero.mp he0
    have hker_eq : LinearMap.ker μ = LinearMap.range ι := by
      apply le_antisymm
      · intro x hx
        rw [LinearMap.mem_ker] at hx
        have hxA : s0 * (x.1 : A) + s1 * (x.2 : A) = 0 := by
          have := congrArg (fun z : G (m + 1) => (z : A)) hx
          simpa [μ] using this
        have hms : m - 1 + 1 = m := by omega
        have hx1mem : (x.1 : A) ∈ G (m - 1 + 1) := by
          simpa [hms] using x.1.2
        have hx2mem : (x.2 : A) ∈ G (m - 1 + 1) := by
          simpa [hms] using x.2.2
        obtain ⟨c, hc, ha, hb⟩ := hsyz (m - 1) (x.1 : A) hx1mem (x.2 : A) hx2mem hxA
        refine ⟨⟨c, hc⟩, ?_⟩
        ext
        · simpa [ι] using ha.symm
        · simpa [ι] using hb.symm
      · intro z hz
        obtain ⟨c, rfl⟩ := hz
        rw [LinearMap.mem_ker]
        apply Subtype.ext
        change s0 * (s1 * (c : A)) + s1 * (-(s0 * (c : A))) = 0
        ring
    have hfr_ker : Module.finrank K (LinearMap.ker μ) = (m - 1) * e + 1 := by
      rw [hker_eq, LinearMap.finrank_range_of_inj hι_inj, hdim (m - 1)]
    have hdom : Module.finrank K (G m × G m) = 2 * (m * e + 1) := by
      rw [Module.finrank_prod, hdim m]
      ring
    have hrank := LinearMap.finrank_range_add_finrank_ker μ
    rw [hdom, hfr_ker] at hrank
    have hmul : (m - 1) * e + e = m * e := by
      have h := Nat.sub_add_cancel hm
      calc (m - 1) * e + e = (m - 1) * e + 1 * e := by rw [one_mul]
        _ = ((m - 1) + 1) * e := by rw [Nat.add_mul]
        _ = m * e := by rw [h]
    have hrange_fr : Module.finrank K (LinearMap.range μ) = (m + 1) * e + 1 := by
      have hgoal : Module.finrank K (LinearMap.range μ) = m * e + e + 1 := by omega
      rw [hgoal]
      ring
    have hrange_top : LinearMap.range μ = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [hrange_fr, hdim (m + 1)]
    have hy_range : (⟨y, hy⟩ : G (m + 1)) ∈ LinearMap.range μ := by
      rw [hrange_top]
      exact Submodule.mem_top
    obtain ⟨ab, hab⟩ := hy_range
    refine ⟨(ab.1 : A), ab.1.2, (ab.2 : A), ab.2.2, ?_⟩
    have hv := congrArg (fun z : G (m + 1) => (z : A)) hab
    simpa [μ] using hv.symm
  have honto_ge1 : ∀ m ≥ 1, ∀ y ∈ G m, ∃ p ∈ 𝒜 m, φ p = y := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact honto1
    | succ m hm ih =>
        intro y hy
        obtain ⟨a, ha, b, hb, hy_eq⟩ := hstep_surj m hm y hy
        obtain ⟨pa, hpa, hφpa⟩ := ih a ha
        obtain ⟨pb, hpb, hφpb⟩ := ih b hb
        obtain ⟨p0, hp0, hφp0⟩ := honto1 s0 h0
        obtain ⟨p1, hp1, hφp1⟩ := honto1 s1 h1
        let p := p0 * pa + p1 * pb
        refine ⟨p, ?_, ?_⟩
        · have h1' : p0 * pa ∈ 𝒜 (1 + m) := SetLike.mul_mem_graded hp0 hpa
          have h2' : p1 * pb ∈ 𝒜 (1 + m) := SetLike.mul_mem_graded hp1 hpb
          have hsum := (𝒜 (1 + m)).add_mem h1' h2'
          simpa [p, Nat.add_comm] using hsum
        · have hp0_s : φ p0 = s0 := hφp0
          have hp1_s : φ p1 = s1 := hφp1
          simp only [p, map_add, map_mul, hp0_s, hp1_s, hφpa, hφpb]
          exact hy_eq.symm
  have honto : ∀ m, ∀ y ∈ G m, ∃ p ∈ 𝒜 m, φ p = y := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact honto0
    · exact honto_ge1 m hm
  have hsurj : Function.Surjective φ := by
    intro a
    have hmem_range : ∀ b : A, ∃ p : MvPolynomial (Fin r) K, φ p = b := by
      intro b
      induction b using DirectSum.Decomposition.inductionOn G with
      | zero => exact ⟨0, by simp⟩
      | homogeneous m =>
          obtain ⟨p, _, hp⟩ := honto _ (m : A) m.2
          exact ⟨p, hp⟩
      | add m m' hm hm' =>
          obtain ⟨p, hp⟩ := hm
          obtain ⟨p', hp'⟩ := hm'
          exact ⟨p + p', by rw [map_add, hp, hp']⟩
    exact hmem_range a
  -- define the ideal generated by the quadrics in the kernel
  let I : Ideal (MvPolynomial (Fin r) K) :=
    Ideal.span {q | q ∈ 𝒜 2 ∧ φ q = 0}
  have hI_hom : I.IsHomogeneous 𝒜 := by
    apply Ideal.homogeneous_span
    intro q hq
    exact ⟨2, hq.1⟩
  have hI_le_ker : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    have hspan_le : I ≤ RingHom.ker (φ : MvPolynomial (Fin r) K →+* A) := by
      rw [Ideal.span_le]
      rintro q ⟨hq, hφq⟩
      exact hφq
    exact hspan_le ha
  let qmap : MvPolynomial (Fin r) K →ₐ[K] (MvPolynomial (Fin r) K ⧸ I) :=
    Ideal.Quotient.mkₐ K I
  let ψ : (MvPolynomial (Fin r) K ⧸ I) →ₐ[K] A :=
    Ideal.Quotient.liftₐ I φ hI_le_ker
  have hψq : ∀ p, ψ (qmap p) = φ p := by
    intro p
    have h := AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp I φ hI_le_ker) p
    simpa [qmap, ψ] using h
  let T := MvPolynomial (Fin r) K ⧸ I
  let Tpiece : ℕ → Submodule K T :=
    fun m => TauCeti.GradedAlgebra.quotientPiece 𝒜 I m
  haveI hTgrad : GradedAlgebra Tpiece :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
  haveI hfinA : ∀ m, Module.Finite K (𝒜 m) := fun m =>
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin r) K m)
  haveI hfinT : ∀ m, Module.Finite K (Tpiece m) := fun m =>
    TauCeti.GradedAlgebra.finite_quotientPiece 𝒜 I m
  have hψ_mem : ∀ m, ∀ t ∈ Tpiece m, ψ t ∈ G m := by
    intro m t ht
    obtain ⟨p, hp, hpt⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp ht
    have hq : ψ (qmap p) = φ p := hψq p
    have htp : (qmap p : T) = t := by
      simpa [qmap] using hpt
    rw [← htp, hq]
    exact hφ_hom hp
  let ψm : ∀ m, Tpiece m →ₗ[K] G m := fun m =>
    { toFun := fun t => ⟨ψ (t : T), hψ_mem m t t.2⟩
      map_add' := by
        intro a b
        ext
        simp
      map_smul' := by
        intro c a
        ext
        simp }
  have hψm_surj : ∀ m, Function.Surjective (ψm m) := by
    intro m y
    obtain ⟨p, hp, hφp⟩ := honto m (y : A) y.2
    have hqT : qmap p ∈ Tpiece m := by
      change Ideal.Quotient.mk I p ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I m
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hp
    refine ⟨⟨qmap p, hqT⟩, ?_⟩
    apply Subtype.ext
    change ψ (qmap p) = (y : A)
    rw [hψq p, hφp]
  -- linear independence of the chosen generators
  obtain ⟨p0, hp0, hφp0⟩ := honto1 s0 h0
  obtain ⟨p1, hp1, hφp1⟩ := honto1 s1 h1
  let u0T : T := qmap p0
  let u1T : T := qmap p1
  have hu0_memT : u0T ∈ Tpiece 1 := by
    change Ideal.Quotient.mk I p0 ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I 1
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hp0
  have hu1_memT : u1T ∈ Tpiece 1 := by
    change Ideal.Quotient.mk I p1 ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I 1
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hp1
  let u0u : Tpiece 1 := ⟨u0T, hu0_memT⟩
  let u1u : Tpiece 1 := ⟨u1T, hu1_memT⟩
  have hψu0 : ψm 1 u0u = (⟨s0, h0⟩ : G 1) := by
    apply Subtype.ext
    change ψ (qmap p0) = s0
    rw [hψq p0, hφp0]
  have hψu1 : ψm 1 u1u = (⟨s1, h1⟩ : G 1) := by
    apply Subtype.ext
    change ψ (qmap p1) = s1
    rw [hψq p1, hφp1]
  have hu_indep : LinearIndependent K ![u0u, u1u] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h' := congrArg (ψm 1) h
    simp only [map_add, map_smul, hψu0, hψu1, map_zero] at h'
    exact (LinearIndependent.pair_iff.mp hs_indep_G) a b h'
  have hφ1_inj : ∀ p ∈ 𝒜 1, φ p = 0 → p = 0 := by
    intro p hp hφp
    have hp' : p ∈ Submodule.span K
        (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) K)) := by
      rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
      exact hp
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K
      (v := (MvPolynomial.X : Fin r → MvPolynomial (Fin r) K))).mp hp'
    have hsum : ∑ i, c i • x i = 0 := by
      have hφeq : φ p = ∑ i, c i • x i := by
        rw [← hc, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_smul, φ, MvPolynomial.aeval_X]
      rw [← hφeq]
      exact hφp
    have hc0 := (Fintype.linearIndependent_iff.mp hli) c hsum
    rw [← hc]
    simp [hc0]
  have hψ1_inj : Function.Injective (ψm 1) := by
    intro x y hxy
    have hz : ψm 1 (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hdiff : x - y = 0 := by
      obtain ⟨p, hp, hpt⟩ :=
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp (x - y).2
      have hqpt : qmap p = ((x - y : Tpiece 1) : T) := by
        simpa [qmap] using hpt
      have hψzero : ψ ((x - y : Tpiece 1) : T) = 0 := by
        have := congrArg (fun z : G 1 => (z : A)) hz
        simpa [ψm] using this
      have hφzero : φ p = 0 := by
        rw [← hψq p, hqpt]
        exact hψzero
      have hp0' : p = 0 := hφ1_inj p hp hφzero
      have hzeroT : ((x - y : Tpiece 1) : T) = 0 := by
        rw [← hqpt, hp0']
        simp
      exact Subtype.ext hzeroT
    exact sub_eq_zero.mp hdiff
  have hfrT1 : Module.finrank K (Tpiece 1) = e + 1 := by
    have hbij : Function.Bijective (ψm 1) := ⟨hψ1_inj, hψm_surj 1⟩
    have hfr : Module.finrank K (Tpiece 1) = Module.finrank K (G 1) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofBijective (ψm 1) hbij)
    rw [hfr, hdim 1]
    simp
  let k : ℕ := Module.finrank K (Tpiece 1) - Fintype.card (Fin 2)
  have hk : k = e - 1 := by
    dsimp [k]
    rw [hfrT1]
    simp
  obtain ⟨bT, hbT_inl, hbT_inr⟩ :=
    LinearIndependent.exists_basis_sum_fin_of_span_union_eq_top
      (K := K) (V := Tpiece 1) (ι := Fin 2) (v := ![u0u, u1u]) hu_indep
      (S := Set.univ) (by simp)
  have hbT0 : bT (Sum.inl 0) = u0u := by
    simpa using hbT_inl (0 : Fin 2)
  have hbT1 : bT (Sum.inl 1) = u1u := by
    simpa using hbT_inl (1 : Fin 2)
  let tvec : Fin k → Tpiece 1 := fun j => bT (Sum.inr j)
  have hspan_bT : Tpiece 1 = Submodule.span K
      (Set.range (fun idx : Fin 2 ⊕ Fin k => (bT idx : T))) := by
    have h := congrArg (Submodule.map (Tpiece 1).subtype) bT.span_eq
    rw [Submodule.map_subtype_top, Submodule.map_span] at h
    have himg : ((Tpiece 1).subtype : Tpiece 1 → T) '' Set.range bT =
        Set.range (fun idx : Fin 2 ⊕ Fin k => (bT idx : T)) := by
      ext z
      constructor
      · rintro ⟨y, ⟨idx, rfl⟩, rfl⟩
        exact ⟨idx, rfl⟩
      · rintro ⟨idx, rfl⟩
        exact ⟨bT idx, ⟨idx, rfl⟩, rfl⟩
    rw [himg] at h
    exact h.symm
  -- the quadratic reduction relation in the quotient
  have hmul2 : ∀ a ∈ Tpiece 1, ∀ b ∈ Tpiece 1,
      ∃ a1 ∈ Tpiece 1, ∃ a2 ∈ Tpiece 1,
        (a : T) * (b : T) = u0T * (a1 : T) + u1T * (a2 : T) := by
    intro a ha b hb
    obtain ⟨p, hp, hpa⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp ha
    obtain ⟨q, hq, hqb⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hb
    have hpa' : qmap p = (a : T) := by simpa [qmap] using hpa
    have hqb' : qmap q = (b : T) := by simpa [qmap] using hqb
    have hpq_mem : p * q ∈ 𝒜 2 := by
      have h := SetLike.mul_mem_graded hp hq
      simpa using h
    obtain ⟨aG, haG, bG, hbG, hEq⟩ :=
      hstep_surj 1 (by norm_num) (φ (p * q)) (hφ_hom hpq_mem)
    obtain ⟨pa, hpa1, hφpa⟩ := honto1 aG haG
    obtain ⟨pb, hpb1, hφpb⟩ := honto1 bG hbG
    let a1 : T := qmap pa
    let a2 : T := qmap pb
    have ha1_mem : a1 ∈ Tpiece 1 := by
      change Ideal.Quotient.mk I pa ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I 1
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hpa1
    have ha2_mem : a2 ∈ Tpiece 1 := by
      change Ideal.Quotient.mk I pb ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I 1
      exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hpb1
    refine ⟨a1, ha1_mem, a2, ha2_mem, ?_⟩
    let r : MvPolynomial (Fin r) K := p * q - p0 * pa - p1 * pb
    have hr_mem : r ∈ 𝒜 2 := by
      have h1 : p0 * pa ∈ 𝒜 2 := by
        have h := SetLike.mul_mem_graded hp0 hpa1
        simpa using h
      have h2 : p1 * pb ∈ 𝒜 2 := by
        have h := SetLike.mul_mem_graded hp1 hpb1
        simpa using h
      exact (𝒜 2).sub_mem ((𝒜 2).sub_mem hpq_mem h1) h2
    have hφr : φ r = 0 := by
      have hφpq : φ (p * q) = s0 * aG + s1 * bG := hEq
      have hφp0pa : φ (p0 * pa) = s0 * aG := by
        rw [map_mul, hφp0, hφpa]
      have hφp1pb : φ (p1 * pb) = s1 * bG := by
        rw [map_mul, hφp1, hφpb]
      simp only [r, map_sub, hφpq, hφp0pa, hφp1pb]
      ring
    have hrI : r ∈ I := Ideal.subset_span ⟨hr_mem, hφr⟩
    have hqmap_r : qmap r = 0 := by
      change Ideal.Quotient.mk I r = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hrI
    have hqmap_split : qmap (p * q) - qmap (p0 * pa) - qmap (p1 * pb) = 0 := by
      simpa [r, map_sub] using hqmap_r
    have hqmap_pr : qmap (p * q) = qmap (p0 * pa) + qmap (p1 * pb) := by
      linear_combination hqmap_split
    calc (a : T) * (b : T) = qmap p * qmap q := by rw [hpa', hqb']
      _ = qmap (p * q) := (map_mul qmap p q).symm
      _ = u0T * a1 + u1T * a2 := by
          rw [hqmap_pr, map_mul, map_mul]
  -- normal-form spanning sets
  let f : ∀ m, (Fin (m + 1) ⊕ (Fin m × Fin k)) → T := fun m idx =>
    match idx with
    | Sum.inl j => u0T ^ (m - j.val) * u1T ^ j.val
    | Sum.inr q => u0T ^ (m - 1 - q.1.val) * u1T ^ q.1.val * (tvec q.2 : T)
  have hTpiece_pow : ∀ m, Tpiece m = (Tpiece 1) ^ m := by
    intro m
    have h := Submodule.map_pow (M := 𝒜 1) qmap m
    rw [MvPolynomial.homogeneousSubmodule_one_pow] at h
    simpa [Tpiece, qmap, TauCeti.GradedAlgebra.quotientPiece_def] using h
  have hshift0 : ∀ (a b : ℕ) (v : T),
      u0T ^ a * u1T ^ b * v * u0T = u0T ^ (a + 1) * u1T ^ b * v := by
    intro a b v
    calc u0T ^ a * u1T ^ b * v * u0T
        = (u0T ^ a * u0T) * (u1T ^ b * v) := by ac_rfl
      _ = u0T ^ (a + 1) * (u1T ^ b * v) := by rw [pow_succ]
      _ = u0T ^ (a + 1) * u1T ^ b * v := by rw [mul_assoc]
  have hshift1 : ∀ (a b : ℕ) (v : T),
      u0T ^ a * u1T ^ b * v * u1T = u0T ^ a * u1T ^ (b + 1) * v := by
    intro a b v
    calc u0T ^ a * u1T ^ b * v * u1T
        = u0T ^ a * (u1T ^ b * u1T) * v := by ac_rfl
      _ = u0T ^ a * u1T ^ (b + 1) * v := by rw [pow_succ]
  have hshift0' : ∀ (a b : ℕ),
      u0T ^ a * u1T ^ b * u0T = u0T ^ (a + 1) * u1T ^ b := by
    intro a b
    simpa using hshift0 a b (1 : T)
  have hshift1' : ∀ (a b : ℕ),
      u0T ^ a * u1T ^ b * u1T = u0T ^ a * u1T ^ (b + 1) := by
    intro a b
    simpa using hshift1 a b (1 : T)
  have hshift0_right : ∀ (a b : ℕ) (v : T),
      u0T * (u0T ^ a * u1T ^ b * v) = u0T ^ (a + 1) * u1T ^ b * v := by
    intro a b v
    calc u0T * (u0T ^ a * u1T ^ b * v)
        = (u0T ^ a * u1T ^ b * v) * u0T := by ac_rfl
      _ = u0T ^ (a + 1) * u1T ^ b * v := hshift0 a b v
  have hshift1_right : ∀ (a b : ℕ) (v : T),
      u1T * (u0T ^ a * u1T ^ b * v) = u0T ^ a * u1T ^ (b + 1) * v := by
    intro a b v
    calc u1T * (u0T ^ a * u1T ^ b * v)
        = (u0T ^ a * u1T ^ b * v) * u1T := by ac_rfl
      _ = u0T ^ a * u1T ^ (b + 1) * v := hshift1 a b v
  -- closure under multiplication by the chosen linear forms
  have hgen0 : ∀ m ≥ 1, ∀ idx, f m idx * u0T ∈
      Submodule.span K (Set.range (f (m + 1))) := by
    intro m hm idx
    rcases idx with j | ⟨j, l⟩
    · have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
      have hexp : m + 1 - j.val = (m - j.val) + 1 := by omega
      refine Submodule.subset_span ⟨Sum.inl ⟨j.val, by omega⟩, ?_⟩
      calc f (m + 1) (Sum.inl ⟨j.val, by omega⟩)
          = u0T ^ (m + 1 - j.val) * u1T ^ j.val := by simp [f]
        _ = u0T ^ ((m - j.val) + 1) * u1T ^ j.val := by rw [hexp]
        _ = u0T ^ (m - j.val) * u1T ^ j.val * u0T := (hshift0' _ _).symm
        _ = f m (Sum.inl j) * u0T := by simp [f]
    · have hj : j.val ≤ m - 1 := by omega
      have hexp : m - j.val = (m - 1 - j.val) + 1 := by omega
      refine Submodule.subset_span ⟨Sum.inr (⟨j.val, by omega⟩, l), ?_⟩
      calc f (m + 1) (Sum.inr (⟨j.val, by omega⟩, l))
          = u0T ^ (m + 1 - 1 - j.val) * u1T ^ j.val * (tvec l : T) := by simp [f]
        _ = u0T ^ (m - j.val) * u1T ^ j.val * (tvec l : T) := by
              have hsub : m + 1 - 1 - j.val = m - j.val := by omega
              rw [hsub]
        _ = u0T ^ ((m - 1 - j.val) + 1) * u1T ^ j.val * (tvec l : T) := by rw [hexp]
        _ = u0T ^ (m - 1 - j.val) * u1T ^ j.val * (tvec l : T) * u0T :=
              (hshift0 (m - 1 - j.val) j.val (tvec l : T)).symm
        _ = f m (Sum.inr (j, l)) * u0T := by simp [f]
  have hgen1 : ∀ m ≥ 1, ∀ idx, f m idx * u1T ∈
      Submodule.span K (Set.range (f (m + 1))) := by
    intro m hm idx
    rcases idx with j | ⟨j, l⟩
    · have hj : j.val ≤ m := Nat.lt_succ_iff.mp j.isLt
      have hexp : m + 1 - (j.val + 1) = m - j.val := by omega
      refine Submodule.subset_span ⟨Sum.inl ⟨j.val + 1, by omega⟩, ?_⟩
      calc f (m + 1) (Sum.inl ⟨j.val + 1, by omega⟩)
          = u0T ^ (m + 1 - (j.val + 1)) * u1T ^ (j.val + 1) := by simp [f]
        _ = u0T ^ (m - j.val) * u1T ^ (j.val + 1) := by rw [hexp]
        _ = u0T ^ (m - j.val) * u1T ^ j.val * u1T := (hshift1' _ _).symm
        _ = f m (Sum.inl j) * u1T := by simp [f]
    · have hj : j.val ≤ m - 1 := by omega
      have hexp : m - (j.val + 1) = m - 1 - j.val := by omega
      refine Submodule.subset_span ⟨Sum.inr (⟨j.val + 1, by omega⟩, l), ?_⟩
      calc f (m + 1) (Sum.inr (⟨j.val + 1, by omega⟩, l))
          = u0T ^ (m + 1 - 1 - (j.val + 1)) * u1T ^ (j.val + 1) * (tvec l : T) := by
              simp [f]
        _ = u0T ^ (m - (j.val + 1)) * u1T ^ (j.val + 1) * (tvec l : T) := by
              have hsub : m + 1 - 1 - (j.val + 1) = m - (j.val + 1) := by omega
              rw [hsub]
        _ = u0T ^ (m - 1 - j.val) * u1T ^ (j.val + 1) * (tvec l : T) := by rw [hexp]
        _ = u0T ^ (m - 1 - j.val) * u1T ^ j.val * (tvec l : T) * u1T :=
              (hshift1 (m - 1 - j.val) j.val (tvec l : T)).symm
        _ = f m (Sum.inr (j, l)) * u1T := by simp [f]
  have hspan_mul0 : ∀ (m : ℕ) (hm : m ≥ 1) (z : T),
      z ∈ Submodule.span K (Set.range (f m)) →
      z * u0T ∈ Submodule.span K (Set.range (f (m + 1))) := by
    intro m hm z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro x hx
      rcases hx with ⟨idx, rfl⟩
      exact hgen0 m hm idx
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact (Submodule.span K (Set.range (f (m + 1)))).add_mem hx hy
    · intro c x _ hx
      rw [smul_mul_assoc]
      exact (Submodule.span K (Set.range (f (m + 1)))).smul_mem c hx
  have hspan_mul1 : ∀ (m : ℕ) (hm : m ≥ 1) (z : T),
      z ∈ Submodule.span K (Set.range (f m)) →
      z * u1T ∈ Submodule.span K (Set.range (f (m + 1))) := by
    intro m hm z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · intro x hx
      rcases hx with ⟨idx, rfl⟩
      exact hgen1 m hm idx
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact (Submodule.span K (Set.range (f (m + 1)))).add_mem hx hy
    · intro c x _ hx
      rw [smul_mul_assoc]
      exact (Submodule.span K (Set.range (f (m + 1)))).smul_mem c hx
  have hmul_mem : ∀ (m : ℕ) (hm : m ≥ 1),
      (Tpiece m ≤ Submodule.span K (Set.range (f m))) →
      ∀ (idx : Fin (m + 1) ⊕ (Fin m × Fin k)) (idx2 : Fin 2 ⊕ Fin k),
      f m idx * (bT idx2 : T) ∈ Submodule.span K (Set.range (f (m + 1))) := by
    intro m hm ih idx idx2
    rcases idx2 with i | l'
    · fin_cases i
      · change f m idx * ((bT (Sum.inl 0) : Tpiece 1) : T) ∈
            Submodule.span K (Set.range (f (m + 1)))
        rw [hbT0]
        simpa [u0u] using hgen0 m hm idx
      · change f m idx * ((bT (Sum.inl 1) : Tpiece 1) : T) ∈
            Submodule.span K (Set.range (f (m + 1)))
        rw [hbT1]
        simpa [u1u] using hgen1 m hm idx
    · rcases idx with j | ⟨j, l⟩
      · refine Submodule.subset_span ⟨Sum.inr (j, l'), ?_⟩
        change f (m + 1) (Sum.inr (j, l')) = f m (Sum.inl j) * (tvec l' : T)
        have hsub : m + 1 - 1 - j.val = m - j.val := by omega
        simp only [f]
        rw [hsub]
      · have hz_t : f m (Sum.inr (j, l)) =
            (u0T ^ (m - 1 - j.val) * u1T ^ j.val) * (tvec l : T) := by
          simp [f]
        obtain ⟨a1, ha1, a2, ha2, hmul_eq⟩ :=
          hmul2 (tvec l) (tvec l).2 (tvec l') (tvec l').2
        have hpow0 : u0T ^ (m - 1 - j.val) ∈ Tpiece (m - 1 - j.val) := by
          have h := SetLike.pow_mem_graded (A := Tpiece) (m - 1 - j.val) hu0_memT
          simpa using h
        have hpow1 : u1T ^ j.val ∈ Tpiece j.val := by
          have h := SetLike.pow_mem_graded (A := Tpiece) j.val hu1_memT
          simpa using h
        have hz_mem : u0T ^ (m - 1 - j.val) * u1T ^ j.val ∈ Tpiece (m - 1) := by
          have h := SetLike.mul_mem_graded hpow0 hpow1
          have hidx : (m - 1 - j.val) + j.val = m - 1 := by omega
          rwa [hidx] at h
        have hprod_mem1 : (u0T ^ (m - 1 - j.val) * u1T ^ j.val) * a1 ∈ Tpiece m := by
          have h := SetLike.mul_mem_graded hz_mem ha1
          have hidx : (m - 1) + 1 = m := by omega
          rwa [hidx] at h
        have hprod_mem2 : (u0T ^ (m - 1 - j.val) * u1T ^ j.val) * a2 ∈ Tpiece m := by
          have h := SetLike.mul_mem_graded hz_mem ha2
          have hidx : (m - 1) + 1 = m := by omega
          rwa [hidx] at h
        have hmem1 := hspan_mul0 m hm _ (ih hprod_mem1)
        have hmem2 := hspan_mul1 m hm _ (ih hprod_mem2)
        have hfinal : f m (Sum.inr (j, l)) * (tvec l' : T) =
            u0T * ((u0T ^ (m - 1 - j.val) * u1T ^ j.val) * a1) +
              u1T * ((u0T ^ (m - 1 - j.val) * u1T ^ j.val) * a2) := by
          rw [hz_t, mul_assoc, hmul_eq]
          ring
        rw [hfinal]
        refine (Submodule.span K (Set.range (f (m + 1)))).add_mem ?_ ?_
        · rw [mul_comm]
          exact hmem1
        · rw [mul_comm]
          exact hmem2
  have hle0 : Tpiece 0 ≤ Submodule.span K (Set.range (f 0)) := by
    rw [hTpiece_pow 0, Submodule.pow_zero, Submodule.one_eq_span]
    intro z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨c, rfl⟩ := hz
    exact Submodule.smul_mem _ c (Submodule.subset_span
      ⟨Sum.inl 0, by simp [f]⟩)
  have hle1 : Tpiece 1 ≤ Submodule.span K (Set.range (f 1)) := by
    rw [hspan_bT]
    apply Submodule.span_mono
    rintro z ⟨idx, rfl⟩
    cases idx with
    | inl i =>
        fin_cases i
        · refine ⟨Sum.inl 0, ?_⟩
          change f 1 (Sum.inl 0) = ((bT (Sum.inl 0) : Tpiece 1) : T)
          rw [hbT0]
          change u0T ^ 1 * u1T ^ 0 = (u0u : T)
          simp [u0u]
        · refine ⟨Sum.inl 1, ?_⟩
          change f 1 (Sum.inl 1) = ((bT (Sum.inl 1) : Tpiece 1) : T)
          rw [hbT1]
          change u0T ^ 0 * u1T ^ 1 = (u1u : T)
          simp [u1u]
    | inr l =>
        refine ⟨Sum.inr (⟨0, by omega⟩, l), ?_⟩
        simp [f, tvec]
  have hstep_le : ∀ m ≥ 1,
      Tpiece m ≤ Submodule.span K (Set.range (f m)) →
      Tpiece (m + 1) ≤ Submodule.span K (Set.range (f (m + 1))) := by
    intro m hm ih
    have hprod_le :
        Submodule.span K (Set.range (f m)) *
          Submodule.span K (Set.range (fun idx : Fin 2 ⊕ Fin k => (bT idx : T))) ≤
        Submodule.span K (Set.range (f (m + 1))) := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rcases hx with ⟨idx, rfl⟩
      rcases hy with ⟨idx2, rfl⟩
      exact hmul_mem m hm ih idx idx2
    rw [hTpiece_pow (m + 1), Submodule.pow_succ, ← hTpiece_pow m]
    apply Submodule.mul_le.mpr
    intro a ha b hb
    exact Submodule.mul_le.mp hprod_le a (ih ha) b (by rw [← hspan_bT]; exact hb)
  have hle_ge1 : ∀ m ≥ 1, Tpiece m ≤ Submodule.span K (Set.range (f m)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hle1
    | succ n hn ih => exact hstep_le n hn ih
  have hle : ∀ m, Tpiece m ≤ Submodule.span K (Set.range (f m)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact hle0
    · exact hle_ge1 m hm
  have hcard_domain : ∀ m,
      Fintype.card (Fin (m + 1) ⊕ (Fin m × Fin k)) = m * e + 1 := by
    intro m
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hk]
    have he1 : e - 1 + 1 = e := Nat.sub_add_cancel he
    have hme : m * (e - 1) + m = m * e := by
      calc m * (e - 1) + m = m * (e - 1) + m * 1 := by rw [mul_one]
        _ = m * ((e - 1) + 1) := by rw [Nat.mul_add]
        _ = m * e := by rw [he1]
    omega
  have htop_dim : ∀ m, Module.finrank K (Tpiece m) ≤ m * e + 1 := by
    intro m
    have hsp := hle m
    haveI : Module.Finite K (Submodule.span K (Set.range (f m))) :=
      Module.Finite.span_of_finite K (Set.finite_range (f m))
    have hfr_mono := Submodule.finrank_mono hsp
    have hfr_card : Module.finrank K (Submodule.span K (Set.range (f m))) ≤
        Fintype.card (Fin (m + 1) ⊕ (Fin m × Fin k)) := by
      haveI : Fintype (Set.range (f m)) := Set.fintypeRange (f m)
      have h1 := finrank_span_le_card (R := K) (Set.range (f m))
      have h2 : (Set.range (f m)).toFinset.card ≤
          Fintype.card (Fin (m + 1) ⊕ (Fin m × Fin k)) := by
        rw [Set.toFinset_card]
        refine Fintype.card_le_of_surjective
          (fun idx : Fin (m + 1) ⊕ (Fin m × Fin k) =>
            (⟨f m idx, ⟨idx, rfl⟩⟩ : Set.range (f m))) ?_
        rintro ⟨z, idx, rfl⟩
        exact ⟨idx, rfl⟩
      calc Module.finrank K (Submodule.span K (Set.range (f m)))
          ≤ (Set.range (f m)).toFinset.card := h1
        _ ≤ Fintype.card (Fin (m + 1) ⊕ (Fin m × Fin k)) := h2
    calc Module.finrank K (Tpiece m)
        ≤ Module.finrank K (Submodule.span K (Set.range (f m))) := hfr_mono
      _ ≤ Fintype.card (Fin (m + 1) ⊕ (Fin m × Fin k)) := hfr_card
      _ = m * e + 1 := hcard_domain m
  have hψm_bij : ∀ m, Function.Bijective (ψm m) := by
    intro m
    refine ⟨?_, hψm_surj m⟩
    have hrank := LinearMap.finrank_range_add_finrank_ker (ψm m)
    have hrange_top : LinearMap.range (ψm m) = ⊤ :=
      LinearMap.range_eq_top.mpr (hψm_surj m)
    have hfr_range : Module.finrank K (LinearMap.range (ψm m)) = m * e + 1 := by
      rw [hrange_top]
      simpa using hdim m
    have htop := htop_dim m
    rw [hfr_range] at hrank
    have hker0 : Module.finrank K (LinearMap.ker (ψm m)) = 0 := by omega
    have hzeroKer : ∀ x : LinearMap.ker (ψm m), x = 0 := by
      intro x
      obtain ⟨a, ha, hax⟩ := (Module.finrank_eq_zero_iff.mp hker0) x
      apply Subtype.ext
      have h := congrArg (fun z : LinearMap.ker (ψm m) => (z : Tpiece m)) hax
      change a • (x : Tpiece m) = 0 at h
      have h2 := congrArg (fun z : Tpiece m => a⁻¹ • z) h
      simpa [smul_smul, inv_mul_cancel₀ ha] using h2
    haveI : Subsingleton (LinearMap.ker (ψm m)) :=
      ⟨fun x y => by rw [hzeroKer x, hzeroKer y]⟩
    refine LinearMap.ker_eq_bot.mp ?_
    rw [eq_bot_iff]
    intro x hx
    have hx0 : (⟨x, hx⟩ : LinearMap.ker (ψm m)) = 0 := Subsingleton.elim _ _
    exact congrArg Subtype.val hx0
  have hkernel : RingHom.ker (MvPolynomial.aeval (R := K) x) = I := by
    apply le_antisymm
    · intro p hp
      have hpφ : φ p = 0 := by
        simpa [φ] using hp
      let w : Fin r → ℕ := (1 : Fin r → ℕ)
      let S := Finset.image (Finsupp.weight w) p.support
      have hcompI : ∀ n ∈ S,
          MvPolynomial.weightedHomogeneousComponent w n p ∈ I := by
        intro n hn
        let qn := MvPolynomial.weightedHomogeneousComponent w n p
        have hqn_hom : qn ∈ 𝒜 n := by
          have h := MvPolynomial.weightedHomogeneousComponent_mem w p n
          simpa [qn, w, 𝒜, MvPolynomial.weightedHomogeneousSubmodule_one] using h
        have hqn_ker : φ qn = 0 := by
          have h := Stacks.MvPolynomial.aeval_weightedHomogeneousComponent_eq_zero
            G x w (by simpa [w] using hx) (by simpa [φ] using hpφ) n
          simpa [qn, φ] using h
        let t : Tpiece n :=
          ⟨qmap qn, by
            change Ideal.Quotient.mk I qn ∈
              TauCeti.GradedAlgebra.quotientPiece 𝒜 I n
            exact TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hqn_hom⟩
        have hψt : ψm n t = 0 := by
          apply Subtype.ext
          change ψ (qmap qn) = 0
          rw [hψq qn, hqn_ker]
        have ht0 : t = 0 := (hψm_bij n).1 (by
          rw [hψt, map_zero])
        have hqmap0 : qmap qn = 0 := by
          have := congrArg (fun z : Tpiece n => (z : T)) ht0
          simpa [t] using this
        have hmk0 : Ideal.Quotient.mk I qn = 0 := by
          simpa [qmap] using hqmap0
        exact Ideal.Quotient.eq_zero_iff_mem.mp hmk0
      rw [← Stacks.MvPolynomial.sum_weightedHomogeneousComponent_support w p]
      exact Submodule.sum_mem I (fun n hn => hcompI n hn)
    · intro p hp
      have hpφ := hI_le_ker p hp
      simpa [φ] using hpφ
  refine ⟨?_, ?_⟩
  · simpa [φ] using hsurj
  · change RingHom.ker (φ : MvPolynomial (Fin r) K →+* A) = I
    exact hkernel


theorem quadric_generation_family {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (G : ℕ → Submodule R A) [GradedAlgebra G]
    (hfin : ∀ m, Module.Finite R (G m)) (hproj : ∀ m, Module.Projective R (G m))
    {r : ℕ} (x : Fin r → A) (hx : ∀ i, x i ∈ G 1)
    (hfib : ∀ p : PrimeSpectrum R, let K := AlgebraicClosure p.asIdeal.ResidueField
      let xK : Fin r → TensorProduct R K A := fun i => 1 ⊗ₜ x i
      Function.Surjective (MvPolynomial.aeval (R := K) xK) ∧
      RingHom.ker (MvPolynomial.aeval (R := K) xK) = Ideal.span {q | q ∈
        MvPolynomial.homogeneousSubmodule (Fin r) K 2 ∧ MvPolynomial.aeval xK q = 0}) :
    Function.Surjective (MvPolynomial.aeval (R := R) x) ∧
    RingHom.ker (MvPolynomial.aeval (R := R) x) = Ideal.span {q | q ∈
      MvPolynomial.homogeneousSubmodule (Fin r) R 2 ∧ MvPolynomial.aeval x q = 0} ∧
    (RingHom.ker (MvPolynomial.aeval (R := R) x)).FG := by
  classical
  let P := MvPolynomial (Fin r) R
  let 𝒜 : ℕ → Submodule R P := fun m => MvPolynomial.homogeneousSubmodule (Fin r) R m
  haveI h𝒜grad : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let φ : P →ₐ[R] A := MvPolynomial.aeval (R := R) x
  have hφ_hom : ∀ {m : ℕ} {q : P}, q ∈ 𝒜 m → φ q ∈ G m := by
    intro m q hq
    have hq0 : q.IsHomogeneous m := by
      rw [← MvPolynomial.mem_homogeneousSubmodule]
      change q ∈ MvPolynomial.homogeneousSubmodule (Fin r) R m at hq
      exact hq
    have hq' : q.IsWeightedHomogeneous (1 : Fin r → ℕ) m := hq0
    exact Stacks.MvPolynomial.aeval_mem_of_isWeightedHomogeneous G x (1 : Fin r → ℕ)
      (by simpa using hx) hq'
  have hfin𝒜 : ∀ m, Module.Finite R (𝒜 m) := fun m =>
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin r) R m)
  have hproj𝒜 : ∀ m, Module.Projective R (𝒜 m) := fun m =>
    Module.Projective.of_basis (Stacks.MvPolynomial.basisHomogeneousSubmodule (Fin r) R m)
  let f : ∀ m, 𝒜 m →ₗ[R] G m := fun m =>
    { toFun := fun q => ⟨φ (q : P), hφ_hom q.2⟩
      map_add' := by
        intro a b
        ext
        simp
      map_smul' := by
        intro c a
        ext
        simp }
  have hbase_range : ∀ (M : Type u) [AddCommGroup M] [Module R M]
      (L : Type u) [CommRing L] [Algebra R L] (p : Submodule R M),
      p.baseChange L = LinearMap.range
        ((p.subtype.restrictScalars R).baseChange L :
          TensorProduct R L p →ₗ[L] TensorProduct R L M) := by
    intro M _ _ L _ _ p
    apply le_antisymm
    · rw [Submodule.baseChange_eq_span, Submodule.span_le]
      rintro z hz
      obtain ⟨m, hm, hzm⟩ := Submodule.mem_map.mp hz
      refine ⟨(1 : L) ⊗ₜ[R] ⟨m, hm⟩, ?_⟩
      rw [LinearMap.baseChange_tmul]
      simpa using hzm
    · intro z hz
      obtain ⟨w, rfl⟩ := hz
      induction w using TensorProduct.inductionOn with
      | tmul a x =>
          rw [LinearMap.baseChange_tmul]
          exact Submodule.tmul_mem_baseChange_of_mem a x.2
      | add w1 w2 ih1 ih2 =>
          rw [map_add]
          exact (p.baseChange L).add_mem ih1 ih2
  -- degreewise surjectivity on the algebraic closure of every residue field
  have hLdeg : ∀ (p : PrimeSpectrum R) (m : ℕ),
      ∀ y ∈ Submodule.baseChange (AlgebraicClosure p.asIdeal.ResidueField) (G m),
        ∃ q ∈ MvPolynomial.homogeneousSubmodule (Fin r)
            (AlgebraicClosure p.asIdeal.ResidueField) m,
          MvPolynomial.aeval (R := AlgebraicClosure p.asIdeal.ResidueField)
            (fun i => (1 : AlgebraicClosure p.asIdeal.ResidueField) ⊗ₜ[R] x i) q = y := by
    intro p m y hy
    let L : Type u := AlgebraicClosure p.asIdeal.ResidueField
    let xL : Fin r → TensorProduct R L A := fun i => 1 ⊗ₜ x i
    let φL : MvPolynomial (Fin r) L →ₐ[L] TensorProduct R L A :=
      MvPolynomial.aeval (R := L) xL
    let Gb := fun d : ℕ => Submodule.baseChange L (G d)
    haveI hGb : GradedAlgebra Gb := by
      change GradedAlgebra (fun d : ℕ => Submodule.baseChange L (G d))
      exact GradedAlgebra.baseChange (S := L) G
    have hxL : ∀ i, xL i ∈ Gb 1 := fun i =>
      Submodule.tmul_mem_baseChange_of_mem (1 : L) (hx i)
    have hfibp := hfib p
    dsimp only at hfibp
    obtain ⟨hφL_surj, _⟩ := hfibp
    obtain ⟨q, hφq⟩ := hφL_surj y
    let w : Fin r → ℕ := (1 : Fin r → ℕ)
    let qm := MvPolynomial.weightedHomogeneousComponent w m q
    have hqm_hom : qm ∈ MvPolynomial.homogeneousSubmodule (Fin r) L m := by
      have h := MvPolynomial.weightedHomogeneousComponent_mem w q m
      simpa [qm, w, MvPolynomial.weightedHomogeneousSubmodule_one] using h
    have hqm_map : φL qm = y := by
      let S := Finset.image (Finsupp.weight w) q.support
      have hq_eq : ∑ d ∈ S, MvPolynomial.weightedHomogeneousComponent w d q = q :=
        Stacks.MvPolynomial.sum_weightedHomogeneousComponent_support w q
      have hsumS : ∑ d ∈ S, φL (MvPolynomial.weightedHomogeneousComponent w d q) = y := by
        rw [← map_sum, hq_eq, hφq]
      let T := insert m S
      let z : ℕ → TensorProduct R L A := fun d =>
        φL (MvPolynomial.weightedHomogeneousComponent w d q) - if d = m then y else 0
      have hz_mem : ∀ d, z d ∈ Gb d := by
        intro d
        have hcomp_mem : MvPolynomial.weightedHomogeneousComponent w d q ∈
            MvPolynomial.homogeneousSubmodule (Fin r) L d := by
          have h := MvPolynomial.weightedHomogeneousComponent_mem w q d
          simpa [w, MvPolynomial.weightedHomogeneousSubmodule_one] using h
        have hφcomp : φL (MvPolynomial.weightedHomogeneousComponent w d q) ∈ Gb d :=
          Stacks.MvPolynomial.aeval_mem_of_isWeightedHomogeneous Gb xL w hxL hcomp_mem
        by_cases hd : d = m
        · subst d
          simpa [z, hy] using (Gb m).sub_mem hφcomp hy
        · simpa [z, hd] using hφcomp
      have hsumT1 : ∑ d ∈ T, φL (MvPolynomial.weightedHomogeneousComponent w d q) = y := by
        by_cases hmS : m ∈ S
        · have hTS : T = S := Finset.insert_eq_of_mem hmS
          rw [hTS, hsumS]
        · have hTS : T = insert m S := rfl
          have hqm0 : MvPolynomial.weightedHomogeneousComponent w m q = 0 := by
            exact MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem w q m hmS
          rw [hTS, Finset.sum_insert hmS, hsumS]
          simp [qm, hqm0]
      have hsumT2 : ∑ d ∈ T, (if d = m then y else (0 : TensorProduct R L A)) = y := by
        have hmT : m ∈ T := Finset.mem_insert_self m S
        rw [Finset.sum_ite_eq']
        simp [hmT]
      have hsum_zero : ∑ d ∈ T, z d = 0 := by
        calc ∑ d ∈ T, z d
            = ∑ d ∈ T, φL (MvPolynomial.weightedHomogeneousComponent w d q) -
                ∑ d ∈ T, (if d = m then y else (0 : TensorProduct R L A)) := by
              rw [← Finset.sum_sub_distrib]
          _ = y - y := by rw [hsumT1, hsumT2]
          _ = 0 := sub_self y
      have hmem_m : m ∈ T := Finset.mem_insert_self m S
      have hz_zero :=
        Stacks.MvPolynomial.eq_zero_of_sum_mem_graded_eq_zero Gb T z hz_mem hsum_zero m hmem_m
      have hzm : z m = 0 := hz_zero
      have hzm' : φL (MvPolynomial.weightedHomogeneousComponent w m q) - y = 0 := by
        simpa [z] using hzm
      have hmap : φL (MvPolynomial.weightedHomogeneousComponent w m q) = y :=
        sub_eq_zero.mp hzm'
      simpa [qm] using hmap
    exact ⟨qm, hqm_hom, hqm_map⟩
  -- base change to the algebraic closure of a residue field is degreewise surjective
  have hLsurj_f : ∀ (p : PrimeSpectrum R) (m : ℕ),
      Function.Surjective ((f m).baseChange
        (AlgebraicClosure p.asIdeal.ResidueField)) := by
    intro p m
    let L : Type u := AlgebraicClosure p.asIdeal.ResidueField
    let φL : MvPolynomial (Fin r) L →ₐ[L] TensorProduct R L A :=
      MvPolynomial.aeval (R := L) (fun i => (1 : L) ⊗ₜ[R] x i)
    let algE := MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) R L
    have hmapA : Submodule.map algE.toLinearMap ((𝒜 m).baseChange L) =
        MvPolynomial.homogeneousSubmodule (Fin r) L m := by
      rw [Submodule.baseChange_eq_span, Submodule.map_span]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hz
        change MvPolynomial.algebraTensorAlgEquiv R L (1 ⊗ₜ[R] q) ∈
          MvPolynomial.homogeneousSubmodule (Fin r) L m
        rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
        exact hq.map (algebraMap R L)
      · rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
          AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
        rintro _ ⟨d, hd, rfl⟩
        refine Submodule.subset_span
          ⟨TensorProduct.tmul R 1 (MvPolynomial.monomial d (1 : R)), ?_, ?_⟩
        · refine Submodule.mem_map.mpr ?_
          exact ⟨MvPolynomial.monomial d (1 : R),
            MvPolynomial.isHomogeneous_monomial (1 : R) hd, rfl⟩
        · change MvPolynomial.algebraTensorAlgEquiv R L
              (1 ⊗ₜ[R] MvPolynomial.monomial d (1 : R)) =
            MvPolynomial.monomial d (1 : L)
          rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul,
            MvPolynomial.map_monomial]
          simp
    have hφL_comp : ∀ q : MvPolynomial (Fin r) L,
        φL q = (LinearMap.baseChange L φ.toLinearMap) (algE.symm q) := by
      intro q
      have h := MvPolynomial.aeval_one_tmul_eq_map_algebraTensorAlgEquiv_symm
        (R := R) (S := L) (A := A) (y := x) q
      have hco : ∀ z : TensorProduct R L P,
          (Algebra.TensorProduct.map (AlgHom.id R L) φ) z =
            (LinearMap.baseChange L φ.toLinearMap) z := by
        intro z
        rw [LinearMap.baseChange_eq_lTensor]
        rfl
      calc φL q
          = (MvPolynomial.aeval (R := L) (fun i => (1 : L) ⊗ₜ[R] x i)) q := rfl
        _ = (Algebra.TensorProduct.map (AlgHom.id R L) φ) (algE.symm q) := h
        _ = (LinearMap.baseChange L φ.toLinearMap) (algE.symm q) := hco _
    have hcomp : ((G m).subtype.restrictScalars R) ∘ₗ f m =
        φ.toLinearMap ∘ₗ (𝒜 m).subtype := by
      ext q
      simp [f, φ]
    have hG_inj : Function.Injective
        (((G m).subtype.restrictScalars R).baseChange L) := by
      let projG : A →ₗ[R] G m :=
        (GradedAlgebra.proj G m).codRestrict (G m)
          (fun a => TauCeti.GradedAlgebra.proj_mem G m a)
      have hretract : projG.comp ((G m).subtype.restrictScalars R) = LinearMap.id := by
        apply LinearMap.ext
        intro q
        apply Subtype.ext
        change GradedAlgebra.proj G m (q : A) = (q : A)
        exact TauCeti.GradedAlgebra.proj_of_mem_same (𝒜 := G) q.2
      have hleft : (projG.baseChange L).comp
          (((G m).subtype.restrictScalars R).baseChange L) = LinearMap.id := by
        rw [← LinearMap.baseChange_comp, hretract, LinearMap.baseChange_id]
      have hleft_apply : ∀ z, (projG.baseChange L)
          (((G m).subtype.restrictScalars R).baseChange L z) = z := by
        intro z
        have := congrArg (fun g => g z) hleft
        simpa [LinearMap.comp_apply] using this
      intro u v huv
      have := congrArg (fun z => (projG.baseChange L) z) huv
      rw [hleft_apply u, hleft_apply v] at this
      exact this
    intro w
    let jG := ((G m).subtype.restrictScalars R).baseChange L
    let y : TensorProduct R L A := jG w
    have hy : y ∈ Submodule.baseChange L (G m) := by
      rw [hbase_range A L (G m)]
      exact ⟨w, rfl⟩
    obtain ⟨q, hq_hom, hq_map⟩ := hLdeg p m y hy
    have hq_mem_map : q ∈ Submodule.map algE.toLinearMap ((𝒜 m).baseChange L) := by
      rw [hmapA]
      exact hq_hom
    obtain ⟨z, hz_mem, hz_eq⟩ := Submodule.mem_map.mp hq_mem_map
    have hz_range : z ∈ LinearMap.range
        (((𝒜 m).subtype.restrictScalars R).baseChange L :
          TensorProduct R L (𝒜 m) →ₗ[L] TensorProduct R L P) := by
      rw [← hbase_range P L (𝒜 m)]
      exact hz_mem
    obtain ⟨v, hv⟩ := hz_range
    refine ⟨v, ?_⟩
    apply hG_inj
    have h1 : jG ((f m).baseChange L v) =
        (LinearMap.baseChange L φ.toLinearMap) ((𝒜 m).subtype.baseChange L v) := by
      have hcompL := congrArg (LinearMap.baseChange L) hcomp
      rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hcompL
      have := congrArg (fun g => g v) hcompL
      simpa [jG, LinearMap.comp_apply] using this
    have h2 : (𝒜 m).subtype.baseChange L v = z := hv
    have h3 : (LinearMap.baseChange L φ.toLinearMap) z = φL q := by
      have hsymm : algE.symm q = z := by
        rw [← hz_eq]
        exact algE.symm_apply_apply z
      rw [hφL_comp q, hsymm]
    have h4 : jG w = φL q := hq_map.symm
    exact h1.trans (by rw [h2, h3, h4])
  have hsurj_f : ∀ m, Function.Surjective (f m) := by
    intro m
    let Nm := (G m) ⧸ LinearMap.range (f m)
    have hsub : Subsingleton Nm := by
      refine HodgeAtoms.subsingleton_of_subsingleton_residueField_tensor (A := R) (B := R) ?_
      intro p hp
      let pS : PrimeSpectrum R := ⟨p, hp⟩
      let L : Type u := AlgebraicClosure pS.asIdeal.ResidueField
      let qG := (LinearMap.range (f m)).mkQ
      have hmk_zero : qG.comp (f m) = 0 := by
        apply LinearMap.ext
        intro a
        change Submodule.Quotient.mk (f m a) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨a, rfl⟩
      have hz0 : ∀ z : TensorProduct R L Nm, z = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul k x =>
            obtain ⟨g, rfl⟩ := (LinearMap.range (f m)).mkQ_surjective x
            obtain ⟨v, hv⟩ := hLsurj_f pS m (k ⊗ₜ[R] g)
            calc k ⊗ₜ[R] (Submodule.Quotient.mk g : Nm)
                = (qG.baseChange L) (k ⊗ₜ[R] g) := by
                  rw [LinearMap.baseChange_tmul]
                  rfl
              _ = (qG.baseChange L) ((f m).baseChange L v) := by rw [← hv]
              _ = ((qG.comp (f m)).baseChange L) v := by
                  rw [LinearMap.baseChange_comp]
                  rfl
              _ = 0 := by rw [hmk_zero, LinearMap.baseChange_zero]; rfl
        | add z1 z2 ih1 ih2 => rw [ih1, ih2, add_zero]
      exact ⟨fun x y => (hz0 x).trans (hz0 y).symm⟩
    intro y
    have hy0 : (Submodule.Quotient.mk (p := LinearMap.range (f m)) y : Nm) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero
      (p := LinearMap.range (f m))).mp hy0
  have honto : ∀ m, ∀ y ∈ G m, ∃ q ∈ 𝒜 m, φ q = y := by
    intro m y hy
    obtain ⟨q, hq⟩ := hsurj_f m ⟨y, hy⟩
    refine ⟨(q : P), q.2, ?_⟩
    exact congrArg (fun z : G m => (z : A)) hq
  have hsurj_φ : Function.Surjective φ := by
    intro a
    have hmem_range : ∀ b : A, ∃ p : P, φ p = b := by
      intro b
      induction b using DirectSum.Decomposition.inductionOn G with
      | zero => exact ⟨0, by simp⟩
      | homogeneous m =>
          obtain ⟨p, _, hp⟩ := honto _ (m : A) m.2
          exact ⟨p, hp⟩
      | add m m' hm hm' =>
          obtain ⟨p, hp⟩ := hm
          obtain ⟨p', hp'⟩ := hm'
          exact ⟨p + p', by rw [map_add, hp, hp']⟩
    exact hmem_range a
  let K : ∀ m, Submodule R (𝒜 m) := fun m => LinearMap.ker (f m)
  have hprojK : ∀ m, Module.Projective R (K m) := by
    intro m
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (f m) LinearMap.id (hsurj_f m)
    have hcompl := LinearMap.isCompl_range_ker_of_comp_eq_id hs
    exact Module.Projective.of_isCompl hcompl.symm
  have hfinK : ∀ m, Module.Finite R (K m) := by
    intro m
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (f m) LinearMap.id (hsurj_f m)
    let r : 𝒜 m →ₗ[R] K m :=
      { toFun := fun x => ⟨x - s (f m x), by
          change f m (x - s (f m x)) = 0
          have hfx : f m (s (f m x)) = f m x := by
            have := congrArg (fun g => g (f m x)) hs
            simpa [LinearMap.comp_apply] using this
          rw [map_sub, hfx, sub_self]⟩
        map_add' := by
          intro a b
          apply Subtype.ext
          change (a : 𝒜 m) + (b : 𝒜 m) -
              s (f m ((a : 𝒜 m) + (b : 𝒜 m))) =
            ((a : 𝒜 m) - s (f m (a : 𝒜 m))) +
              ((b : 𝒜 m) - s (f m (b : 𝒜 m)))
          rw [map_add (f m) a b, map_add s (f m a) (f m b)]
          abel
        map_smul' := by
          intro c a
          apply Subtype.ext
          change c • (a : 𝒜 m) - s (f m (c • (a : 𝒜 m))) =
            c • ((a : 𝒜 m) - s (f m (a : 𝒜 m)))
          rw [map_smul (f m) c a, map_smul s c (f m a), smul_sub] }
    have hr_surj : Function.Surjective r := by
      intro k
      refine ⟨k, ?_⟩
      apply Subtype.ext
      change (k : 𝒜 m) - s (f m (k : 𝒜 m)) = (k : 𝒜 m)
      have hk : f m (k : 𝒜 m) = 0 := k.2
      rw [hk, map_zero, sub_zero]
    exact Module.Finite.of_surjective r hr_surj
  have hφ_eq_zero_of_memK : ∀ {d : ℕ} (b : K d),
      φ ((b : 𝒜 d) : P) = 0 := by
    intro d b
    have hb : f d (b : 𝒜 d) = 0 := b.2
    have hval : (f d (b : 𝒜 d) : A) = 0 := by rw [hb]; rfl
    change φ ((b : 𝒜 d) : P) = 0
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk] using hval
  have hmemK_of_φ_eq_zero : ∀ {d : ℕ} {q : P} (hq : q ∈ 𝒜 d),
      φ q = 0 → (⟨q, hq⟩ : 𝒜 d) ∈ K d := by
    intro d q hq hφq
    change f d ⟨q, hq⟩ = 0
    apply Subtype.ext
    change φ q = (0 : A)
    exact hφq
  let mulKer : ∀ (m : ℕ) (hm : 2 ≤ m),
      (𝒜 (m - 2)) ⊗[R] (K 2) →ₗ[R] K m := fun m hm =>
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b =>
              ⟨⟨(a : P) * ((b : 𝒜 2) : P), by
                  have hmul := SetLike.mul_mem_graded a.2 (b : 𝒜 2).2
                  have hidx : m - 2 + 2 = m := by omega
                  rwa [hidx] at hmul⟩,
                by
                  change f m ⟨(a : P) * ((b : 𝒜 2) : P), _⟩ = 0
                  apply Subtype.ext
                  change φ ((a : P) * ((b : 𝒜 2) : P)) = 0
                  rw [map_mul, hφ_eq_zero_of_memK b, mul_zero]⟩
            map_add' := by
              intro b1 b2
              apply Subtype.ext
              apply Subtype.ext
              change (a : P) * (((b1 : 𝒜 2) : P) + ((b2 : 𝒜 2) : P)) =
                (a : P) * ((b1 : 𝒜 2) : P) + (a : P) * ((b2 : 𝒜 2) : P)
              rw [mul_add]
            map_smul' := by
              intro c b
              apply Subtype.ext
              apply Subtype.ext
              change (a : P) * (c • ((b : 𝒜 2) : P)) =
                c • ((a : P) * ((b : 𝒜 2) : P))
              rw [Algebra.mul_smul_comm] }
        map_add' := by
          intro a1 a2
          apply LinearMap.ext
          intro b
          apply Subtype.ext
          apply Subtype.ext
          change (((a1 : P) + (a2 : P)) * ((b : 𝒜 2) : P)) =
            (a1 : P) * ((b : 𝒜 2) : P) + (a2 : P) * ((b : 𝒜 2) : P)
          rw [add_mul]
        map_smul' := by
          intro c a
          apply LinearMap.ext
          intro b
          apply Subtype.ext
          apply Subtype.ext
          change (c • (a : P)) * ((b : 𝒜 2) : P) =
            c • ((a : P) * ((b : 𝒜 2) : P))
          rw [Algebra.smul_mul_assoc] }
  have hLsurj_g : ∀ (p : PrimeSpectrum R) (m : ℕ) (hm : 2 ≤ m),
      Function.Surjective ((mulKer m hm).baseChange
        (AlgebraicClosure p.asIdeal.ResidueField)) := by
    intro p m hm
    let L : Type u := AlgebraicClosure p.asIdeal.ResidueField
    let xL : Fin r → TensorProduct R L A := fun i => 1 ⊗ₜ[R] x i
    let φL : MvPolynomial (Fin r) L →ₐ[L] TensorProduct R L A :=
      MvPolynomial.aeval (R := L) xL
    let algE := MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) R L
    have hmapHom : ∀ d : ℕ,
        Submodule.map algE.toLinearMap ((𝒜 d).baseChange L) =
          MvPolynomial.homogeneousSubmodule (Fin r) L d := by
      intro d
      rw [Submodule.baseChange_eq_span, Submodule.map_span]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨q, hq, rfl⟩ := Submodule.mem_map.mp hz
        change MvPolynomial.algebraTensorAlgEquiv R L (1 ⊗ₜ[R] q) ∈
          MvPolynomial.homogeneousSubmodule (Fin r) L d
        rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul]
        exact hq.map (algebraMap R L)
      · rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported,
          AddMonoidAlgebra.supported_eq_span_single, Submodule.span_le]
        rintro _ ⟨d', hd', rfl⟩
        refine Submodule.subset_span
          ⟨TensorProduct.tmul R 1 (MvPolynomial.monomial d' (1 : R)), ?_, ?_⟩
        · refine Submodule.mem_map.mpr ?_
          exact ⟨MvPolynomial.monomial d' (1 : R),
            MvPolynomial.isHomogeneous_monomial (1 : R) hd', rfl⟩
        · change MvPolynomial.algebraTensorAlgEquiv R L
              (1 ⊗ₜ[R] MvPolynomial.monomial d' (1 : R)) =
            MvPolynomial.monomial d' (1 : L)
          rw [MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul,
            MvPolynomial.map_monomial]
          simp
    have hφL_comp : ∀ q : MvPolynomial (Fin r) L,
        φL q = (LinearMap.baseChange L φ.toLinearMap) (algE.symm q) := by
      intro q
      have h := MvPolynomial.aeval_one_tmul_eq_map_algebraTensorAlgEquiv_symm
        (R := R) (S := L) (A := A) (y := x) q
      have hco : ∀ z : TensorProduct R L P,
          (Algebra.TensorProduct.map (AlgHom.id R L) φ) z =
            (LinearMap.baseChange L φ.toLinearMap) z := by
        intro z
        rw [LinearMap.baseChange_eq_lTensor]
        rfl
      calc φL q
          = (MvPolynomial.aeval (R := L) (fun i => (1 : L) ⊗ₜ[R] x i)) q := rfl
        _ = (Algebra.TensorProduct.map (AlgHom.id R L) φ) (algE.symm q) := h
        _ = (LinearMap.baseChange L φ.toLinearMap) (algE.symm q) := hco _
    have inj_of_retract : ∀ {M N : Type u} [AddCommGroup M] [Module R M]
        [AddCommGroup N] [Module R N] (i : M →ₗ[R] N) (r : N →ₗ[R] M),
        r.comp i = LinearMap.id → Function.Injective (i.baseChange L) := by
      intro M N _ _ _ _ i r hret
      have hleft : (r.baseChange L).comp (i.baseChange L) = LinearMap.id := by
        rw [← LinearMap.baseChange_comp, hret, LinearMap.baseChange_id]
      have hleft_apply : ∀ z, (r.baseChange L) ((i.baseChange L) z) = z := by
        intro z
        have := congrArg (fun g => g z) hleft
        simpa [LinearMap.comp_apply] using this
      intro u v huv
      have := congrArg (fun z => (r.baseChange L) z) huv
      rw [hleft_apply u, hleft_apply v] at this
      exact this
    -- retraction onto the degree-m polynomial piece
    let projP_m : P →ₗ[R] 𝒜 m :=
      (GradedAlgebra.proj 𝒜 m).codRestrict (𝒜 m)
        (fun a => TauCeti.GradedAlgebra.proj_mem 𝒜 m a)
    have hprojP_m_retract : projP_m.comp (𝒜 m).subtype = LinearMap.id := by
      apply LinearMap.ext
      intro q
      apply Subtype.ext
      change GradedAlgebra.proj 𝒜 m (q : P) = (q : P)
      exact TauCeti.GradedAlgebra.proj_of_mem_same (𝒜 := 𝒜) q.2
    -- a section of f m and the retraction onto its kernel
    obtain ⟨s_m, hs_m⟩ := Module.projective_lifting_property (f m) LinearMap.id (hsurj_f m)
    let r_m : 𝒜 m →ₗ[R] K m :=
      { toFun := fun x => ⟨x - s_m (f m x), by
          change f m (x - s_m (f m x)) = 0
          have hfx : f m (s_m (f m x)) = f m x := by
            have := congrArg (fun g => g (f m x)) hs_m
            simpa [LinearMap.comp_apply] using this
          rw [map_sub, hfx, sub_self]⟩
        map_add' := by
          intro a b
          apply Subtype.ext
          change (a : 𝒜 m) + (b : 𝒜 m) -
              s_m (f m ((a : 𝒜 m) + (b : 𝒜 m))) =
            ((a : 𝒜 m) - s_m (f m (a : 𝒜 m))) +
              ((b : 𝒜 m) - s_m (f m (b : 𝒜 m)))
          rw [map_add (f m) a b, map_add s_m (f m a) (f m b)]
          abel
        map_smul' := by
          intro c a
          apply Subtype.ext
          change c • (a : 𝒜 m) - s_m (f m (c • (a : 𝒜 m))) =
            c • ((a : 𝒜 m) - s_m (f m (a : 𝒜 m)))
          rw [map_smul (f m) c a, map_smul s_m c (f m a), smul_sub] }
    have hr_m_retract : r_m.comp (K m).subtype = LinearMap.id := by
      apply LinearMap.ext
      intro k
      apply Subtype.ext
      change (k : 𝒜 m) - s_m (f m (k : 𝒜 m)) = (k : 𝒜 m)
      have hk : f m (k : 𝒜 m) = 0 := k.2
      rw [hk, map_zero, sub_zero]
    let inclK : (K m) →ₗ[R] P := (𝒜 m).subtype.comp (K m).subtype
    let retractK : P →ₗ[R] K m := r_m.comp projP_m
    have hretractK : retractK.comp inclK = LinearMap.id := by
      apply LinearMap.ext
      intro k
      have h1 : projP_m ((𝒜 m).subtype ((K m).subtype k)) = (K m).subtype k := by
        have := congrArg (fun g => g ((K m).subtype k)) hprojP_m_retract
        simpa [LinearMap.comp_apply] using this
      have h2 : r_m ((K m).subtype k) = k := by
        have := congrArg (fun g => g k) hr_m_retract
        simpa [LinearMap.comp_apply] using this
      change r_m (projP_m ((𝒜 m).subtype ((K m).subtype k))) = k
      rw [h1, h2]
    have hinclK_inj : Function.Injective (inclK.baseChange L) := by
      have hleft : (retractK.baseChange L).comp (inclK.baseChange L) = LinearMap.id := by
        rw [← LinearMap.baseChange_comp, hretractK, LinearMap.baseChange_id]
      have hleft_apply : ∀ z, (retractK.baseChange L) ((inclK.baseChange L) z) = z := by
        intro z
        have := congrArg (fun g => g z) hleft
        simpa [LinearMap.comp_apply] using this
      intro u v huv
      have := congrArg (fun z => (retractK.baseChange L) z) huv
      rw [hleft_apply u, hleft_apply v] at this
      exact this
    -- retraction onto a graded piece of A
    have hG_inj : ∀ d : ℕ, Function.Injective
        (((G d).subtype.restrictScalars R).baseChange L) := by
      intro d
      let projG : A →ₗ[R] G d :=
        (GradedAlgebra.proj G d).codRestrict (G d)
          (fun a => TauCeti.GradedAlgebra.proj_mem G d a)
      have hretract : projG.comp ((G d).subtype.restrictScalars R) = LinearMap.id := by
        apply LinearMap.ext
        intro q
        apply Subtype.ext
        change GradedAlgebra.proj G d (q : A) = (q : A)
        exact TauCeti.GradedAlgebra.proj_of_mem_same (𝒜 := G) q.2
      have hleft : (projG.baseChange L).comp
          (((G d).subtype.restrictScalars R).baseChange L) = LinearMap.id := by
        rw [← LinearMap.baseChange_comp, hretract, LinearMap.baseChange_id]
      have hleft_apply : ∀ z, (projG.baseChange L)
          (((G d).subtype.restrictScalars R).baseChange L z) = z := by
        intro z
        have := congrArg (fun g => g z) hleft
        simpa [LinearMap.comp_apply] using this
      intro u v huv
      have := congrArg (fun z => (projG.baseChange L) z) huv
      rw [hleft_apply u, hleft_apply v] at this
      exact this
    -- decomposition of a pure base-changed tensor
    let inclK2P : (K 2) →ₗ[R] P :=
      ((𝒜 2).subtype.restrictScalars R).comp ((K 2).subtype.restrictScalars R)
    have hpair : ∀ (u : TensorProduct R L (𝒜 (m - 2)))
        (w : TensorProduct R L (K 2)),
        ∃ V : TensorProduct R L ((𝒜 (m - 2)) ⊗[R] (K 2)),
          (inclK.baseChange L) ((mulKer m hm).baseChange L V) =
            (LinearMap.baseChange L
                ((𝒜 (m - 2)).subtype.restrictScalars R) u) *
              ((inclK2P.restrictScalars R).baseChange L w) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul l1 a =>
          intro w
          induction w using TensorProduct.inductionOn with
          | tmul l2 b =>
              refine ⟨(l1 * l2) ⊗ₜ[R] (a ⊗ₜ[R] b), ?_⟩
              rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
                LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
              change (l1 * l2) ⊗ₜ[R]
                  (((a : P) * ((b : 𝒜 2) : P))) =
                (l1 ⊗ₜ[R] (a : P)) * (l2 ⊗ₜ[R] ((b : 𝒜 2) : P))
              rw [Algebra.TensorProduct.tmul_mul_tmul]
          | add w1 w2 ih1 ih2 =>
              obtain ⟨V1, hV1⟩ := ih1
              obtain ⟨V2, hV2⟩ := ih2
              refine ⟨V1 + V2, ?_⟩
              rw [map_add, map_add, map_add, hV1, hV2, mul_add]
      | add u1 u2 ih1 ih2 =>
          intro w
          obtain ⟨V1, hV1⟩ := ih1 w
          obtain ⟨V2, hV2⟩ := ih2 w
          refine ⟨V1 + V2, ?_⟩
          rw [map_add, map_add, map_add, hV1, hV2, add_mul]
    -- surjectivity on pure tensors, then by additivity
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul k q =>
        let qA : P := ((q : 𝒜 m) : P)
        have hqA_mem : qA ∈ 𝒜 m := (q : 𝒜 m).2
        have hqA_φ : φ qA = 0 := by
          change φ ((q : 𝒜 m) : P) = 0
          exact hφ_eq_zero_of_memK q
        let qL : MvPolynomial (Fin r) L := algE (1 ⊗ₜ[R] qA)
        have hqL_hom : qL ∈ MvPolynomial.homogeneousSubmodule (Fin r) L m := by
          have hmem : algE (1 ⊗ₜ[R] qA) ∈
              Submodule.map algE.toLinearMap ((𝒜 m).baseChange L) := by
            refine Submodule.mem_map.mpr ⟨1 ⊗ₜ[R] qA, ?_, rfl⟩
            exact Submodule.tmul_mem_baseChange_of_mem (1 : L) hqA_mem
          rwa [hmapHom m] at hmem
        have hqL_ker : φL qL = 0 := by
          rw [hφL_comp qL]
          have hsymm : algE.symm qL = (1 : L) ⊗ₜ[R] qA := by
            dsimp [qL]
            exact algE.symm_apply_apply _
          rw [hsymm, LinearMap.baseChange_tmul]
          change (1 : L) ⊗ₜ[R] φ qA = 0
          rw [hqA_φ, TensorProduct.tmul_zero]
        have hfibp := hfib p
        dsimp only at hfibp
        obtain ⟨_, hφL_ker⟩ := hfibp
        let w0 : Fin r → ℕ := (1 : Fin r → ℕ)
        let J := {b : MvPolynomial (Fin r) L //
          b ∈ MvPolynomial.homogeneousSubmodule (Fin r) L 2 ∧ φL b = 0}
        let rJ : J → MvPolynomial (Fin r) L := fun j => (j : MvPolynomial (Fin r) L)
        let eJ : J → ℕ := fun _ => 2
        have hqL_span : qL ∈ Ideal.span (Set.range rJ) := by
          have hqL_span' : qL ∈ Ideal.span
              {b | b ∈ MvPolynomial.homogeneousSubmodule (Fin r) L 2 ∧ φL b = 0} := by
            rw [← hφL_ker]
            change φL qL = 0
            exact hqL_ker
          have hrange_rJ : Set.range rJ =
              {b | b ∈ MvPolynomial.homogeneousSubmodule (Fin r) L 2 ∧ φL b = 0} := by
            ext b
            constructor
            · rintro ⟨j, rfl⟩
              exact j.2
            · intro hb
              exact ⟨⟨b, hb⟩, rfl⟩
          rw [hrange_rJ]
          exact hqL_span'
        have hrJ_hom : ∀ j : J, (rJ j).IsWeightedHomogeneous w0 (eJ j) := by
          intro j
          have hj : (rJ j).IsHomogeneous 2 := by
            rw [← MvPolynomial.mem_homogeneousSubmodule]
            exact j.2.1
          exact hj
        obtain ⟨hh, hh_sum, hh_deg⟩ :=
          MvPolynomial.exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
            (w := w0) (r := rJ) (e := eJ) hrJ_hom hqL_span m
        have hqL_hom_w : qL.IsWeightedHomogeneous w0 m := by
          have hq0 : qL.IsHomogeneous m := by
            rw [← MvPolynomial.mem_homogeneousSubmodule]
            exact hqL_hom
          exact hq0
        have hh_sum_eq : hh.sum (fun j q => q * rJ j) = qL := by
          rw [hh_sum]
          exact MvPolynomial.weightedHomogeneousComponent_eq_self hqL_hom_w
        -- lift each homogeneous coefficient and each quadratic relation
        have hterm_lift : ∀ j ∈ hh.support,
            ∃ (u : TensorProduct R L (𝒜 (m - 2)))
              (z : TensorProduct R L (K 2)),
              (LinearMap.baseChange L
                  ((𝒜 (m - 2)).subtype.restrictScalars R) u) =
                algE.symm (hh j) ∧
              ((inclK2P.restrictScalars R).baseChange L z) =
                algE.symm (rJ j) := by
          intro j hj
          have haj_hom : hh j ∈ MvPolynomial.homogeneousSubmodule (Fin r) L (m - 2) := by
            rw [MvPolynomial.mem_homogeneousSubmodule]
            show (hh j).IsWeightedHomogeneous w0 (m - 2)
            intro d hc
            have hd : d ∈ (hh j).support := Finsupp.mem_support_iff.mpr hc
            have hdeg := hh_deg j d hd
            dsimp [eJ] at hdeg
            omega
          have hmem_u : algE.symm (hh j) ∈ (𝒜 (m - 2)).baseChange L := by
            have hmem_map : hh j ∈
                Submodule.map algE.toLinearMap ((𝒜 (m - 2)).baseChange L) := by
              rw [hmapHom (m - 2)]
              exact haj_hom
            obtain ⟨z', hz'mem, hz'eq⟩ := Submodule.mem_map.mp hmem_map
            have hz' : z' = algE.symm (hh j) := by
              apply algE.injective
              have hz'eq' : algE z' = hh j := by simpa using hz'eq
              rw [hz'eq', algE.apply_symm_apply]
            rwa [← hz']
          have hrange_u : algE.symm (hh j) ∈ LinearMap.range
              (((𝒜 (m - 2)).subtype.restrictScalars R).baseChange L :
                TensorProduct R L (𝒜 (m - 2)) →ₗ[L] TensorProduct R L P) := by
            rw [← hbase_range P L (𝒜 (m - 2))]
            exact hmem_u
          obtain ⟨u, hu⟩ := hrange_u
          have hrj_hom : rJ j ∈ MvPolynomial.homogeneousSubmodule (Fin r) L 2 := j.2.1
          have hrj_ker : φL (rJ j) = 0 := j.2.2
          have hmem_v : algE.symm (rJ j) ∈ (𝒜 2).baseChange L := by
            have hmem_map : rJ j ∈
                Submodule.map algE.toLinearMap ((𝒜 2).baseChange L) := by
              rw [hmapHom 2]
              exact hrj_hom
            obtain ⟨z', hz'mem, hz'eq⟩ := Submodule.mem_map.mp hmem_map
            have hz' : z' = algE.symm (rJ j) := by
              apply algE.injective
              have hz'eq' : algE z' = rJ j := by simpa using hz'eq
              rw [hz'eq', algE.apply_symm_apply]
            rwa [← hz']
          have hrange_v : algE.symm (rJ j) ∈ LinearMap.range
              (((𝒜 2).subtype.restrictScalars R).baseChange L :
                TensorProduct R L (𝒜 2) →ₗ[L] TensorProduct R L P) := by
            rw [← hbase_range P L (𝒜 2)]
            exact hmem_v
          obtain ⟨v, hv⟩ := hrange_v
          -- v lies in the base change of the degree-2 kernel
          have hf2_comp : ((G 2).subtype.restrictScalars R) ∘ₗ f 2 =
              φ.toLinearMap ∘ₗ (𝒜 2).subtype.restrictScalars R := by
            apply LinearMap.ext
            intro a
            simp [f, φ]
          have hfv_zero : ((G 2).subtype.restrictScalars R).baseChange L
              ((f 2).baseChange L v) = 0 := by
            have hc := congrArg (LinearMap.baseChange L) hf2_comp
            rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at hc
            have hvφ : (LinearMap.baseChange L φ.toLinearMap)
                (((𝒜 2).subtype.restrictScalars R).baseChange L v) =
                φL (rJ j) := by
              rw [hv, ← hφL_comp (rJ j)]
            have happ := congrArg (fun g => g v) hc
            simp only [LinearMap.comp_apply] at happ
            rw [happ, hvφ, hrj_ker]
          have hf2_zero : (f 2).baseChange L v = 0 := by
            apply hG_inj 2
            simpa [map_zero] using hfv_zero
          -- splitting decomposition for degree 2
          obtain ⟨s2, hs2⟩ := Module.projective_lifting_property (f 2) LinearMap.id (hsurj_f 2)
          let r2 : 𝒜 2 →ₗ[R] K 2 :=
            { toFun := fun x => ⟨x - s2 (f 2 x), by
                change f 2 (x - s2 (f 2 x)) = 0
                have hfx : f 2 (s2 (f 2 x)) = f 2 x := by
                  have := congrArg (fun g => g (f 2 x)) hs2
                  simpa [LinearMap.comp_apply] using this
                rw [map_sub, hfx, sub_self]⟩
              map_add' := by
                intro a b
                apply Subtype.ext
                change (a : 𝒜 2) + (b : 𝒜 2) -
                    s2 (f 2 ((a : 𝒜 2) + (b : 𝒜 2))) =
                  ((a : 𝒜 2) - s2 (f 2 (a : 𝒜 2))) +
                    ((b : 𝒜 2) - s2 (f 2 (b : 𝒜 2)))
                rw [map_add (f 2) a b, map_add s2 (f 2 a) (f 2 b)]
                abel
              map_smul' := by
                intro c a
                apply Subtype.ext
                change c • (a : 𝒜 2) - s2 (f 2 (c • (a : 𝒜 2))) =
                  c • ((a : 𝒜 2) - s2 (f 2 (a : 𝒜 2)))
                rw [map_smul (f 2) c a, map_smul s2 c (f 2 a), smul_sub] }
          have hdecomp2 : ((K 2).subtype.comp r2) + (s2.comp (f 2)) = LinearMap.id := by
            apply LinearMap.ext
            intro x
            change ((x - s2 (f 2 x)) + s2 (f 2 x)) = x
            abel
          have hv_K : v ∈ (K 2).baseChange L := by
            have hc := congrArg (LinearMap.baseChange L) hdecomp2
            rw [LinearMap.baseChange_add, LinearMap.baseChange_comp,
              LinearMap.baseChange_comp, LinearMap.baseChange_id] at hc
            have happ := congrArg (fun g => g v) hc
            simp only [LinearMap.add_apply, LinearMap.comp_apply,
              LinearMap.id_apply, hf2_zero, map_zero, add_zero] at happ
            rw [hbase_range (𝒜 2) L (K 2)]
            exact ⟨r2.baseChange L v, happ⟩
          have hrange_z : v ∈ LinearMap.range
              (((K 2).subtype.restrictScalars R).baseChange L :
                TensorProduct R L (K 2) →ₗ[L] TensorProduct R L (𝒜 2)) := by
            rw [← hbase_range (𝒜 2) L (K 2)]
            exact hv_K
          obtain ⟨z, hz⟩ := hrange_z
          refine ⟨u, z, hu, ?_⟩
          have hcomp_incl : (inclK2P.restrictScalars R) =
              ((𝒜 2).subtype.restrictScalars R).comp
                ((K 2).subtype.restrictScalars R) := rfl
          rw [hcomp_incl, LinearMap.baseChange_comp, LinearMap.comp_apply, hz, hv]
        -- build a preimage of the sum by induction on the finite support
        have hsum_exists : ∀ s : Finset J, s ⊆ hh.support →
            ∃ V : TensorProduct R L ((𝒜 (m - 2)) ⊗[R] (K 2)),
              (inclK.baseChange L) ((mulKer m hm).baseChange L V) =
                k • ∑ j ∈ s, (algE.symm (hh j)) * (algE.symm (rJ j)) := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
              intro _
              exact ⟨0, by simp⟩
          | insert j s hjs ih =>
              intro hsubset
              have hjsup : j ∈ hh.support := hsubset (Finset.mem_insert_self j s)
              have hssub : s ⊆ hh.support := fun x hx =>
                hsubset (Finset.mem_insert_of_mem hx)
              obtain ⟨Vs, hVs⟩ := ih hssub
              obtain ⟨u, z, hu, hzrel⟩ := hterm_lift j hjsup
              obtain ⟨Vj, hVj⟩ := hpair u z
              refine ⟨k • Vj + Vs, ?_⟩
              simp only [map_add, map_smul]
              rw [hVj, hVs, Finset.sum_insert hjs, smul_add, hu, hzrel]
        obtain ⟨V, hV⟩ := hsum_exists hh.support (subset_refl _)
        refine ⟨V, ?_⟩
        apply hinclK_inj
        rw [hV]
        have hsum_support : ∑ j ∈ hh.support, hh j * rJ j = qL := by
          simpa [Finsupp.sum] using hh_sum_eq
        have hprod_sum : ∑ j ∈ hh.support,
            (algE.symm (hh j)) * (algE.symm (rJ j)) = (1 : L) ⊗ₜ[R] qA := by
          have h := congrArg algE.symm hsum_support
          have hsymm : algE.symm qL = (1 : L) ⊗ₜ[R] qA := by
            dsimp [qL]
            exact algE.symm_apply_apply _
          simpa [map_sum, map_mul, hsymm] using h
        rw [hprod_sum]
        calc k • ((1 : L) ⊗ₜ[R] qA)
            = k ⊗ₜ[R] qA := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          _ = (inclK.baseChange L) (k ⊗ₜ[R] q) := by
              rw [LinearMap.baseChange_tmul]
              rfl
    | add w1 w2 ih1 ih2 =>
        obtain ⟨V1, hV1⟩ := ih1
        obtain ⟨V2, hV2⟩ := ih2
        refine ⟨V1 + V2, ?_⟩
        rw [map_add, hV1, hV2]
  have hsurj_g : ∀ (m : ℕ) (hm : 2 ≤ m), Function.Surjective (mulKer m hm) := by
    intro m hm
    haveI : Module.Finite R (K m) := hfinK m
    refine (LinearMap.surjective_iff_forall_surjective_lTensor_residueField
      (R := R) (M := TensorProduct R (𝒜 (m - 2)) (K 2)) (N := K m)
      (mulKer m hm)).mpr ?_
    intro p
    let κ := p.asIdeal.ResidueField
    let L := AlgebraicClosure κ
    haveI : Module.FaithfullyFlat κ L := inferInstance
    have hL : Function.Surjective ((mulKer m hm).baseChange L) := by
      simpa [κ, L] using hLsurj_g p m hm
    have hfκ : Function.Surjective ((mulKer m hm).baseChange κ) := by
      apply (Module.FaithfullyFlat.lTensor_surjective_iff_surjective κ L
        ((mulKer m hm).baseChange κ)).mp
      have hbaseL : Function.Surjective
          (((mulKer m hm).baseChange κ).baseChange L) := by
        rw [LinearMap.baseChange_baseChange]
        intro y
        obtain ⟨z1, hz1⟩ := (TensorProduct.AlgebraTensorModule.cancelBaseChange
          R κ L L (K m)).symm.surjective y
        obtain ⟨z2, hz2⟩ := hL z1
        obtain ⟨z3, hz3⟩ := (TensorProduct.AlgebraTensorModule.cancelBaseChange
          R κ L L (TensorProduct R (𝒜 (m - 2)) (K 2))).surjective z2
        refine ⟨z3, ?_⟩
        simp [hz1, hz2, hz3]
      rwa [LinearMap.baseChange_eq_lTensor] at hbaseL
    simpa [κ, ← LinearMap.baseChange_eq_lTensor] using hfκ
  let inclKP : ∀ m, (K m) →ₗ[R] P := fun m => (𝒜 m).subtype.comp (K m).subtype
  have hK_base_inj : ∀ (m : ℕ) (L : Type u) [CommRing L] [Algebra R L],
      Function.Injective ((inclKP m).baseChange L) := by
    intro m L _ _
    let projP : P →ₗ[R] 𝒜 m :=
      (GradedAlgebra.proj 𝒜 m).codRestrict (𝒜 m)
        (fun a => TauCeti.GradedAlgebra.proj_mem 𝒜 m a)
    have hprojP_retract : projP.comp (𝒜 m).subtype = LinearMap.id := by
      apply LinearMap.ext
      intro q
      apply Subtype.ext
      change GradedAlgebra.proj 𝒜 m (q : P) = (q : P)
      exact TauCeti.GradedAlgebra.proj_of_mem_same (𝒜 := 𝒜) q.2
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (f m) LinearMap.id (hsurj_f m)
    let r : 𝒜 m →ₗ[R] K m :=
      { toFun := fun x => ⟨x - s (f m x), by
          change f m (x - s (f m x)) = 0
          have hfx : f m (s (f m x)) = f m x := by
            have := congrArg (fun g => g (f m x)) hs
            simpa [LinearMap.comp_apply] using this
          rw [map_sub, hfx, sub_self]⟩
        map_add' := by
          intro a b
          apply Subtype.ext
          change (a : 𝒜 m) + (b : 𝒜 m) -
              s (f m ((a : 𝒜 m) + (b : 𝒜 m))) =
            ((a : 𝒜 m) - s (f m (a : 𝒜 m))) +
              ((b : 𝒜 m) - s (f m (b : 𝒜 m)))
          rw [map_add (f m) a b, map_add s (f m a) (f m b)]
          abel
        map_smul' := by
          intro c a
          apply Subtype.ext
          change c • (a : 𝒜 m) - s (f m (c • (a : 𝒜 m))) =
            c • ((a : 𝒜 m) - s (f m (a : 𝒜 m)))
          rw [map_smul (f m) c a, map_smul s c (f m a), smul_sub] }
    have hr_retract : r.comp (K m).subtype = LinearMap.id := by
      apply LinearMap.ext
      intro k
      apply Subtype.ext
      change (k : 𝒜 m) - s (f m (k : 𝒜 m)) = (k : 𝒜 m)
      have hk : f m (k : 𝒜 m) = 0 := k.2
      rw [hk, map_zero, sub_zero]
    let retract : P →ₗ[R] K m := r.comp projP
    have hretract : retract.comp (inclKP m) = LinearMap.id := by
      apply LinearMap.ext
      intro k
      have h1 : projP ((𝒜 m).subtype ((K m).subtype k)) = (K m).subtype k := by
        have := congrArg (fun g => g ((K m).subtype k)) hprojP_retract
        simpa [LinearMap.comp_apply] using this
      have h2 : r ((K m).subtype k) = k := by
        have := congrArg (fun g => g k) hr_retract
        simpa [LinearMap.comp_apply] using this
      change r (projP ((𝒜 m).subtype ((K m).subtype k))) = k
      rw [h1, h2]
    have hleft : (retract.baseChange L).comp ((inclKP m).baseChange L) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, hretract, LinearMap.baseChange_id]
    have hleft_apply : ∀ z, (retract.baseChange L) ((inclKP m).baseChange L z) = z := by
      intro z
      have := congrArg (fun g => g z) hleft
      simpa [LinearMap.comp_apply] using this
    intro u v huv
    have := congrArg (fun z => (retract.baseChange L) z) huv
    rw [hleft_apply u, hleft_apply v] at this
    exact this
  have hK_small : ∀ m, m < 2 → ∀ q : K m, q = 0 := by
    intro m hm q
    haveI : Module.Finite R (K m) := hfinK m
    have hsub : Subsingleton (K m) := by
      refine HodgeAtoms.subsingleton_of_subsingleton_residueField_tensor (A := R) (B := R) ?_
      intro p hp
      let pS : PrimeSpectrum R := ⟨p, hp⟩
      let L : Type u := AlgebraicClosure pS.asIdeal.ResidueField
      let xL : Fin r → TensorProduct R L A := fun i => 1 ⊗ₜ[R] x i
      let φL : MvPolynomial (Fin r) L →ₐ[L] TensorProduct R L A :=
        MvPolynomial.aeval (R := L) xL
      let algE := MvPolynomial.algebraTensorAlgEquiv (σ := Fin r) R L
      have hφL_comp : ∀ p' : MvPolynomial (Fin r) L,
          φL p' = (LinearMap.baseChange L φ.toLinearMap) (algE.symm p') := by
        intro p'
        have h := MvPolynomial.aeval_one_tmul_eq_map_algebraTensorAlgEquiv_symm
          (R := R) (S := L) (A := A) (y := x) p'
        have hco : ∀ z : TensorProduct R L P,
            (Algebra.TensorProduct.map (AlgHom.id R L) φ) z =
              (LinearMap.baseChange L φ.toLinearMap) z := by
          intro z
          rw [LinearMap.baseChange_eq_lTensor]
          rfl
        calc φL p'
            = (MvPolynomial.aeval (R := L) (fun i => (1 : L) ⊗ₜ[R] x i)) p' := rfl
          _ = (Algebra.TensorProduct.map (AlgHom.id R L) φ) (algE.symm p') := h
          _ = (LinearMap.baseChange L φ.toLinearMap) (algE.symm p') := hco _
      have hz0 : ∀ z : TensorProduct R L (K m), z = 0 := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul k q =>
            let qA : P := ((q : 𝒜 m) : P)
            have hqA_φ : φ qA = 0 := by
              change φ ((q : 𝒜 m) : P) = 0
              exact hφ_eq_zero_of_memK q
            let qL : MvPolynomial (Fin r) L := algE (1 ⊗ₜ[R] qA)
            have hqL_map : qL = MvPolynomial.map (algebraMap R L) qA := by
              simp [qL, algE, MvPolynomial.algebraTensorAlgEquiv_tmul]
            have hqL_hom : qL ∈ MvPolynomial.homogeneousSubmodule (Fin r) L m := by
              rw [hqL_map, MvPolynomial.mem_homogeneousSubmodule]
              have hqA_hom : qA.IsHomogeneous m := (q : 𝒜 m).2
              exact hqA_hom.map (algebraMap R L)
            have hqL_ker : φL qL = 0 := by
              rw [hφL_comp qL]
              have hsymm : algE.symm qL = 1 ⊗ₜ[R] qA := by
                dsimp [qL]
                exact algE.symm_apply_apply _
              rw [hsymm, LinearMap.baseChange_tmul]
              change (1 : L) ⊗ₜ[R] φ qA = 0
              rw [hqA_φ, TensorProduct.tmul_zero]
            have hfibp := hfib pS
            dsimp only at hfibp
            obtain ⟨_, hφL_ker⟩ := hfibp
            let w0 : Fin r → ℕ := (1 : Fin r → ℕ)
            let J := {b : MvPolynomial (Fin r) L //
              b ∈ MvPolynomial.homogeneousSubmodule (Fin r) L 2 ∧ φL b = 0}
            let rJ : J → MvPolynomial (Fin r) L := fun j => (j : MvPolynomial (Fin r) L)
            let eJ : J → ℕ := fun _ => 2
            have hqL_span : qL ∈ Ideal.span (Set.range rJ) := by
              have hqL_span' : qL ∈ Ideal.span
                  {b | b ∈ MvPolynomial.homogeneousSubmodule (Fin r) L 2 ∧ φL b = 0} := by
                rw [← hφL_ker]
                change φL qL = 0
                exact hqL_ker
              have hrange_rJ : Set.range rJ =
                  {b | b ∈ MvPolynomial.homogeneousSubmodule (Fin r) L 2 ∧ φL b = 0} := by
                ext b
                constructor
                · rintro ⟨j, rfl⟩; exact j.2
                · intro hb; exact ⟨⟨b, hb⟩, rfl⟩
              rw [hrange_rJ]; exact hqL_span'
            have hrJ_hom : ∀ j : J, (rJ j).IsWeightedHomogeneous w0 (eJ j) := by
              intro j
              have hj : (rJ j).IsHomogeneous 2 := by
                rw [← MvPolynomial.mem_homogeneousSubmodule]
                exact j.2.1
              exact hj
            obtain ⟨hh, hh_sum, hh_deg⟩ :=
              MvPolynomial.exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
                (w := w0) (r := rJ) (e := eJ) hrJ_hom hqL_span m
            have hqL_hom_w : qL.IsWeightedHomogeneous w0 m := by
              have hq0 : qL.IsHomogeneous m := by
                rw [← MvPolynomial.mem_homogeneousSubmodule]
                exact hqL_hom
              exact hq0
            have hh_sum_eq : hh.sum (fun j q => q * rJ j) = qL := by
              rw [hh_sum]
              exact MvPolynomial.weightedHomogeneousComponent_eq_self hqL_hom_w
            have hh_zero : hh = 0 := by
              apply Finsupp.ext
              intro j
              by_contra hne
              have hne' : hh j ≠ 0 := by simpa using hne
              have hex : ∃ d, (hh j).coeff d ≠ 0 := by
                by_contra hno
                push_neg at hno
                apply hne'
                apply MvPolynomial.ext
                intro d
                simpa using hno d
              obtain ⟨d, hd⟩ := hex
              have hdmem : d ∈ (hh j).support := MvPolynomial.mem_support_iff.mpr hd
              have hdeg := hh_deg j d hdmem
              dsimp [eJ] at hdeg
              omega
            have hqL_zero : qL = 0 := by
              rw [← hh_sum_eq]
              simp [hh_zero]
            have h1qP : (1 : L) ⊗ₜ[R] qA = 0 := by
              have := congrArg algE.symm hqL_zero
              simpa [qL] using this
            have hincl : ((inclKP m).baseChange L) ((1 : L) ⊗ₜ[R] q) =
                (1 : L) ⊗ₜ[R] qA := by
              rw [LinearMap.baseChange_tmul]
              rfl
            have h1qK : (1 : L) ⊗ₜ[R] q = 0 := by
              apply hK_base_inj m L
              rw [hincl, h1qP, map_zero]
            calc k ⊗ₜ[R] q = (k * 1) ⊗ₜ[R] q := by rw [mul_one]
              _ = k • ((1 : L) ⊗ₜ[R] q) := (TensorProduct.smul_tmul' k 1 q).symm
              _ = 0 := by rw [h1qK, smul_zero]
        | add z1 z2 ih1 ih2 => rw [ih1, ih2, add_zero]
      exact ⟨fun x y => (hz0 x).trans (hz0 y).symm⟩
    exact Subsingleton.elim q 0
  let S2set : Set P := {q | q ∈ 𝒜 2 ∧ φ q = 0}
  let I : Ideal P := Ideal.span S2set
  have hI_le_ker : ∀ p ∈ I, φ p = 0 := by
    intro p hp
    have hle : I ≤ RingHom.ker (φ : P →+* A) := by
      rw [Ideal.span_le]
      rintro q ⟨hq2, hφq⟩
      exact hφq
    exact hle hp
  have hker_ge2 : ∀ (m : ℕ) (hm : 2 ≤ m) {q : P},
      q ∈ 𝒜 m → φ q = 0 → q ∈ I := by
    intro m hm q hq hφq
    let qK : K m := ⟨⟨q, hq⟩, hmemK_of_φ_eq_zero hq hφq⟩
    obtain ⟨x, hx⟩ := hsurj_g m hm qK
    have hmapI : ∀ x : TensorProduct R (𝒜 (m - 2)) (K 2),
        (((mulKer m hm x : K m) : 𝒜 m) : P) ∈ I := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
          change (a : P) * ((b : 𝒜 2) : P) ∈ I
          have hbI : ((b : 𝒜 2) : P) ∈ I := by
            apply Ideal.subset_span
            exact ⟨(b : 𝒜 2).2, hφ_eq_zero_of_memK b⟩
          exact Ideal.mul_mem_left I (a : P) hbI
      | add x1 x2 ih1 ih2 =>
          change (((mulKer m hm (x1 + x2) : K m) : 𝒜 m) : P) ∈ I
          rw [map_add]
          exact I.add_mem ih1 ih2
    have hcoeq : (((mulKer m hm x : K m) : 𝒜 m) : P) = q := by
      rw [hx]
    rw [← hcoeq]
    exact hmapI x
  have hker_le_I : RingHom.ker (φ : P →+* A) ≤ I := by
    intro p hp
    have hpφ : φ p = 0 := hp
    let w0 : Fin r → ℕ := (1 : Fin r → ℕ)
    let S := Finset.image (Finsupp.weight w0) p.support
    have hcompI : ∀ d ∈ S, MvPolynomial.weightedHomogeneousComponent w0 d p ∈ I := by
      intro d hd
      let qd := MvPolynomial.weightedHomogeneousComponent w0 d p
      change qd ∈ I
      have hqd_hom : qd ∈ 𝒜 d := by
        change MvPolynomial.weightedHomogeneousComponent w0 d p ∈
          MvPolynomial.homogeneousSubmodule (Fin r) R d
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have h : (MvPolynomial.weightedHomogeneousComponent w0 d p).IsWeightedHomogeneous w0 d := by
          simpa [MvPolynomial.mem_weightedHomogeneousSubmodule] using
            (MvPolynomial.weightedHomogeneousComponent_mem w0 p d)
        exact h
      have hqd_ker : φ qd = 0 := by
        have h := Stacks.MvPolynomial.aeval_weightedHomogeneousComponent_eq_zero
          G x w0 (by simpa [w0] using hx) (by simpa [φ] using hpφ) d
        simpa [qd, φ] using h
      by_cases hd2 : d < 2
      · have hqzero : (⟨qd, hqd_hom⟩ : 𝒜 d) ∈ K d :=
          hmemK_of_φ_eq_zero hqd_hom hqd_ker
        have hk0 : (⟨⟨qd, hqd_hom⟩, hqzero⟩ : K d) = 0 := hK_small d hd2 _
        have hzero : qd = 0 := by
          have := congrArg (fun z : K d => ((z : 𝒜 d) : P)) hk0
          simpa [qd] using this
        rw [hzero]
        exact I.zero_mem
      · have hdge : 2 ≤ d := by omega
        exact hker_ge2 d hdge hqd_hom hqd_ker
    rw [← Stacks.MvPolynomial.sum_weightedHomogeneousComponent_support w0 p]
    exact Submodule.sum_mem I (fun d hd => hcompI d hd)
  have hker_eq : RingHom.ker (φ : P →+* A) = I := by
    apply le_antisymm hker_le_I
    intro p hp
    show φ p = 0
    exact hI_le_ker p hp
  haveI : Module.Finite R (K 2) := hfinK 2
  obtain ⟨n, g, hgspan⟩ := Module.Finite.exists_fin (R := R) (M := K 2)
  let genP : Fin n → P := fun i => ((g i : 𝒜 2) : P)
  have hgen_subset : Ideal.span (Set.range genP) ≤ I := by
    rw [Ideal.span_le]
    rintro p ⟨i, rfl⟩
    apply Ideal.subset_span
    exact ⟨(g i : 𝒜 2).2, hφ_eq_zero_of_memK (g i)⟩
  have hI_subset : I ≤ Ideal.span (Set.range genP) := by
    rw [Ideal.span_le]
    rintro q ⟨hq2, hφq⟩
    let qK : K 2 := ⟨⟨q, hq2⟩, hmemK_of_φ_eq_zero hq2 hφq⟩
    have hmem_span : qK ∈ Submodule.span R (Set.range g) := by
      rw [hgspan]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R (v := g)).mp hmem_span
    refine (Ideal.mem_span_range_iff_exists_fun (R := P) (v := genP)).mpr ?_
    refine ⟨fun i => algebraMap R P (c i), ?_⟩
    have h := congrArg (fun z : K 2 => ((z : 𝒜 2) : P)) hc
    have h' : ∑ i, (((c i • g i : K 2) : 𝒜 2) : P) = q := by
      simpa using h
    have hsimp : ∑ i, algebraMap R P (c i) * genP i =
        ∑ i, (((c i • g i : K 2) : 𝒜 2) : P) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [genP, Algebra.smul_def]
    rw [hsimp, h']
  have hI_eq_gen : I = Ideal.span (Set.range genP) :=
    le_antisymm hI_subset hgen_subset
  have hI_fg : I.FG := by
    refine ⟨Finset.univ.image genP, ?_⟩
    rw [hI_eq_gen]
    congr 1
    ext p
    simp [Finset.mem_image, Set.mem_range]
  refine ⟨?_, ?_, ?_⟩
  · simpa [φ] using hsurj_φ
  · change RingHom.ker (φ : P →+* A) = I
    exact hker_eq
  · change (RingHom.ker (φ : P →+* A)).FG
    rw [hker_eq]
    exact hI_fg


end HodgeAtoms.Stack
