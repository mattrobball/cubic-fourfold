module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.FiniteSupport.Basic

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped DirectSum

/-- The coefficient of the product of two Laurent polynomials over `ℂ[z]` is the
convolution over the `a`-exponent and the `z`-degree antidiagonal. -/
theorem laurentPolynomial_coeff_mul
    (f g : LaurentPolynomial (Polynomial ℂ)) (j : ℕ) (k : ℤ) :
    (Function.support (fun a : ℤ => ∑ q ∈ Finset.antidiagonal j,
      (f.coeff a).coeff q.1 * (g.coeff (k - a)).coeff q.2)).Finite ∧
    ((f * g).coeff k).coeff j =
      ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal j,
        (f.coeff a).coeff q.1 * (g.coeff (k - a)).coeff q.2 := by
  classical
  let F : ℤ → ℂ := fun a => ∑ q ∈ Finset.antidiagonal j,
      (f.coeff a).coeff q.1 * (g.coeff (k - a)).coeff q.2
  have hsupp : Function.support F ⊆ ↑f.coeff.support := by
    intro a ha
    simp only [Function.mem_support, F] at ha
    by_contra hnot
    have hfa : f.coeff a = 0 := by
      by_contra hne
      exact hnot (Finsupp.mem_support_iff.mpr hne)
    exact ha (by simp [hfa])
  have hfin : (Function.support F).Finite :=
    (Finset.finite_toSet f.coeff.support).subset hsupp
  refine ⟨by simpa [F] using hfin, ?_⟩
  rw [show (fun a : ℤ => ∑ q ∈ Finset.antidiagonal j,
      (f.coeff a).coeff q.1 * (g.coeff (k - a)).coeff q.2) = F from rfl]
  rw [finsum_eq_sum_of_support_subset F hsupp]
  have hsum : ((f * g).coeff k).coeff j =
      ∑ a ∈ f.coeff.support, ∑ q ∈ Finset.antidiagonal j,
        (f.coeff a).coeff q.1 * (g.coeff (k - a)).coeff q.2 := by
    rw [AddMonoidAlgebra.coeff_mul_apply_left]
    change (Polynomial.lcoeff ℂ j) (f.coeff.sum fun a r => r * g.coeff (-a + k)) = _
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    change (f.coeff a * g.coeff (-a + k)).coeff j = _
    rw [Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [show -a + k = k - a by exact neg_add_eq_sub a k]
  rw [hsum]

variable {degA : ℤ} {K0 : Type} [CommRing K0] [Algebra ℂ K0]
  {G : ℤ → Submodule ℂ K0}

set_option cleanup.letToHave false in
/-- On homogeneous elements of a graded Laurent completion, the coefficient of a product
is the convolution of the coefficients of the factors. -/
theorem laurentCoefficient_mul_homogeneous
    (p : LaurentCompletionPresentation ℂ 2 degA K0 G)
    (u v : ℤ) (x : G u) (y : G v) (j : ℕ) (k : ℤ) :
    (Function.support (fun a : ℤ => ∑ q ∈ Finset.antidiagonal j,
      LaurentCompletionPresentation.coefficient p q.1 a (x : K0) *
        LaurentCompletionPresentation.coefficient p q.2 (k - a) (y : K0))).Finite ∧
    LaurentCompletionPresentation.coefficient p j k ((x : K0) * (y : K0)) =
      ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal j,
        LaurentCompletionPresentation.coefficient p q.1 a (x : K0) *
          LaurentCompletionPresentation.coefficient p q.2 (k - a) (y : K0) := by
  classical
  let coeff : ℕ → ℤ → K0 →ₗ[ℂ] ℂ := LaurentCompletionPresentation.coefficient p
  let GL : ℤ → Submodule ℂ (LaurentPolynomial (Polynomial ℂ)) := fun w =>
    { carrier := {f | ∀ (k : ℤ) (j : ℕ), (f.coeff k).coeff j ≠ 0 →
          (j : ℤ) * 2 + k * degA = w}
      add_mem' := fun {f g} hf hg k j hne => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hne
        by_cases h1 : (f.coeff k).coeff j = 0
        · rw [h1, zero_add] at hne; exact hg k j hne
        · exact hf k j h1
      zero_mem' := fun k j hne => by simp at hne
      smul_mem' := fun r {f} hf k j hne => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
          AddMonoidAlgebra.coeff_smul_apply] at hne
        exact hf k j (fun h0 => hne (by rw [h0, smul_zero])) }
  let IL : ℕ → Submodule ℂ (LaurentPolynomial (Polynomial ℂ)) := fun n =>
    { carrier := {f | ∀ k : ℤ, k < (n : ℤ) → f.coeff k = 0}
      add_mem' := fun {f g} hf hg k hk => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf k hk, hg k hk, add_zero]
      zero_mem' := fun k _ => by simp
      smul_mem' := fun r {f} hf k hk => by
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, hf k hk, smul_zero] }
  let KL : ∀ w : ℤ, ℕ → Submodule ℂ (GL w) := fun w n => (IL n).comap (GL w).subtype
  have hKL : ∀ w : ℤ, Antitone (KL w) := by
    intro w a b hab z hz
    exact fun k hk => hz k (lt_of_lt_of_le hk (by exact_mod_cast hab))
  have hbound : ∀ f : LaurentPolynomial (Polynomial ℂ),
      ∃ m : ℕ, ∀ k : ℤ, k < -(m : ℤ) → f.coeff k = 0 := by
    intro f
    refine ⟨∑ k ∈ f.coeff.support, k.natAbs, fun k hk => ?_⟩
    by_contra hne
    have hkmem : k ∈ f.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hle : k.natAbs ≤ ∑ k' ∈ f.coeff.support, k'.natAbs :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) hkmem
    have hnn : (0 : ℤ) ≤ ((∑ k' ∈ f.coeff.support, k'.natAbs : ℕ) : ℤ) :=
      Nat.cast_nonneg _
    have hcast : (k.natAbs : ℤ) ≤ ((∑ k' ∈ f.coeff.support, k'.natAbs : ℕ) : ℤ) := by
      exact_mod_cast hle
    have hkneg : k < 0 := by omega
    have hnat : (k.natAbs : ℤ) = -k := by omega
    omega
  have hGL_mul : ∀ {u v : ℤ} {f g : LaurentPolynomial (Polynomial ℂ)},
      f ∈ GL u → g ∈ GL v → f * g ∈ GL (u + v) := by
    intro u v f g hf hg k j hne
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hne
    change (Polynomial.lcoeff ℂ j) (∑ m₁ ∈ f.coeff.support,
      g.coeff.sum fun m₂ r₂ => if m₁ + m₂ = k then f.coeff m₁ * r₂ else 0) ≠ 0 at hne
    rw [map_sum] at hne
    obtain ⟨k1, hk1, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Finsupp.sum, map_sum] at hne1
    obtain ⟨k2, hk2, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
    change (if k1 + k2 = k then f.coeff k1 * g.coeff k2 else 0).coeff j ≠ 0 at hne2
    split_ifs at hne2 with hk12
    · rw [Polynomial.coeff_mul] at hne2
      obtain ⟨⟨j1, j2⟩, hj12, hne3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne2
      have hj1 : (f.coeff k1).coeff j1 ≠ 0 := left_ne_zero_of_mul hne3
      have hj2 : (g.coeff k2).coeff j2 ≠ 0 := right_ne_zero_of_mul hne3
      have hd1 := hf k1 j1 hj1
      have hd2 := hg k2 j2 hj2
      have hj_eq : j1 + j2 = j := Finset.mem_antidiagonal.mp hj12
      rw [← hk12, ← hj_eq]
      push_cast
      linarith
    · exact absurd rfl hne2
  by_cases hw : (j : ℤ) * 2 + k * degA = u + v
  · let n := k.toNat + 1
    let Ju : ℕ → Submodule ℂ (GL u) := KL u
    let hJu : Antitone Ju := hKL u
    let Jv : ℕ → Submodule ℂ (GL v) := KL v
    let hJv : Antitone Jv := hKL v
    let towerU : TauCeti.ModuleTower ℂ :=
      @TauCeti.ModuleTower.quotients ℂ _ (GL u) _ _ Ju hJu
    let towerV : TauCeti.ModuleTower ℂ :=
      @TauCeti.ModuleTower.quotients ℂ _ (GL v) _ _ Jv hJv
    let piU : ∀ n : ℕ, GL u →ₗ[ℂ] towerU.obj (Opposite.op n) :=
      fun n => @TauCeti.ModuleTower.quotientsπ ℂ _ (GL u) _ _ Ju hJu n
    let piV : ∀ n : ℕ, GL v →ₗ[ℂ] towerV.obj (Opposite.op n) :=
      fun n => @TauCeti.ModuleTower.quotientsπ ℂ _ (GL v) _ _ Jv hJv n
    have piU_surj : ∀ n : ℕ, Function.Surjective (piU n) :=
      fun n => @TauCeti.ModuleTower.quotientsπ_surjective ℂ _ (GL u) _ _ Ju hJu n
    have piV_surj : ∀ n : ℕ, Function.Surjective (piV n) :=
      fun n => @TauCeti.ModuleTower.quotientsπ_surjective ℂ _ (GL v) _ _ Jv hJv n
    let cx : ↥(towerU.lim) := (p.degreeEquiv u).symm x
    let cy : ↥(towerV.lim) := (p.degreeEquiv v).symm y
    obtain ⟨a1, ha1⟩ := piU_surj n
      (towerU.limπ n cx)
    obtain ⟨b1, hb1⟩ := piV_surj n
      (towerV.limπ n cy)
    obtain ⟨m1, hm1⟩ := hbound a1.1
    obtain ⟨m2, hm2⟩ := hbound b1.1
    let N := n + m1 + m2
    obtain ⟨a2, ha2⟩ := piU_surj N
      (towerU.limπ N cx)
    obtain ⟨b2, hb2⟩ := piV_surj N
      (towerV.limπ N cy)
    have ha2_nm2 : piU (n + m2) a2 =
        towerU.limπ (n + m2) cx :=
      TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (by dsimp [N]; omega) ha2
    have hb2_nm1 : piV (n + m1) b2 =
        towerV.limπ (n + m1) cy :=
      TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (by dsimp [N]; omega) hb2
    have ha2_n : piU n a2 =
        towerU.limπ n cx :=
      TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (by dsimp [N]; omega) ha2
    have hb2_n : piV n b2 =
        towerV.limπ n cy :=
      TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (by dsimp [N]; omega) hb2
    have hbound_a2 : ∀ k' : ℤ, k' < -(m1 : ℤ) → a2.1.coeff k' = 0 := by
      intro k' hk'
      have hk'n : k' < (n : ℤ) := by
        have hnn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
        have hm1nn : (0 : ℤ) ≤ (m1 : ℤ) := Nat.cast_nonneg m1
        omega
      have hmem : a2 - a1 ∈ KL u n := by
        have hmemJu : a2 - a1 ∈ Ju n :=
          (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff
            (J := Ju) (hJ := hJu) (n := n) (x := a2) (y := a1)).mp (by
              simpa only [piU] using ha2_n.trans ha1.symm)
        simpa only [Ju] using hmemJu
      have hdiff : ((a2 - a1 : GL u).1.coeff k') = 0 := hmem k' hk'n
      have hsub : ((a2 - a1 : GL u).1) = a2.1 - a1.1 := rfl
      rw [hsub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hdiff
      rw [hm1 k' hk'] at hdiff
      simpa using hdiff
    have hbound_b2 : ∀ k' : ℤ, k' < -(m2 : ℤ) → b2.1.coeff k' = 0 := by
      intro k' hk'
      have hk'n : k' < (n : ℤ) := by
        have hnn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
        have hm2nn : (0 : ℤ) ≤ (m2 : ℤ) := Nat.cast_nonneg m2
        omega
      have hmem : b2 - b1 ∈ KL v n := by
        have hmemJv : b2 - b1 ∈ Jv n :=
          (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff
            (J := Jv) (hJ := hJv) (n := n) (x := b2) (y := b1)).mp (by
              simpa only [piV] using hb2_n.trans hb1.symm)
        simpa only [Jv] using hmemJv
      have hdiff : ((b2 - b1 : GL v).1.coeff k') = 0 := hmem k' hk'n
      have hsub : ((b2 - b1 : GL v).1) = b2.1 - b1.1 := rfl
      rw [hsub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hdiff
      rw [hm2 k' hk'] at hdiff
      simpa using hdiff
    have hprod_mem : (x : K0) * (y : K0) ∈ G (u + v) := p.mul_mem u v x y
    have hcx : (p.degreeEquiv u cx : K0) = (x : K0) :=
      congrArg Subtype.val (LinearEquiv.apply_symm_apply (p.degreeEquiv u) x)
    have hcy : (p.degreeEquiv v cy : K0) = (y : K0) :=
      congrArg Subtype.val (LinearEquiv.apply_symm_apply (p.degreeEquiv v) y)
    have coeff_x_N : ∀ (q : ℕ) (t : ℤ), t < (N : ℤ) →
        coeff q t (x : K0) = (a2.1.coeff t).coeff q := by
      intro q t ht
      let M := max N (t.toNat + 1)
      obtain ⟨a', ha'⟩ := piU_surj M
        (towerU.limπ M cx)
      have hrepN : piU N a' =
          towerU.limπ N cx :=
        TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (le_max_left _ _) ha'
      have hmem : a' - a2 ∈ KL u N := by
        have hmemJu : a' - a2 ∈ Ju N :=
          (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff
            (J := Ju) (hJ := hJu) (n := N) (x := a') (y := a2)).mp (by
              simpa only [piU] using hrepN.trans ha2.symm)
        simpa only [Ju] using hmemJu
      have hval : a'.1.coeff t = a2.1.coeff t := by
        have hdiff : ((a' - a2 : GL u).1.coeff t) = 0 := hmem t ht
        have hsub : ((a' - a2 : GL u).1) = a'.1 - a2.1 := rfl
        rw [hsub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hdiff
        exact sub_eq_zero.mp hdiff
      by_cases hwt : u = (q : ℤ) * 2 + t * degA
      · subst u
        have hrep_t : cx.1 (t.toNat + 1) =
            piU (t.toNat + 1) a' := by
          rw [← TauCeti.ModuleTower.limπ_apply]
          exact (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le
            (le_max_right N (t.toNat + 1)) ha').symm
        have hcoeff := p.coefficient_eq q t cx a' hrep_t
        rw [hcx, hval] at hcoeff
        exact hcoeff
      · have hcoeffx : coeff q t (x : K0) = 0 := by
          have h := p.coefficient_eq_zero q t u cx hwt
          rw [hcx] at h
          exact h
        have hcoeffa : (a2.1.coeff t).coeff q = 0 := by
          by_contra hne
          exact hwt (a2.2 t q hne).symm
        rw [hcoeffx, hcoeffa]
    have coeff_y_N : ∀ (q : ℕ) (t : ℤ), t < (N : ℤ) →
        coeff q t (y : K0) = (b2.1.coeff t).coeff q := by
      intro q t ht
      let M := max N (t.toNat + 1)
      obtain ⟨a', ha'⟩ := piV_surj M
        (towerV.limπ M cy)
      have hrepN : piV N a' =
          towerV.limπ N cy :=
        TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le (le_max_left _ _) ha'
      have hmem : a' - b2 ∈ KL v N := by
        have hmemJv : a' - b2 ∈ Jv N :=
          (TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff
            (J := Jv) (hJ := hJv) (n := N) (x := a') (y := b2)).mp (by
              simpa only [piV] using hrepN.trans hb2.symm)
        simpa only [Jv] using hmemJv
      have hval : a'.1.coeff t = b2.1.coeff t := by
        have hdiff : ((a' - b2 : GL v).1.coeff t) = 0 := hmem t ht
        have hsub : ((a' - b2 : GL v).1) = a'.1 - b2.1 := rfl
        rw [hsub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hdiff
        exact sub_eq_zero.mp hdiff
      by_cases hwt : v = (q : ℤ) * 2 + t * degA
      · subst v
        have hrep_t : cy.1 (t.toNat + 1) =
            piV (t.toNat + 1) a' := by
          rw [← TauCeti.ModuleTower.limπ_apply]
          exact (TauCeti.ModuleTower.quotientsπ_eq_limπ_of_le
            (le_max_right N (t.toNat + 1)) ha').symm
        have hcoeff := p.coefficient_eq q t cy a' hrep_t
        rw [hcy, hval] at hcoeff
        exact hcoeff
      · have hcoeffy : coeff q t (y : K0) = 0 := by
          have h := p.coefficient_eq_zero q t v cy hwt
          rw [hcy] at h
          exact h
        have hcoeffa : (b2.1.coeff t).coeff q = 0 := by
          by_contra hne
          exact hwt (b2.2 t q hne).symm
        rw [hcoeffy, hcoeffa]
    have hxy : (p.degreeEquiv u cx : K0) * (p.degreeEquiv v cy : K0) ∈ G (u + v) := by
      rw [hcx, hcy]
      exact hprod_mem
    have hab : a2.1 * b2.1 ∈ GL (u + v) := hGL_mul a2.2 b2.2
    have hrep_a2 : cx.1 (n + m2) = piU (n + m2) a2 := by
      rw [← TauCeti.ModuleTower.limπ_apply]
      exact ha2_nm2.symm
    have hrep_b2 : cy.1 (n + m1) = piV (n + m1) b2 := by
      rw [← TauCeti.ModuleTower.limπ_apply]
      exact hb2_nm1.symm
    have htrunc := p.product_truncation u v cx cy n m1 m2 a2 b2 hab hxy
      hbound_a2 hbound_b2 hrep_a2 hrep_b2
    have hcoeff_prod : coeff j k ((x : K0) * (y : K0)) =
        ((a2.1 * b2.1).coeff k).coeff j := by
      have key : ∀ (s : ℤ) (hs : s = u + v)
          (hp : (p.degreeEquiv u cx : K0) * (p.degreeEquiv v cy : K0) ∈ G s)
          (hq : a2.1 * b2.1 ∈ GL s),
          ((p.degreeEquiv s).symm ⟨(p.degreeEquiv u cx : K0) * (p.degreeEquiv v cy : K0), hp⟩).1 n =
            @TauCeti.ModuleTower.quotientsπ ℂ _ (GL s) _ _ (KL s) (hKL s) n
              ⟨a2.1 * b2.1, hq⟩ := by
        intro s hs hp hq
        subst hs
        exact htrunc
      have htrunc_s := key _ hw (hw.symm ▸ hxy) (hw.symm ▸ hab)
      have h := p.coefficient_eq j k
        ((p.degreeEquiv _).symm
          ⟨(p.degreeEquiv u cx : K0) * (p.degreeEquiv v cy : K0), hw.symm ▸ hxy⟩)
        ⟨a2.1 * b2.1, hw.symm ▸ hab⟩ htrunc_s
      rw [LinearEquiv.apply_symm_apply] at h
      simpa only [hcx, hcy] using h
    let Fx : ℤ → ℂ := fun a => ∑ q ∈ Finset.antidiagonal j,
      coeff q.1 a (x : K0) * coeff q.2 (k - a) (y : K0)
    let Fp : ℤ → ℂ := fun a => ∑ q ∈ Finset.antidiagonal j,
      (a2.1.coeff a).coeff q.1 * (b2.1.coeff (k - a)).coeff q.2
    change (Function.support Fx).Finite ∧
      coeff j k ((x : K0) * (y : K0)) = ∑ᶠ a : ℤ, Fx a
    have hk_lt_n : k < ((n : ℕ) : ℤ) := by
      dsimp [n]
      have hk_le : k ≤ (k.toNat : ℤ) := by
        rw [Int.toNat_eq_max]
        exact le_max_left k 0
      omega
    have hNint : (N : ℤ) = (n : ℤ) + (m1 : ℤ) + (m2 : ℤ) := by
      simp [N]
    have hfun : Fx = Fp := by
      funext t
      by_cases ht : t < (N : ℤ)
      · by_cases hkt : k - t < (N : ℤ)
        · have hxcoeff : ∀ q : ℕ, coeff q t (x : K0) =
              (a2.1.coeff t).coeff q :=
            fun q => coeff_x_N q t ht
          have hycoeff : ∀ q : ℕ, coeff q (k - t) (y : K0) =
              (b2.1.coeff (k - t)).coeff q :=
            fun q => coeff_y_N q (k - t) hkt
          dsimp only [Fx, Fp]
          apply Finset.sum_congr rfl
          intro q hq
          rw [hxcoeff q.1, hycoeff q.2]
        · have htlt : t < -(m1 : ℤ) := by
            have hNle : (N : ℤ) ≤ k - t := le_of_not_gt hkt
            have hm2nn : (0 : ℤ) ≤ (m2 : ℤ) := Nat.cast_nonneg m2
            omega
          have hxzero : ∀ q : ℕ, coeff q t (x : K0) = 0 := by
            intro q
            rw [coeff_x_N q t ht]
            rw [hbound_a2 t htlt, Polynomial.coeff_zero]
          have hpolyzero : ∀ q : ℕ, (a2.1.coeff t).coeff q = 0 := by
            intro q
            rw [hbound_a2 t htlt, Polynomial.coeff_zero]
          dsimp only [Fx, Fp]
          rw [Finset.sum_eq_zero (fun q hq => by rw [hxzero q.1, zero_mul]),
            Finset.sum_eq_zero (fun q hq => by rw [hpolyzero q.1, zero_mul])]
      · have hts : k - t < -(m2 : ℤ) := by
          have htN : (N : ℤ) ≤ t := le_of_not_gt ht
          have hm1nn : (0 : ℤ) ≤ (m1 : ℤ) := Nat.cast_nonneg m1
          omega
        have htsN : k - t < (N : ℤ) := by
          have hm2nn : (0 : ℤ) ≤ (m2 : ℤ) := Nat.cast_nonneg m2
          have hNnn : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
          omega
        have hyzero : ∀ q : ℕ, coeff q (k - t) (y : K0) = 0 := by
          intro q
          rw [coeff_y_N q (k - t) htsN]
          rw [hbound_b2 (k - t) hts, Polynomial.coeff_zero]
        have hpolyzero : ∀ q : ℕ, (b2.1.coeff (k - t)).coeff q = 0 := by
          intro q
          rw [hbound_b2 (k - t) hts, Polynomial.coeff_zero]
        dsimp only [Fx, Fp]
        rw [Finset.sum_eq_zero (fun q hq => by rw [hyzero q.2, mul_zero]),
          Finset.sum_eq_zero (fun q hq => by rw [hpolyzero q.2, mul_zero])]
    have hpoly := laurentPolynomial_coeff_mul a2.1 b2.1 j k
    have hsupp : (Function.support Fx).Finite := by
      rw [hfun]
      exact hpoly.1
    refine ⟨hsupp, ?_⟩
    have hfinsum_eq : (∑ᶠ a : ℤ, Fx a) = ∑ᶠ a : ℤ, Fp a := by rw [hfun]
    rw [hcoeff_prod, hpoly.2, hfinsum_eq]
  · have hdeg : u + v ≠ (j : ℤ) * 2 + k * degA := fun h => hw h.symm
    have hL : coeff j k ((x : K0) * (y : K0)) = 0 := by
      have hprod_mem : (x : K0) * (y : K0) ∈ G (u + v) := p.mul_mem u v x y
      have h := p.coefficient_eq_zero j k (u + v)
        ((p.degreeEquiv (u + v)).symm ⟨(x : K0) * (y : K0), hprod_mem⟩) hdeg
      rwa [LinearEquiv.apply_symm_apply] at h
    have hzero : ∀ a : ℤ, (∑ q ∈ Finset.antidiagonal j,
        coeff q.1 a (x : K0) * coeff q.2 (k - a) (y : K0)) = 0 := by
      intro a
      apply Finset.sum_eq_zero
      intro q hq
      have hqsum : q.1 + q.2 = j := Finset.mem_antidiagonal.mp hq
      by_cases hx0 : coeff q.1 a (x : K0) = 0
      · rw [hx0, zero_mul]
      · by_cases hy0 : coeff q.2 (k - a) (y : K0) = 0
        · rw [hy0, mul_zero]
        · exfalso
          have hux : u = (q.1 : ℤ) * 2 + a * degA := by
            by_contra hne
            exact hx0 (by
              have h := p.coefficient_eq_zero q.1 a u ((p.degreeEquiv u).symm x) hne
              rwa [LinearEquiv.apply_symm_apply] at h)
          have hvy : v = (q.2 : ℤ) * 2 + (k - a) * degA := by
            by_contra hne
            exact hy0 (by
              have h := p.coefficient_eq_zero q.2 (k - a) v ((p.degreeEquiv v).symm y) hne
              rwa [LinearEquiv.apply_symm_apply] at h)
          apply hdeg
          have hqj : ((q.1 : ℤ) + (q.2 : ℤ)) = (j : ℤ) := by exact_mod_cast hqsum
          calc
            u + v = ((q.1 : ℤ) * 2 + a * degA) +
                ((q.2 : ℤ) * 2 + (k - a) * degA) := by rw [hux, hvy]
            _ = ((q.1 : ℤ) + (q.2 : ℤ)) * 2 + k * degA := by ring
            _ = (j : ℤ) * 2 + k * degA := by rw [hqj]
    have hsupp0 : Function.support (fun a : ℤ => ∑ q ∈ Finset.antidiagonal j,
        coeff q.1 a (x : K0) * coeff q.2 (k - a) (y : K0)) = ∅ := by
      ext a
      simp [hzero a]
    refine ⟨by rw [hsupp0]; exact Set.finite_empty, ?_⟩
    rw [hL]
    have hzero_fun : (fun a : ℤ => ∑ q ∈ Finset.antidiagonal j,
        coeff q.1 a (x : K0) * coeff q.2 (k - a) (y : K0)) = fun _ => 0 :=
      funext hzero
    rw [hzero_fun]
    simp

/-- The product law for the coefficients of the graded Laurent completion. -/
theorem laurentCoefficient_mul (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (x y : laur.1) (j : ℕ) (k : ℤ),
      (Function.support (fun a : ℤ => ∑ q ∈ Finset.antidiagonal j,
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 q.1 a x *
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 q.2 (k - a) y)).Finite ∧
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (x * y) =
        ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal j,
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 q.1 a x *
            LaurentCompletionPresentation.coefficient laur.2.2.2.2 q.2 (k - a) y := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro x y j k
  let G := laur.2.2.2.1
  let p := laur.2.2.2.2
  let coeff : ℕ → ℤ → laur.1 →ₗ[ℂ] ℂ := LaurentCompletionPresentation.coefficient p
  change (Function.support (fun a : ℤ => ∑ q ∈ Finset.antidiagonal j,
      coeff q.1 a x * coeff q.2 (k - a) y)).Finite ∧
    coeff j k (x * y) =
      ∑ᶠ a : ℤ, ∑ q ∈ Finset.antidiagonal j,
        coeff q.1 a x * coeff q.2 (k - a) y
  obtain ⟨cx, hx⟩ := p.isInternal.2 x
  obtain ⟨cy, hy⟩ := p.isInternal.2 y
  have hxsum0 : (DirectSum.coeAddMonoidHom G cx : laur.1) =
      ∑ u ∈ cx.support, (cx u : laur.1) := by
    calc
      (DirectSum.coeAddMonoidHom G cx : laur.1)
        = DirectSum.coeAddMonoidHom G
            (∑ u ∈ cx.support, DirectSum.of (fun w => ↥(G w)) u (cx u)) := by
          rw [DirectSum.sum_support_of cx]
      _ = ∑ u ∈ cx.support, (cx u : laur.1) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro u hu
          exact DirectSum.coeAddMonoidHom_of G u (cx u)
  have hysum0 : (DirectSum.coeAddMonoidHom G cy : laur.1) =
      ∑ v ∈ cy.support, (cy v : laur.1) := by
    calc
      (DirectSum.coeAddMonoidHom G cy : laur.1)
        = DirectSum.coeAddMonoidHom G
            (∑ v ∈ cy.support, DirectSum.of (fun w => ↥(G w)) v (cy v)) := by
          rw [DirectSum.sum_support_of cy]
      _ = ∑ v ∈ cy.support, (cy v : laur.1) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro v hv
          exact DirectSum.coeAddMonoidHom_of G v (cy v)
  have hxsum : x = ∑ u ∈ cx.support, (cx u : laur.1) := hx.symm.trans hxsum0
  have hysum : y = ∑ v ∈ cy.support, (cy v : laur.1) := hy.symm.trans hysum0
  let Fhom : ℤ → ℤ → ℤ → ℂ := fun u v a =>
    ∑ q ∈ Finset.antidiagonal j,
      coeff q.1 a (cx u : laur.1) *
        coeff q.2 (k - a) (cy v : laur.1)
  let Fxy : ℤ → ℂ := fun a =>
    ∑ q ∈ Finset.antidiagonal j,
      coeff q.1 a x * coeff q.2 (k - a) y
  have hhom_fin : ∀ u v : ℤ, (Function.support (Fhom u v)).Finite := by
    intro u v
    exact (laurentCoefficient_mul_homogeneous p u v (cx u) (cy v) j k).1
  have hhom_eq : ∀ u v : ℤ,
      coeff j k ((cx u : laur.1) * (cy v : laur.1)) =
        ∑ᶠ a : ℤ, Fhom u v a := by
    intro u v
    exact (laurentCoefficient_mul_homogeneous p u v (cx u) (cy v) j k).2
  have hfun_sum : ∀ a : ℤ, Fxy a =
      ∑ u ∈ cx.support, ∑ v ∈ cy.support, Fhom u v a := by
    intro a
    have hxcoeff : ∀ q : ℕ, coeff q a x =
        ∑ u ∈ cx.support, coeff q a (cx u : laur.1) := by
      intro q
      rw [hxsum, map_sum]
    have hycoeff : ∀ q : ℕ, coeff q (k - a) y =
        ∑ v ∈ cy.support, coeff q (k - a) (cy v : laur.1) := by
      intro q
      rw [hysum, map_sum]
    dsimp only [Fxy, Fhom]
    calc
      ∑ q ∈ Finset.antidiagonal j,
          coeff q.1 a x * coeff q.2 (k - a) y
        = ∑ q ∈ Finset.antidiagonal j,
            (∑ u ∈ cx.support, coeff q.1 a (cx u : laur.1)) *
            (∑ v ∈ cy.support, coeff q.2 (k - a) (cy v : laur.1)) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [hxcoeff q.1, hycoeff q.2]
      _ = ∑ q ∈ Finset.antidiagonal j, ∑ u ∈ cx.support, ∑ v ∈ cy.support,
            coeff q.1 a (cx u : laur.1) *
              coeff q.2 (k - a) (cy v : laur.1) := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro u hu
          rw [Finset.mul_sum]
      _ = ∑ u ∈ cx.support, ∑ q ∈ Finset.antidiagonal j,
            ∑ v ∈ cy.support,
              coeff q.1 a (cx u : laur.1) *
                coeff q.2 (k - a) (cy v : laur.1) := Finset.sum_comm
      _ = ∑ u ∈ cx.support, ∑ v ∈ cy.support, ∑ q ∈ Finset.antidiagonal j,
              coeff q.1 a (cx u : laur.1) *
                coeff q.2 (k - a) (cy v : laur.1) := by
          apply Finset.sum_congr rfl
          intro u hu
          exact Finset.sum_comm
  have hFxy_fin : Function.HasFiniteSupport Fxy := by
    have hfun_eq : Fxy = fun a : ℤ =>
        ∑ u ∈ cx.support, ∑ v ∈ cy.support, Fhom u v a := funext hfun_sum
    rw [hfun_eq]
    apply Function.HasFiniteSupport.sum
    intro u
    apply Function.HasFiniteSupport.sum
    intro v
    exact hhom_fin u v
  have hFxy_supp : (Function.support Fxy).Finite := hFxy_fin
  have finsum_finset_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → ℤ → ℂ),
      (∀ i, Function.HasFiniteSupport (f i)) →
      (∑ᶠ a : ℤ, ∑ i ∈ s, f i a) = ∑ i ∈ s, ∑ᶠ a : ℤ, f i a := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        have hsum_s : Function.HasFiniteSupport (fun a : ℤ => ∑ j ∈ s, f j a) :=
          Function.HasFiniteSupport.sum (fun j => hf j) s
        calc
          ∑ᶠ a : ℤ, ∑ j ∈ insert i s, f j a
            = ∑ᶠ a : ℤ, (f i a + ∑ j ∈ s, f j a) := by
                simp only [Finset.sum_insert hi]
          _ = (∑ᶠ a : ℤ, f i a) + ∑ᶠ a : ℤ, ∑ j ∈ s, f j a :=
                finsum_add_distrib (hf i) hsum_s
          _ = (∑ᶠ a : ℤ, f i a) + ∑ j ∈ s, ∑ᶠ a : ℤ, f j a := by rw [ih]
          _ = ∑ j ∈ insert i s, ∑ᶠ a : ℤ, f j a := by rw [Finset.sum_insert hi]
  have hfinsum_sum : (∑ᶠ a : ℤ, Fxy a) =
      ∑ u ∈ cx.support, ∑ v ∈ cy.support, ∑ᶠ a : ℤ, Fhom u v a := by
    calc
      ∑ᶠ a : ℤ, Fxy a
        = ∑ᶠ a : ℤ, ∑ u ∈ cx.support, ∑ v ∈ cy.support, Fhom u v a := by
            apply congrArg (fun g : ℤ → ℂ => ∑ᶠ a : ℤ, g a)
            exact funext hfun_sum
      _ = ∑ u ∈ cx.support, ∑ᶠ a : ℤ, ∑ v ∈ cy.support, Fhom u v a :=
            finsum_finset_sum cx.support (fun u a => ∑ v ∈ cy.support, Fhom u v a)
              (fun u => Function.HasFiniteSupport.sum (fun v => hhom_fin u v) cy.support)
      _ = ∑ u ∈ cx.support, ∑ v ∈ cy.support, ∑ᶠ a : ℤ, Fhom u v a := by
            apply Finset.sum_congr rfl
            intro u hu
            exact finsum_finset_sum cy.support (fun v a => Fhom u v a) (fun v => hhom_fin u v)
  have hfinsum_coeff : (∑ᶠ a : ℤ, Fxy a) =
      ∑ u ∈ cx.support, ∑ v ∈ cy.support,
        coeff j k ((cx u : laur.1) * (cy v : laur.1)) := by
    rw [hfinsum_sum]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    exact (hhom_eq u v).symm
  have hcoeff_decomp : coeff j k (x * y) =
      ∑ u ∈ cx.support, ∑ v ∈ cy.support,
        coeff j k ((cx u : laur.1) * (cy v : laur.1)) := by
    rw [hxsum, hysum]
    calc
      coeff j k ((∑ u ∈ cx.support, (cx u : laur.1)) *
          (∑ v ∈ cy.support, (cy v : laur.1)))
        = coeff j k (∑ u ∈ cx.support, ∑ v ∈ cy.support,
            (cx u : laur.1) * (cy v : laur.1)) := by
          have hmul : (∑ u ∈ cx.support, (cx u : laur.1)) *
              (∑ v ∈ cy.support, (cy v : laur.1)) =
              ∑ u ∈ cx.support, ∑ v ∈ cy.support,
                (cx u : laur.1) * (cy v : laur.1) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro u hu
            rw [Finset.mul_sum]
          rw [hmul]
      _ = ∑ u ∈ cx.support, ∑ v ∈ cy.support,
            coeff j k ((cx u : laur.1) * (cy v : laur.1)) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro u hu
          rw [map_sum]
  refine ⟨?_, ?_⟩
  · change (Function.support Fxy).Finite
    exact hFxy_supp
  · change coeff j k (x * y) = ∑ᶠ a : ℤ, Fxy a
    rw [hcoeff_decomp, ← hfinsum_coeff]

end HodgeAtoms
