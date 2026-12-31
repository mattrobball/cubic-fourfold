module

import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart.chart_open_immersion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.Data.Finsupp.Weight


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On every standard affine chart `U_s` of `ℙ⁵_ℂ`, the dehomogenization `F_s` of a smooth cubic
`F` generates a prime ideal, and the partial derivatives `∂F/∂y_k` generate the unit ideal on
`ℂ[y] / (F_s)`. -/
lemma cubic_chart_dehomog_prime_and_jacobian
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    (s : Fin 6) :
    let dehomog : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
      MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X)
    (Ideal.span ({dehomog F} : Set (MvPolynomial (Fin 5) ℂ))).IsPrime ∧
    Ideal.span (insert (dehomog F) (Set.range (fun k : Fin 6 => dehomog (MvPolynomial.pderiv k F)))) = ⊤ := by
  intro dehomog
  let e : Fin 5 ≃ {k : Fin 6 // k ≠ s} :=
    Equiv.ofBijective
      (fun k => ⟨s.succAbove k, Fin.succAbove_ne s k⟩)
      ⟨fun a b hab => Fin.succAbove_right_injective (congrArg Subtype.val hab),
       fun k => by
         obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq k.property
         exact ⟨i, Subtype.ext hi⟩⟩
  have hDehomEq : dehomog = MvPolynomial.aeval (fun k : Fin 6 =>
      if hk : k = s then (1 : MvPolynomial (Fin 5) ℂ) else MvPolynomial.X (e.symm ⟨k, hk⟩)) := by
    apply MvPolynomial.algHom_ext; intro k
    simp only [dehomog, MvPolynomial.aeval_X]
    by_cases hk : k = s
    · subst hk; simp [Fin.insertNth_apply_same]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      have he : e.symm ⟨s.succAbove i, hk⟩ = i := e.symm_apply_apply i
      simp [Fin.insertNth_apply_succAbove, hk, he]
  -- Part 1: `Ideal.span {dehomog F}` is prime because `Spec (ℂ[Fin 5] / (dehomog F))` is a nonempty
  -- open subscheme of the integral scheme `Y` (`chart_open_immersion` + `cubicHypersurface_isIntegral`).
  have hPrime : (Ideal.span ({dehomog F} : Set (MvPolynomial (Fin 5) ℂ))).IsPrime := by
    have : IsIntegral («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left :=
      (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    obtain ⟨ι, hι, _, _⟩ :=
      «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart.chart_open_immersion»
        F hF hhom s e
    have : IsOpenImmersion ι := hι
    let f := MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
      (fun k : Fin 6 => if hk : k = s then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)) F
    have hf_eq : dehomog F = f := by
      rw [hDehomEq]; rfl
    rw [hf_eq, ← Ideal.Quotient.isDomain_iff_prime]
    -- Show `ℂ[Fin 5] / (f)` is nontrivial (i.e. `f` is not a unit): pick a zero of `f` over `ℂ`!
    have hNonempty : Nonempty (Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}))) := by
      -- Pick a nonzero `ℂ`-point of `F = 0` with `v s = 1` (since `f` is nonconstant of degree ≤ 3,
      -- or directly: if `f` is a unit `c ≠ 0`, then `F = c * X_s^3`, contradicting `projective_chart_jacobian`!).
      by_contra hEmp
      rw [not_nonempty_iff] at hEmp
      have hSub : Subsingleton (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}) :=
        PrimeSpectrum.isEmpty_iff_subsingleton.mp hEmp
      have hTop : Ideal.span ({f} : Set (MvPolynomial (Fin 5) ℂ)) = ⊤ :=
        (Ideal.Quotient.subsingleton_iff).mp hSub
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (hTop.ge (Submodule.mem_top : (1 : MvPolynomial (Fin 5) ℂ) ∈ ⊤))
      -- `f` is a unit in `ℂ[Fin 5]`, hence a nonzero constant `c₀ : ℂ`, so `eval v F = c₀ * (v s)^3`!
      have hUnit : IsUnit f := ⟨⟨f, c, hc.symm, (mul_comm c f).trans hc.symm⟩, rfl⟩
      obtain ⟨hu0, hnilp⟩ := MvPolynomial.isUnit_iff.mp hUnit
      let u : ℂ := f.coeff 0
      have hfC : f = MvPolynomial.C u := by
        ext m
        by_cases hm : m = 0
        · subst hm; simp [u]
        · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm)]
          exact (hnilp m hm).eq_zero
      -- Pick `v : Fin 6 → ℂ` with `v s = 0` and `v ≠ 0`: then `eval v F = 0` AND all partials of `F` vanish at `v`!
      have hF_eq : F = MvPolynomial.C u * MvPolynomial.X s ^ 3 := by
        have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
        have hDehomCoeff : ∀ m : Fin 6 →₀ ℕ, m.sum (fun _ k => k) = 3 →
            (dehomog F).coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => m (s.succAbove i))) =
              F.coeff m := by
          intro m hm
          conv_lhs => rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
          rw [Finset.sum_eq_single m]
          · have hdm : dehomog (MvPolynomial.monomial m (F.coeff m)) =
                MvPolynomial.monomial
                  (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => m (s.succAbove i))) (F.coeff m) := by
              rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
              rw [Fin.prod_univ_succAbove _ s]
              simp only [dehomog, map_pow, MvPolynomial.aeval_X, Fin.insertNth_apply_same, one_pow,
                one_mul, Fin.insertNth_apply_succAbove]
              simp [Algebra.smul_def, Finsupp.equivFunOnFinite]
            rw [hdm, MvPolynomial.coeff_monomial, ite_eq_left rfl]
          · intro m' hm' hne
            have hdm' : dehomog (MvPolynomial.monomial m' (F.coeff m')) =
                MvPolynomial.monomial
                  (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => m' (s.succAbove i))) (F.coeff m') := by
              rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
                Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
              rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
              rw [Fin.prod_univ_succAbove _ s]
              simp only [dehomog, map_pow, MvPolynomial.aeval_X, Fin.insertNth_apply_same, one_pow,
                one_mul, Fin.insertNth_apply_succAbove]
              simp [Algebra.smul_def, Finsupp.equivFunOnFinite]
            rw [hdm', MvPolynomial.coeff_monomial, ite_eq_right]
            intro heq
            apply hne
            have hsub : ∀ i : Fin 5, m' (s.succAbove i) = m (s.succAbove i) := fun i => by
              have := congrArg (fun g : Fin 5 →₀ ℕ => g i) heq
              simpa using this
            have hm'3 : m'.sum (fun _ k => k) = 3 := (hhomF.degree_eq_sum_deg_support hm').symm
            have hsEq : m' s = m s := by
              have h1 : ∑ k : Fin 6, m' k = 3 := by simpa [Finsupp.sum_fintype] using hm'3
              have h2 : ∑ k : Fin 6, m k = 3 := by simpa [Finsupp.sum_fintype] using hm
              rw [Fin.sum_univ_succAbove _ s] at h1 h2
              have hsum : ∑ i : Fin 5, m' (s.succAbove i) = ∑ i : Fin 5, m (s.succAbove i) :=
                Finset.sum_congr rfl fun i _ => hsub i
              omega
            ext k
            by_cases hk : k = s
            · subst hk; exact hsEq
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk; exact hsub i
          · intro hnm
            rw [MvPolynomial.notMem_support_iff.mp hnm, MvPolynomial.monomial_zero, map_zero]
            simp
        ext m
        rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
        by_cases hm : m = Finsupp.single s 3
        · subst hm
          rw [ite_eq_left rfl]
          have h3 : (Finsupp.single s 3).sum (fun _ k => k) = 3 := by simp
          rw [← hDehomCoeff _ h3, hf_eq, hfC, MvPolynomial.coeff_C]
          have h0 : Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => (Finsupp.single s 3) (s.succAbove i)) = 0 := by
            ext i; simp [Fin.succAbove_ne]
          rw [h0, ite_eq_left rfl]
        · rw [ite_eq_right (Ne.symm hm)]
          by_contra hne0
          have hm3 : m.sum (fun _ k => k) = 3 :=
            (hhomF.degree_eq_sum_deg_support (MvPolynomial.mem_support_iff.mpr hne0)).symm
          have h0 : (dehomog F).coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => m (s.succAbove i))) = F.coeff m :=
            hDehomCoeff m hm3
          rw [hf_eq, hfC, MvPolynomial.coeff_C] at h0
          split_ifs at h0 with hzero
          · apply hm
            ext k
            by_cases hk : k = s
            · rw [hk]
              have h1 : ∑ j : Fin 6, m j = 3 := by simpa [Finsupp.sum_fintype] using hm3
              rw [Fin.sum_univ_succAbove _ s] at h1
              have h2 : ∀ i : Fin 5, m (s.succAbove i) = 0 := fun i => by
                have := (congrArg (fun g : Fin 5 →₀ ℕ => g i) hzero).symm; simpa using this
              simp only [h2, Finset.sum_const_zero, add_zero] at h1
              simp [h1]
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
              have h0i : m (s.succAbove i) = 0 := by
                have := (congrArg (fun g : Fin 5 →₀ ℕ => g i) hzero).symm; simpa using this
              simp [Fin.succAbove_ne, h0i]
          · exact hne0 h0.symm
      -- Now `F = u * X_s^3` is singular at `v = e_{s'}` for any `s' ≠ s`, contradicting `projective_chart_jacobian`!
      let s' : Fin 6 := s.succAbove 0
      have hs' : s' ≠ s := Fin.succAbove_ne s 0
      let v : Fin 6 → ℂ := Pi.single s' 1
      have hv : v ≠ 0 := fun h => one_ne_zero (α := ℂ) (by simpa [v] using congrFun h s')
      have hvs : v s = 0 := Pi.single_eq_of_ne hs'.symm _
      have hFv : MvPolynomial.eval v F = 0 := by rw [hF_eq]; simp [hvs]
      obtain ⟨j, hvj, e', i', hi'⟩ :=
        «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian»
          F hF hhom hSmooth v hv hFv
      have hj_eq : j = s' := by
        by_contra hne; exact hvj (Pi.single_eq_of_ne hne _)
      subst hj_eq
      rw [hF_eq] at hi'
      have hEvalF : MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
          (fun k : Fin 6 => if hk : k = s' then MvPolynomial.C 1 else MvPolynomial.X (e'.symm ⟨k, hk⟩))
          (MvPolynomial.C u * MvPolynomial.X s ^ 3) =
          MvPolynomial.C u * MvPolynomial.X (e'.symm ⟨s, hs'.symm⟩) ^ 3 := by
        simp [hs'.symm]
      rw [hEvalF, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_pow] at hi'
      simp only [map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, map_natCast] at hi'
      have hZeroCoord : v (e' (e'.symm ⟨s, hs'.symm⟩)).1 / v s' = 0 := by
        simp [hvs]
      rw [hZeroCoord, zero_pow (by norm_num : 3 - 1 ≠ 0), mul_zero, zero_mul, mul_zero] at hi'
      exact hi' rfl
    have : Nonempty (Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}))) := hNonempty
    have : IsReduced (Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}))) :=
      isReduced_of_isOpenImmersion ι
    have : PreirreducibleSpace (Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}))) :=
      ⟨fun U V hU hV hUn hVn => by
        obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩⟩ :=
          (PreirreducibleSpace.isPreirreducible_univ (X := _)) _ _
            (ι.isOpenEmbedding.isOpenMap U hU) (ι.isOpenEmbedding.isOpenMap V hV)
            (by simpa using hUn.image ι) (by simpa using hVn.image ι)
        exact ⟨a, trivial, ha, (ι.isOpenEmbedding.injective hab) ▸ hb⟩⟩
    have : IrreducibleSpace (Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}))) :=
      { toNonempty := hNonempty
        isPreirreducible_univ := PreirreducibleSpace.isPreirreducible_univ }
    have : IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}))) :=
      isIntegral_of_irreducibleSpace_of_isReduced _
    have : IsDomain Γ(Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f})), ⊤) :=
      inferInstance
    exact (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}))).commRingCatIsoToRingEquiv.isDomain_iff.mp
      inferInstance
  -- Part 2: Nullstellensatz + `projective_chart_jacobian`!
  have hJacTop : Ideal.span (insert (dehomog F)
      (Set.range (fun k : Fin 6 => dehomog (MvPolynomial.pderiv k F)))) = ⊤ := by
    let J := Ideal.span (insert (dehomog F)
      (Set.range (fun k : Fin 6 => dehomog (MvPolynomial.pderiv k F))))
    haveI : IsAlgClosed ℂ := Complex.isAlgClosed
    have hRad : MvPolynomial.vanishingIdeal ℂ (MvPolynomial.zeroLocus ℂ J) = J.radical :=
      MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J
    rw [← Ideal.radical_eq_top, ← hRad]
    have hEmpty : MvPolynomial.zeroLocus ℂ J = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false, MvPolynomial.mem_zeroLocus_iff]
      intro ha
      let v : Fin 6 → ℂ := Fin.insertNth s (1 : ℂ) a
      have hv : v ≠ 0 := fun h => one_ne_zero (α := ℂ) (by simpa [v] using congrFun h s)
      have hEvalDehom : ∀ G : MvPolynomial (Fin 6) ℂ,
          MvPolynomial.eval a (dehomog G) = MvPolynomial.eval v G := by
        intro G
        change (MvPolynomial.aeval a).comp dehomog G = MvPolynomial.aeval v G
        congr 1; apply MvPolynomial.algHom_ext; intro k
        simp only [AlgHom.comp_apply, dehomog, MvPolynomial.aeval_X]
        by_cases hk : k = s
        · subst hk; simp [v, Fin.insertNth_apply_same]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
          simp [v, Fin.insertNth_apply_succAbove]
      have hFv : MvPolynomial.eval v F = 0 := by
        rw [← hEvalDehom F]
        exact ha _ (Ideal.subset_span (Set.mem_insert _ _))
      have hDerv : ∀ k : Fin 6, MvPolynomial.eval v (MvPolynomial.pderiv k F) = 0 := by
        intro k
        rw [← hEvalDehom (MvPolynomial.pderiv k F)]
        exact ha _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨k, rfl⟩))
      obtain ⟨j, hvj, e', i', hi'⟩ :=
        «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian»
          F hF hhom hSmooth v hv hFv
      -- Chain rule: `eval (v ∘ e' / v j) (pderiv i' f') = (v j)^(-2) * eval v (pderiv (e' i').1 F) = 0`!
      have hChain : ∀ G : MvPolynomial (Fin 6) ℂ,
          MvPolynomial.eval (fun k => v (e' k).1 / v j)
            (MvPolynomial.pderiv i' (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
              (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
                else MvPolynomial.X (e'.symm ⟨k, hk⟩)) G)) =
            MvPolynomial.eval (fun k => v k / v j) (MvPolynomial.pderiv (e' i').1 G) := by
        intro G
        induction G using MvPolynomial.induction_on with
        | C c => simp [MvPolynomial.pderiv_C]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p r hp =>
          have hEvalEq : ∀ Q : MvPolynomial (Fin 6) ℂ,
              MvPolynomial.eval (fun k => v (e' k).1 / v j)
                (MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
                  (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
                    else MvPolynomial.X (e'.symm ⟨k, hk⟩)) Q) =
                MvPolynomial.eval (fun k => v k / v j) Q := by
            intro Q
            change MvPolynomial.eval (fun k => v (e' k).1 / v j) (MvPolynomial.eval₂ _ _ Q) =
              MvPolynomial.eval₂ (RingHom.id ℂ) (fun k => v k / v j) Q
            rw [MvPolynomial.hom_eval₂]
            congr 1
            · ext c; simp
            · funext k
              by_cases hk : k = j
              · subst hk; simp [div_self hvj]
              · simp [hk]
          simp only [map_mul, MvPolynomial.pderiv_mul, smul_eq_mul, map_add, MvPolynomial.pderiv_X,
            Pi.single_apply, hp, hEvalEq, MvPolynomial.eval₂Hom_X']
          by_cases hr : r = j
          · subst r
            have hne : j ≠ (e' i').1 := (e' i').2.symm
            simp only [↓reduceDIte, hne, ↓reduceIte, MvPolynomial.pderiv_C, map_zero, mul_zero,
              add_zero, MvPolynomial.eval_C, mul_one, MvPolynomial.eval_X, div_self hvj]
          · by_cases hri : r = (e' i').1
            · subst r
              have he : e'.symm ⟨(e' i').1, hr⟩ = i' := e'.symm_apply_apply i'
              simp only [hr, ↓reduceDIte, ↓reduceIte, he, MvPolynomial.pderiv_X, Pi.single_apply,
                map_one, mul_one, MvPolynomial.eval_X, Equiv.apply_symm_apply]
            · have he : e'.symm ⟨r, hr⟩ ≠ i' := fun h => hri (by
                have := congrArg (fun x => (e' x).1) h; simpa using this)
              simp only [hr, hri, he, ↓reduceDIte, ↓reduceIte, MvPolynomial.pderiv_X, Pi.single_apply,
                map_zero, mul_zero, add_zero, MvPolynomial.eval_X, Equiv.apply_symm_apply]
      rw [hChain F] at hi'
      have hHomDeriv : (MvPolynomial.pderiv (e' i').1 F).IsHomogeneous 2 := by
        have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
        intro d hd
        rw [MvPolynomial.coeff_pderiv] at hd
        have hd' : F.coeff (d + Finsupp.single (e' i').1 1) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hd; exact hd rfl
        have h3 := hhomF hd'
        simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at h3 ⊢
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl] at h3
        omega
      have hScale : MvPolynomial.eval (fun k => v k / v j) (MvPolynomial.pderiv (e' i').1 F) =
          (v j)⁻¹ ^ 2 * MvPolynomial.eval v (MvPolynomial.pderiv (e' i').1 F) := by
        have hEq : (fun k => v k / v j) = (v j)⁻¹ • v := by
          funext k; simp [div_eq_inv_mul]
        rw [hEq]
        exact hHomDeriv.eval_smul (v j)⁻¹ v
      rw [hScale, hDerv, mul_zero] at hi'
      exact hi' rfl
    rw [hEmpty, MvPolynomial.vanishingIdeal_empty]
  exact ⟨hPrime, hJacTop⟩

/-- For a reduced locally Noetherian scheme `Z` of Krull dimension `≤ d` and a closed immersion
`i : Z ⟶ X`, the `d`-cycle `[Z]_d` has coefficient `1` at `i z` whenever `z ∈ pointsOfDimension Z d`
and `0` elsewhere. -/
lemma reduced_closedSubschemeCycle_apply
    {X Z : Scheme.{0}} [IsLocallyNoetherian X] [IsReduced Z]
    (i : Z ⟶ X) [IsClosedImmersion i] (d : ℕ) (hdim : Order.krullDim Z ≤ (d : WithBot ℕ∞)) :
    (∀ z : Z, (HodgeAtoms.Chow.closedSubschemeCycle i (d : ℤ) : AlgebraicCycle X ℤ) (i z) =
        if z ∈ pointsOfDimension Z (d : ℤ) then 1 else 0) ∧
    (∀ x : X, x ∉ Set.range i →
        (HodgeAtoms.Chow.closedSubschemeCycle i (d : ℤ) : AlgebraicCycle X ℤ) x = 0) := by
  haveI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  refine ⟨fun z => ?_, fun x hx => ?_⟩
  · unfold HodgeAtoms.Chow.closedSubschemeCycle
    rw [cyclesPushforward_apply]
    change (if z ∈ pointsOfDimension Z (d : ℤ) then
      SchemeFundamentalCyclePreparation.genericComponentLengthCycle Z z else 0) = _
    split_ifs with hz
    · -- `z` has height `d ≥ krullDim Z`, so `z` is maximal (hence in `genericPoints Z`)!
      have hHeight : Order.height z = (d : ℕ∞) := by
        obtain ⟨k, hk, hkd⟩ := mem_pointsOfDimension.mp hz
        have : k = d := Int.ofNat.inj hkd
        subst this; exact hk
      have hzMax : IsMax z := by
        rw [isMax_iff_forall_not_lt]
        intro y hy
        have hlt : Order.height z < Order.height y :=
          Order.height_strictMono hy (by rw [hHeight]; exact WithTop.coe_lt_top d)
        have hle : (Order.height y : WithBot ℕ∞) ≤ Order.krullDim Z := Order.height_le_krullDim y
        have h1 : ((d : ℕ∞) : WithBot ℕ∞) < (Order.height y : WithBot ℕ∞) := by
          rw [← hHeight]; exact WithBot.coe_lt_coe.mpr hlt
        exact not_lt_of_ge hdim (lt_of_lt_of_le h1 hle)
      have hzGen : z ∈ genericPoints Z := by
        rw [TauCeti.mem_genericPoints_iff]
        intro y hy
        have hle : z ≤ y := Scheme.le_iff_specializes.mpr hy
        have hys : z ⤳ y := Scheme.le_iff_specializes.mp (hzMax hle)
        exact (hy.antisymm hys).eq
      -- Since `Z` is reduced and `coheight z = 0`, `𝒪_{Z, z}` is a field, so `Module.length = 1`!
      have hCoh0 : Order.coheight z = 0 := Order.coheight_eq_zero.mpr hzMax
      have hDim0 : ringKrullDim (Z.presheaf.stalk z) = 0 := by
        rw [ringKrullDim_stalk_eq_coheight, hCoh0]; rfl
      have hMaxBot : IsLocalRing.maximalIdeal (Z.presheaf.stalk z) = ⊥ := by
        have hMin : IsLocalRing.maximalIdeal (Z.presheaf.stalk z) ∈
            minimalPrimes (Z.presheaf.stalk z) := by
          refine ⟨⟨inferInstance, bot_le⟩, fun p hp hple => ?_⟩
          by_contra hne
          have hlt : p < IsLocalRing.maximalIdeal (Z.presheaf.stalk z) :=
            lt_of_le_of_ne hple (fun h => hne (h ▸ le_rfl))
          have h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (Z.presheaf.stalk z) := by
            let c : LTSeries (PrimeSpectrum (Z.presheaf.stalk z)) :=
              { length := 1
                toFun := Fin.cases ⟨p, hp.1⟩ (fun _ => ⟨IsLocalRing.maximalIdeal _, inferInstance⟩)
                step := fun i => by fin_cases i; exact hlt }
            exact le_iSup (fun s : LTSeries (PrimeSpectrum (Z.presheaf.stalk z)) =>
              (s.length : WithBot ℕ∞)) c
          rw [hDim0] at h1
          exact not_le_of_gt (by decide : (0 : WithBot ℕ∞) < 1) h1
        have hNil : ∀ x ∈ IsLocalRing.maximalIdeal (Z.presheaf.stalk z), IsNilpotent x := by
          intro x hx
          have hSpec : ∀ q : PrimeSpectrum (Z.presheaf.stalk z), x ∈ q.asIdeal := by
            intro q
            have hq : q.asIdeal ≤ IsLocalRing.maximalIdeal (Z.presheaf.stalk z) :=
              IsLocalRing.le_maximalIdeal q.isPrime.ne_top
            have hqEq : q.asIdeal = IsLocalRing.maximalIdeal (Z.presheaf.stalk z) :=
              le_antisymm hq (hMin.2 ⟨q.isPrime, bot_le⟩ hq)
            rwa [hqEq]
          have hmem : x ∈ nilradical (Z.presheaf.stalk z) := by
            rw [nilradical_eq_sInf]
            exact Ideal.mem_sInf.mpr fun J hJ => hSpec ⟨J, hJ⟩
          exact hmem
        rw [eq_bot_iff]
        intro x hx
        exact (hNil x hx).eq_zero
      have hLen1 : Module.length (Z.presheaf.stalk z) (Z.presheaf.stalk z) = 1 := by
        rw [Module.length_eq_one_iff]
        have : IsSimpleOrder (Submodule (Z.presheaf.stalk z) (Z.presheaf.stalk z)) :=
          ⟨fun I => by
            rcases eq_or_ne I ⊤ with rfl | hne
            · exact Or.inr rfl
            · exact Or.inl (le_bot_iff.mp (hMaxBot ▸ IsLocalRing.le_maximalIdeal hne))⟩
        exact ⟨⟩
      simp [SchemeFundamentalCyclePreparation.genericComponentLengthCycle, hzGen, hLen1]
    · rfl
  · unfold HodgeAtoms.Chow.closedSubschemeCycle
    exact cyclesPushforward_apply_of_notMem_range _ hx

end HodgeAtoms.IncidenceChowClass
end
end
