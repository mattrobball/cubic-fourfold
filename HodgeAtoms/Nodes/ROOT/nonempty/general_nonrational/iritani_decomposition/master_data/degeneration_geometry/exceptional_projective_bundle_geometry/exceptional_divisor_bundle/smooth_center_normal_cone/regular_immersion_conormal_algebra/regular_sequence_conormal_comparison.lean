module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_sequence_conormal_comparison.weakly_regular_homogeneous_coefficients
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct

@[expose] public section

/-- Let `A` be a commutative ring and `f₁, …, f_r ∈ A` a weakly regular sequence (`f_j` is a
nonzerodivisor on `A / (f₁, …, f_{j-1})`). For `I = (f₁, …, f_r)`, the canonical map
`Sym_{A/I}(I/I²) ⟶ (A/I) ⊗[A] reesAlgebra I` is an isomorphism with the stated degree-one
generator formula. For every `n`, it carries `range(ι)^n` onto the degree-`n` component of the
tensor target, the `n`th power of the span of the classes `1 ⊗ xX` for `x ∈ I`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_sequence_conormal_comparison"]
theorem HodgeAtoms.regular_sequence_conormal_comparison {A : Type*} [CommRing A] (rs : List A)
    (_h : RingTheory.Sequence.IsWeaklyRegular A rs) :
    ∃ φ : SymmetricAlgebra (A ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent ≃ₐ[A ⧸ Ideal.ofList rs]
      (A ⧸ Ideal.ofList rs) ⊗[A] reesAlgebra (Ideal.ofList rs),
      (∀ x : Ideal.ofList rs,
        φ (SymmetricAlgebra.ι (A ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent
          (Ideal.toCotangent (Ideal.ofList rs) x)) =
          1 ⊗ₜ[A] (⟨monomial 1 (x : A),
            reesAlgebra.monomial_mem.2 (by simp)⟩ : reesAlgebra (Ideal.ofList rs))) ∧
      ∀ n : ℕ,
        Submodule.map φ.toAlgHom.toLinearMap
          (LinearMap.range (SymmetricAlgebra.ι (A ⧸ Ideal.ofList rs)
            (Ideal.ofList rs).Cotangent) ^ n) =
        (Submodule.span (A ⧸ Ideal.ofList rs)
          (Set.range fun x : Ideal.ofList rs =>
            1 ⊗ₜ[A] (⟨monomial 1 (x : A),
              reesAlgebra.monomial_mem.2
                (by simpa only [pow_one] using x.2)⟩ : reesAlgebra (Ideal.ofList rs)))) ^ n := by
  classical
  set I := Ideal.ofList rs with hI
  let e : I → reesAlgebra I := fun x => ⟨monomial 1 (x : A), reesAlgebra.monomial_mem.2 (by simp)⟩
  let d : I →ₗ[A] (A ⧸ I) ⊗[A] reesAlgebra I :=
    { toFun := fun x => 1 ⊗ₜ[A] e x
      map_add' := fun x y => by
        rw [← TensorProduct.tmul_add]; congr 1; ext1; simp [e]
      map_smul' := fun a x => by
        rw [RingHom.id_apply, ← TensorProduct.tmul_smul]; congr 1; ext1
        simp [e, Polynomial.smul_monomial] }
  have hle : I • (⊤ : Submodule A I) ≤ LinearMap.ker d := by
    refine Submodule.smul_le.2 fun r hr n _ => ?_
    rw [LinearMap.mem_ker, map_smul]
    change r • ((1 : A ⧸ I) ⊗ₜ[A] e n) = 0
    rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hr, TensorProduct.zero_tmul]
  let g0 : I.Cotangent →ₗ[A] (A ⧸ I) ⊗[A] reesAlgebra I := Submodule.liftQ _ d hle
  let g : I.Cotangent →ₗ[A ⧸ I] (A ⧸ I) ⊗[A] reesAlgebra I :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective g0
  let φ := SymmetricAlgebra.lift g
  have hφ : ∀ x : I, φ (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (Ideal.toCotangent I x)) =
      1 ⊗ₜ[A] e x := fun x => by
    rw [SymmetricAlgebra.lift_ι_apply]; rfl
  have hinj : Function.Injective φ := by
    let s : Fin rs.length → A := rs.get
    have hs : List.ofFn s = rs := List.ofFn_get rs
    have hIs : Ideal.span (Set.range s) = I := by
      calc
        Ideal.span (Set.range s) = Ideal.ofList (List.ofFn s) := by
          simp [Ideal.ofList, List.mem_ofFn, Set.range]
        _ = I := (congrArg Ideal.ofList hs).trans hI.symm
    let x : Fin rs.length → I := fun i => ⟨s i, hIs ▸ Ideal.subset_span ⟨i, rfl⟩⟩
    let P : MvPolynomial (Fin rs.length) A →ₐ[A] reesAlgebra I :=
      MvPolynomial.aeval (fun i => e (x i))
    have hPsurj : Function.Surjective P := by
      have hgen : Algebra.adjoin A (Set.range (fun i => monomial 1 (s i))) = reesAlgebra I := by
        rw [← adjoin_monomial_eq_reesAlgebra, ← hIs, Submodule.map_span,
          Algebra.adjoin_span, ← Set.range_comp]
        rfl
      have hle : reesAlgebra I ≤ P.range.map (reesAlgebra I).val := by
        conv_lhs => rw [← hgen]
        apply Algebra.adjoin_le
        rintro _ ⟨i, rfl⟩
        exact ⟨e (x i), ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩, rfl⟩
      intro z
      obtain ⟨z', ⟨F, hF⟩, hz⟩ := hle z.2
      exact ⟨F, hF.trans (Subtype.ext hz)⟩
    let π : MvPolynomial (Fin rs.length) A →ₐ[A] A[X] :=
      (reesAlgebra I).val.comp P
    have hπ : π = MvPolynomial.aeval (fun i => monomial 1 (s i)) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [π, P, e, x]
    have hmono : ∀ (v : Fin rs.length →₀ ℕ) (a : A),
        π (MvPolynomial.monomial v a) = monomial v.degree ((MvPolynomial.monomial v a).eval s) := by
      intro v a
      have hprod : ∀ T : Finset (Fin rs.length),
          (∏ i ∈ T, (monomial 1 (s i)) ^ v i) =
          monomial (∑ i ∈ T, v i) (∏ i ∈ T, s i ^ v i) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert i T hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih,
            monomial_pow, one_mul, monomial_mul_monomial]
      rw [hπ]
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial]
      rw [Finsupp.prod, hprod v.support]
      simp only [Finsupp.degree_apply, Finsupp.prod, Polynomial.algebraMap_apply,
        Polynomial.C_mul_monomial, Algebra.algebraMap_self, RingHom.id_apply]
    have hπcoeff : ∀ (F : MvPolynomial (Fin rs.length) A) (n : ℕ),
        (π F).coeff n = (MvPolynomial.homogeneousComponent n F).eval s := by
      intro F n
      induction F using MvPolynomial.induction_on' with
      | monomial v a =>
        rw [hmono, Polynomial.coeff_monomial]
        rw [MvPolynomial.homogeneousComponent_of_mem
          (MvPolynomial.isHomogeneous_monomial a rfl)]
        by_cases hn : v.degree = n
        · simp [hn]
        · simp [hn, Ne.symm hn]
      | add F G hF hG => simp only [map_add, Polynomial.coeff_add, hF, hG]
    let B := SymmetricAlgebra (A ⧸ I) I.Cotangent
    let Q : MvPolynomial (Fin rs.length) A →ₐ[A] B :=
      MvPolynomial.aeval (fun i => SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (I.toCotangent (x i)))
    have hker : RingHom.ker P.toRingHom ≤ RingHom.ker Q.toRingHom := by
      intro F hF
      have hFc : ∀ v, F.coeff v ∈ I := by
        intro v
        have he : (MvPolynomial.homogeneousComponent v.degree F).eval s = 0 := by
          rw [← hπcoeff]
          change (P F : A[X]).coeff v.degree = 0
          rw [show P F = 0 from hF]
          simp
        have hh := HodgeAtoms.weakly_regular_homogeneous_coefficients rs.length s
          (by simpa only [hs] using _h) v.degree
          (MvPolynomial.homogeneousComponent v.degree F)
          (MvPolynomial.homogeneousComponent_mem v.degree F) v
          (by simp [he])
        simpa only [MvPolynomial.coeff_homogeneousComponent, ite_true, hIs] using hh
      change Q F = 0
      rw [F.as_sum, map_sum]
      apply Finset.sum_eq_zero
      intro v _
      simp only [Q, MvPolynomial.aeval_def, MvPolynomial.eval₂_monomial]
      have ha : algebraMap A B (F.coeff v) = 0 := by
        change algebraMap (A ⧸ I) B (Ideal.Quotient.mk I (F.coeff v)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hFc v), map_zero]
      rw [ha, zero_mul]
    let ψ : reesAlgebra I →ₐ[A] B := AlgHom.liftOfSurjective P hPsurj Q hker
    let Ψ : (A ⧸ I) ⊗[A] reesAlgebra I →ₐ[A ⧸ I] B :=
      AlgHom.liftEquiv A (A ⧸ I) (reesAlgebra I) B ψ
    let E : I →ₗ[A] reesAlgebra I :=
      LinearMap.codRestrict (reesAlgebra I).toSubmodule
        ((monomial 1 : A →ₗ[A] A[X]).domRestrict I)
        (fun a => reesAlgebra.monomial_mem.mpr (by simp only [pow_one]; exact a.2))
    have hxspan : Submodule.span A (Set.range x) = ⊤ := by
      apply Submodule.map_injective_of_injective I.injective_subtype
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, I.range_subtype]
      change Ideal.span (Set.range s) = I
      exact hIs
    have hψgen : ∀ i, ψ (E (x i)) =
        SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (I.toCotangent (x i)) := by
      intro i
      change ψ (e (x i)) = SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (I.toCotangent (x i))
      have hPX : P (MvPolynomial.X i) = e (x i) :=
        MvPolynomial.aeval_X (R := A) (fun j => e (x j)) i
      rw [← hPX, AlgHom.liftOfSurjective_apply]
      exact MvPolynomial.aeval_X (R := A)
        (fun j => SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (I.toCotangent (x j))) i
    have hψ : ψ.toLinearMap.comp E =
        ((SymmetricAlgebra.ι (A ⧸ I) I.Cotangent).restrictScalars A).comp I.toCotangent :=
      LinearMap.ext_on_range hxspan hψgen
    have hleft : Ψ.comp φ = AlgHom.id (A ⧸ I) B := by
      apply SymmetricAlgebra.algHom_ext
      apply LinearMap.ext
      intro m
      obtain ⟨a, rfl⟩ := I.toCotangent_surjective m
      change Ψ (φ (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (I.toCotangent a))) =
        SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (I.toCotangent a)
      rw [hφ, AlgHom.liftEquiv_tmul, one_smul]
      exact DFunLike.congr_fun hψ a
    exact (show Function.LeftInverse Ψ φ from fun z => DFunLike.congr_fun hleft z).injective
  have hsurj : Function.Surjective φ := by
    let S : Subalgebra A (reesAlgebra I) :=
      (φ.range.restrictScalars A).comap Algebra.TensorProduct.includeRight
    have hS : ∀ m : reesAlgebra I, m ∈ S := by
      intro m
      have hgen : Algebra.adjoin A (Submodule.map (monomial 1 : A →ₗ[A] A[X]) I : Set A[X]) ≤
          S.map (reesAlgebra I).val := by
        refine Algebra.adjoin_le ?_
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨e ⟨x, hx⟩, ?_, rfl⟩
        exact ⟨SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (Ideal.toCotangent I ⟨x, hx⟩), hφ ⟨x, hx⟩⟩
      rw [adjoin_monomial_eq_reesAlgebra] at hgen
      obtain ⟨m', hm', hval⟩ := hgen m.2
      exact (Subtype.ext hval : m' = m) ▸ hm'
    intro b
    induction b using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add φ x' y'⟩
    | tmul a m =>
      obtain ⟨c, hc⟩ := hS m
      refine ⟨a • c, ?_⟩
      rw [map_smul, show φ c = (1 : A ⧸ I) ⊗ₜ[A] m from hc]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let equiv := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  refine ⟨equiv, hφ, ?_⟩
  intro n
  let ψ : SymmetricAlgebra (A ⧸ I) I.Cotangent →ₐ[A ⧸ I]
      (A ⧸ I) ⊗[A] reesAlgebra I := equiv.toAlgHom
  have heqGen : ∀ x : I, ψ (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent
      (Ideal.toCotangent I x)) = 1 ⊗ₜ[A] e x := by
    intro x
    change equiv (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent
      (Ideal.toCotangent I x)) = _
    exact hφ x
  have hdegreeOne :
      Submodule.map ψ.toLinearMap
          (LinearMap.range (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent)) =
        Submodule.span (A ⧸ I) (Set.range fun x : I => 1 ⊗ₜ[A] e x) := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      intro z hz
      obtain ⟨m, rfl⟩ := LinearMap.mem_range.mp hz
      obtain ⟨x, hx⟩ := I.toCotangent_surjective m
      rw [← hx]
      change ψ.toLinearMap (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent
        (Ideal.toCotangent I x)) ∈
          Submodule.span (A ⧸ I) (Set.range fun x : I => 1 ⊗ₜ[A] e x)
      change ψ (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent
        (Ideal.toCotangent I x)) ∈ _
      rw [heqGen x]
      exact Submodule.subset_span ⟨x, rfl⟩
    · apply Submodule.span_le.2
      rintro _ ⟨x, rfl⟩
      exact Submodule.mem_map.2
        ⟨SymmetricAlgebra.ι (A ⧸ I) I.Cotangent (Ideal.toCotangent I x),
          LinearMap.mem_range_self _ _, heqGen x⟩
  change Submodule.map ψ.toLinearMap
      (LinearMap.range (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent) ^ n) =
    (Submodule.span (A ⧸ I) (Set.range fun x : I => 1 ⊗ₜ[A] e x)) ^ n
  rw [Submodule.map_pow (LinearMap.range (SymmetricAlgebra.ι (A ⧸ I) I.Cotangent))
    ψ n, hdegreeOne]
