module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Complex.CoordinateRealification
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.NoetherNormalization
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Complex
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Fiber.Basic


@[expose] public section

open scoped Ideal.Quotient

namespace HodgeAtoms

/-- The real coordinate form of an affine complex zero locus has dimension at most twice
the Krull dimension bound of its coordinate ring. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_coordinate_projection_dimension.child2"]
theorem affine_complex_zero_locus_semialgebraicDim_le (m d : ℕ)
    (I : Ideal (MvPolynomial (Fin m) ℂ))
    (hd : ringKrullDim (MvPolynomial (Fin m) ℂ ⧸ I) ≤ d) :
    TauCeti.semialgebraicDim
      (TauCeti.realCoords m '' MvPolynomial.zeroLocus ℂ I) ≤ ((2 * d : ℕ) : WithBot ℕ∞) := by
  by_cases hI : I = ⊤
  · subst hI
    have hZ : MvPolynomial.zeroLocus ℂ (⊤ : Ideal (MvPolynomial (Fin m) ℂ)) = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      have h1 : MvPolynomial.eval z (1 : MvPolynomial (Fin m) ℂ) = 0 := hz 1 Submodule.mem_top
      simp at h1
    rw [hZ, Set.image_empty, TauCeti.semialgebraicDim_empty]
    exact bot_le
  · have : Nontrivial (MvPolynomial (Fin m) ℂ ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.2 hI
    obtain ⟨s, g, hg_inj, hg_int⟩ :=
      exists_integral_inj_algHom_of_fg ℂ (MvPolynomial (Fin m) ℂ ⧸ I)
    have hsd : s ≤ d := by
      have hdim : ringKrullDim (MvPolynomial (Fin m) ℂ ⧸ I) = Nat.card (Fin s) :=
        TauCeti.ringKrullDim_eq_of_injective_of_isIntegral_mvPolynomial
          g.toRingHom hg_inj hg_int
      rw [hdim, Nat.card_fin] at hd
      exact_mod_cast hd
    have hp_ex : ∀ j : Fin s, ∃ p : MvPolynomial (Fin m) ℂ,
        Ideal.Quotient.mk I p = g (MvPolynomial.X j) :=
      fun j => Ideal.Quotient.mk_surjective (g (MvPolynomial.X j))
    choose p hp using hp_ex
    let Φ : (Fin m → ℂ) → (Fin s → ℂ) := fun z j => MvPolynomial.eval z (p j)
    let S : Set (Fin (m + m) → ℝ) := TauCeti.realCoords m '' MvPolynomial.zeroLocus ℂ I
    let f : (Fin (m + m) → ℝ) → (Fin (s + s) → ℝ) :=
      fun a => TauCeti.realCoords s (Φ ((TauCeti.realCoords m).symm a))
    have hS_pi : TauCeti.IsSemialgebraic
        ((TauCeti.complexToRealPi (Fin m)).symm ⁻¹' MvPolynomial.zeroLocus ℂ I) := by
      obtain ⟨G, hG⟩ := IsNoetherian.noetherian I
      have hZ : MvPolynomial.zeroLocus ℂ I =
          ⋂ q : G, {z : Fin m → ℂ | MvPolynomial.eval z q.1 = 0} := by
        ext z
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
        constructor
        · intro hz q hq
          exact hz q (hG ▸ Ideal.subset_span hq)
        · intro hz q hq
          have hle : I ≤ RingHom.ker (MvPolynomial.eval z) := by
            rw [← hG, Ideal.span_le]
            intro r hr
            exact hz r hr
          exact hle hq
      rw [hZ, Set.preimage_iInter]
      refine TauCeti.IsSemialgebraic.iInter fun q => ?_
      have hq_eq : (TauCeti.complexToRealPi (Fin m)).symm ⁻¹'
            {z : Fin m → ℂ | MvPolynomial.eval z q.1 = 0} =
          {a : Fin m ⊕ Fin m → ℝ |
            MvPolynomial.eval
              (Sum.elim (fun k => (a (.inl k) : ℂ) + a (.inr k) * Complex.I)
                (fun k => star ((a (.inl k) : ℂ) + a (.inr k) * Complex.I)))
              (MvPolynomial.rename Sum.inl q.1) = 0} := by
        ext a
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, MvPolynomial.eval_rename]
        have harg : (TauCeti.complexToRealPi (Fin m)).symm a =
            (Sum.elim (fun k => (a (.inl k) : ℂ) + a (.inr k) * Complex.I)
              (fun k => star ((a (.inl k) : ℂ) + a (.inr k) * Complex.I))) ∘ Sum.inl := by
          funext k
          apply Complex.ext <;> simp
        rw [harg]
      rw [hq_eq]
      exact TauCeti.isSemialgebraic_setOf_eval_sumElim_star_eq_zero _
    have hf_pi : TauCeti.IsSemialgebraicOn
        (fun a => TauCeti.complexToRealPi (Fin s)
          (Φ ((TauCeti.complexToRealPi (Fin m)).symm a)))
        ((TauCeti.complexToRealPi (Fin m)).symm ⁻¹' MvPolynomial.zeroLocus ℂ I) := by
      refine TauCeti.isSemialgebraicOn_complexToRealPi_of_forall_eq_iff hS_pi
        (fun j : Fin s =>
          MvPolynomial.X (Sum.inl (Sum.inr j)) -
            MvPolynomial.rename (Sum.inl ∘ Sum.inl) (p j)) ?_
      intro z _ w
      simp only [Φ, funext_iff, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_rename,
        Sum.elim_inl, Sum.elim_inr, Function.comp_def, sub_eq_zero]
      exact forall_congr' fun _ => eq_comm
    have hf : TauCeti.IsSemialgebraicOn f S := by
      have h_in : ∀ a : Fin (m + m) → ℝ,
          (TauCeti.realCoords m).symm a =
            (TauCeti.complexToRealPi (Fin m)).symm (a ∘ finSumFinEquiv) := by
        intro a
        apply (TauCeti.realCoords m).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        apply finSumFinEquiv.surjective.injective_comp_right
        dsimp only
        rw [TauCeti.realCoords_comp_finSumFinEquiv, ContinuousLinearEquiv.apply_symm_apply]
      have h_out : ∀ v : Fin s → ℂ,
          TauCeti.realCoords s v =
            TauCeti.complexToRealPi (Fin s) v ∘ finSumFinEquiv.symm := by
        intro v
        funext i
        simpa [Function.comp_apply] using
          congrFun (TauCeti.realCoords_comp_finSumFinEquiv s v) (finSumFinEquiv.symm i)
      have hS_eq : S = (fun a : Fin (m + m) → ℝ => a ∘ finSumFinEquiv) ⁻¹'
          ((TauCeti.complexToRealPi (Fin m)).symm ⁻¹' MvPolynomial.zeroLocus ℂ I) := by
        ext a
        simp only [S, ContinuousLinearEquiv.image_eq_preimage_symm, Set.mem_preimage, h_in]
      have hf_eq : f = fun a : Fin (m + m) → ℝ =>
          TauCeti.complexToRealPi (Fin s)
            (Φ ((TauCeti.complexToRealPi (Fin m)).symm (a ∘ finSumFinEquiv))) ∘
            finSumFinEquiv.symm := by
        funext a
        simp only [f, h_in, h_out]
      rw [hS_eq, hf_eq]
      exact (TauCeti.isSemialgebraicOn_comp_equiv_iff
          (finSumFinEquiv.symm : Fin (s + s) ≃ Fin s ⊕ Fin s)).2
        ((TauCeti.isSemialgebraicOn_preimage_comp_equiv_iff
          (finSumFinEquiv : Fin m ⊕ Fin m ≃ Fin (m + m))).2 hf_pi)
    have hfin : ∀ y : Fin (s + s) → ℝ, {a ∈ S | f a = y}.Finite := by
      intro y
      let w : Fin s → ℂ := (TauCeti.realCoords s).symm y
      have hfin_c : {z ∈ MvPolynomial.zeroLocus ℂ I | Φ z = w}.Finite := by
        have hP_ex : ∀ i : Fin m, ∃ P : Polynomial (MvPolynomial (Fin s) ℂ),
            P.Monic ∧
              Polynomial.eval₂ g.toRingHom (Ideal.Quotient.mk I (MvPolynomial.X i)) P = 0 :=
          fun i => hg_int (Ideal.Quotient.mk I (MvPolynomial.X i))
        choose P hP_monic hP_eval using hP_ex
        let Q : Fin m → Polynomial ℂ := fun i => (P i).map (MvPolynomial.eval w)
        have hQ_ne : ∀ i : Fin m, Q i ≠ 0 :=
          fun i => ((hP_monic i).map (MvPolynomial.eval w)).ne_zero
        have hsub : {z ∈ MvPolynomial.zeroLocus ℂ I | Φ z = w} ⊆
            Set.univ.pi (fun i : Fin m => ((Q i).roots.toFinset : Set ℂ)) := by
          intro z ⟨hzI, hzw⟩ i _
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hQ_ne i),
            Polynomial.IsRoot.def]
          let ψ : (MvPolynomial (Fin m) ℂ ⧸ I) →ₐ[ℂ] ℂ :=
            Ideal.Quotient.liftₐ I (MvPolynomial.aeval z) fun q hq => by
              simpa [MvPolynomial.coe_aeval_eq_eval] using hzI q hq
          have hψg : ψ.toRingHom.comp g.toRingHom = MvPolynomial.eval w := by
            have hcomp : ψ.comp g = MvPolynomial.aeval w := by
              apply MvPolynomial.algHom_ext
              intro j
              simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, ← hp j, ψ,
                Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk,
                MvPolynomial.coe_aeval_eq_eval]
              exact congrFun hzw j
            refine RingHom.ext fun q => ?_
            have hq := congrArg (fun h : MvPolynomial (Fin s) ℂ →ₐ[ℂ] ℂ => h q) hcomp
            simpa [MvPolynomial.coe_aeval_eq_eval] using hq
          have h0 := congrArg ψ.toRingHom (hP_eval i)
          rw [map_zero, Polynomial.hom_eval₂, hψg] at h0
          simpa [Q, ψ, Polynomial.eval_map, MvPolynomial.coe_aeval_eq_eval] using h0
        exact (Set.Finite.pi fun i => ((Q i).roots.toFinset).finite_toSet).subset hsub
      refine (hfin_c.image (TauCeti.realCoords m)).subset ?_
      rintro a ⟨⟨z, hzI, rfl⟩, hfa⟩
      refine ⟨z, ⟨hzI, ?_⟩, rfl⟩
      have h1 : TauCeti.realCoords s (Φ z) = y := by
        simpa [f] using hfa
      exact ((TauCeti.realCoords s).eq_symm_apply).2 h1
    change TauCeti.semialgebraicDim S ≤ ((2 * d : ℕ) : WithBot ℕ∞)
    rw [← hf.semialgebraicDim_image_of_finite hfin]
    calc
      TauCeti.semialgebraicDim (f '' S) ≤ ((s + s : ℕ) : WithBot ℕ∞) :=
        TauCeti.semialgebraicDim_le _
      _ ≤ ((2 * d : ℕ) : WithBot ℕ∞) := by
        exact_mod_cast (show s + s ≤ 2 * d by omega)

end HodgeAtoms
