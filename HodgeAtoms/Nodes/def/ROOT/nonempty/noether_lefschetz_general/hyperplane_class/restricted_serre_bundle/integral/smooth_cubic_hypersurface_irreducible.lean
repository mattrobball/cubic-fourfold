module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian
-- child (proposed node ...smooth_cubic_hypersurface_irreducible.top_component_mul):
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible.top_component_mul
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.RingTheory.MvPolynomial.CommonZero
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

public section

open MvPolynomial AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    IrreducibleSpace ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left) := by
  classical
  have hFh : F.IsHomogeneous 3 := (mem_homogeneousSubmodule 3 F).mp hhom
  have hcommon : ∀ (G H : MvPolynomial (Fin 6) ℂ) (m n : ℕ),
      G.IsHomogeneous m → H.IsHomogeneous n → m ≠ 0 → n ≠ 0 →
      ∃ v : Fin 6 → ℂ, v ≠ 0 ∧ aeval v G = 0 ∧ aeval v H = 0 := by
    intro G H m n hG hH hm hn
    obtain ⟨v, hv, he⟩ := MvPolynomial.exists_ne_zero_forall_aeval_eq_zero
      (K := ℂ) (s := {G, H}) (by simpa using (Finset.card_le_two (a := G) (b := H)).trans_lt (by decide : 2 < 6)) (by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hG.coeff_eq_zero (by simpa using Ne.symm hm)
        · exact hH.coeff_eq_zero (by simpa using Ne.symm hn))
    exact ⟨v, hv, he G (by simp), he H (by simp)⟩
  have hjac := «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian»
    F hF hhom hSmooth
  have hposdeg : ∀ G : MvPolynomial (Fin 6) ℂ, G ≠ 0 → ¬ IsUnit G → G.totalDegree ≠ 0 := by
    intro G hG hGu hdeg
    apply hGu
    rw [isUnit_iff_totalDegree_of_isReduced]
    refine ⟨?_, hdeg⟩
    have hC : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hG ?_
    rw [hC, h0, map_zero]
  have hirrF : Irreducible F := by
    refine ⟨fun hu ↦ ?_, fun G H hGH ↦ ?_⟩
    · -- a unit has total degree 0, but F has total degree 3
      have := ((isUnit_iff_totalDegree_of_isReduced).mp hu).2
      rw [hFh.totalDegree hF] at this
      norm_num at this
    · by_contra hboth
      push Not at hboth
      obtain ⟨hGu, hHu⟩ := hboth
      have hG0 : G ≠ 0 := by rintro rfl; exact hF (by rw [hGH, zero_mul])
      have hH0 : H ≠ 0 := by rintro rfl; exact hF (by rw [hGH, mul_zero])
      -- child node: F = Gt * Ht
      have hfac := «def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral.smooth_cubic_hypersurface_irreducible.top_component_mul»
        G H
      -- hfac : homogeneousComponent (G.totalDegree + H.totalDegree) (G * H)
      --          = homogeneousComponent G.totalDegree G * homogeneousComponent H.totalDegree H
      set Gt := homogeneousComponent G.totalDegree G
      set Ht := homogeneousComponent H.totalDegree H
      have hdeg : G.totalDegree + H.totalDegree = 3 := by
        rw [← totalDegree_mul_of_isDomain hG0 hH0, ← hGH, hFh.totalDegree hF]
      have hFt : F = Gt * Ht := by
        rw [← hfac, hdeg, ← hGH, homogeneousComponent_eq_self hFh]
      obtain ⟨v, hv0, hGv, hHv⟩ := hcommon Gt Ht _ _ (homogeneousComponent_isHomogeneous _ _)
        (homogeneousComponent_isHomogeneous _ _) (hposdeg G hG0 hGu) (hposdeg H hH0 hHu)
      have hFv : eval v F = 0 := by
        change aeval v F = 0
        rw [hFt, map_mul, hGv, zero_mul]   -- MvPolynomial.coe_aeval_eq_eval, Algebra/MvPolynomial/Eval.lean:579 (CHECK direction)
      obtain ⟨j, hvj, e, i, hi⟩ := hjac v hv0 hFv
      apply hi
      -- the dehomogenizing substitution σ and the point w of the chart
      set g : Fin 6 → MvPolynomial (Fin 5) ℂ := fun k ↦
        if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩) with hg
      set w : Fin 5 → ℂ := fun k ↦ v (e k).1 / v j with hw
      have hpt : (fun k ↦ eval w (g k)) = (v j)⁻¹ • v := by
        funext k
        by_cases hk : k = j
        · subst hk; simp [hg, hvj]
        · simp [hg, hw, hk, div_eq_inv_mul]
      have hev : ∀ P : MvPolynomial (Fin 6) ℂ,
          eval w (eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g P) = aeval ((v j)⁻¹ • v) P := by
        intro P
        rw [coe_eval₂Hom, eval_eval₂, ← hpt]
        -- (eval w).comp (algebraMap ℂ _) = algebraMap ℂ ℂ; aeval x = eval₂ (algebraMap) x
        congr 1
        ext c
        simp
      have hGw : eval w (eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g Gt) = 0 := by
        rw [hev, (homogeneousComponent_isHomogeneous _ _).aeval_smul, hGv, smul_zero]
      have hHw : eval w (eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) g Ht) = 0 := by
        rw [hev, (homogeneousComponent_isHomogeneous _ _).aeval_smul, hHv, smul_zero]
      rw [hFt, map_mul, pderiv_mul, map_add, map_mul, map_mul, hGw, hHw, mul_zero, zero_mul,
        add_zero]
  have hprime : (Ideal.span {F}).IsPrime :=
    (Ideal.span_singleton_prime hF).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hirrF)
  ------------------------------------------------------------------------------------------
  -- Step 4: Proj of the graded domain ℂ[x]/(F) has the generic point ⊥, so it is irreducible.
  --   Same argument as the proved node
  --   ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
  --   (.../projective_space_variety/integral_connected.lean:30-60).
  ------------------------------------------------------------------------------------------
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) := by
    apply Ideal.homogeneous_span 𝒜 {F}
    intro x hx
    rcases hx with rfl
    exact ⟨3, hhom⟩
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let B := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
  let : GradedRing B :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  have : IsDomain (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F}) :=
    by
      let : (Ideal.span ({F} : Set (MvPolynomial (Fin 6) ℂ))).IsPrime := hprime
      infer_instance   -- RingTheory/Ideal/Quotient/Basic.lean:94
  -- the class of X 0 is a nonzero element of degree 1
  have hX0mem : q (X 0) ∈ B 1 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) (isHomogeneous_X ℂ 0)
  have hX0ne : q (X 0) ≠ 0 := by
    intro h0
    have hmem : X 0 ∈ Ideal.span ({F} : Set (MvPolynomial (Fin 6) ℂ)) :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    have hc0 : c ≠ 0 := by rintro rfl; exact X_ne_zero (R := ℂ) (0 : Fin 6) (by simpa only [zero_mul] using hc.symm)
    have := congrArg totalDegree hc
    rw [totalDegree_mul_of_isDomain hc0 hF, hFh.totalDegree hF, totalDegree_X] at this
    omega
  have hirr : ¬ HomogeneousIdeal.irrelevant B ≤ ⊥ := by
    intro hle
    have hmem : q (X 0) ∈ HomogeneousIdeal.irrelevant B := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ hX0mem (by norm_num)]
    apply hX0ne
    have hzero := hle hmem
    change q (X 0) ∈ (⊥ : Ideal (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F})) at hzero
    exact Ideal.mem_bot.mp hzero
  let gpt : ProjectiveSpectrum B :=
    { asHomogeneousIdeal := ⊥
      isPrime := by simpa using (inferInstance : (⊥ : Ideal (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F})).IsPrime)
      not_irrelevant_le := hirr }
  -- H.left is `Proj B` by definition (relativeProjOverComplex = Over.mk (Proj.toSpecZero B ≫ _)).
  change IrreducibleSpace (Proj B)                                         -- CHECK: may need `show` + dsimp
  have hcl : closure ({gpt} : Set (ProjectiveSpectrum B)) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rw [← ProjectiveSpectrum.le_iff_mem_closure]
    show (⊥ : HomogeneousIdeal B) ≤ y.asHomogeneousIdeal
    exact bot_le
  have := (isIrreducible_singleton (x := gpt)).closure
  rw [hcl] at this
  exact { isPreirreducible_univ := this.2, toNonempty := ⟨gpt⟩ }
