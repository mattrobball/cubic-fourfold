module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_dual_quotient_classification.kernel_rep_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_dual_quotient_classification.point_to_dual_line
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom
public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The native quotient classification and its homogeneous polynomial kernel
description. This is the classification part of the comparison; naturality is
stated separately below. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.pure_weight_fixed_points.native_proj_rational_point_dual_comparison.native_projective_point_dual_quotient_classification"]
theorem nativeProjective_rationalPoint_dualProjectivization_classification
    (K : Type u) [Field K] :
    ∃ e : (∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
        {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
          q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _} ≃
          Projectivization K (Module.Dual K V)),
      ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (q : {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
          q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _})
        (φ : Module.Dual K V) (hφ : φ ≠ 0),
          (e V q = Projectivization.mk K φ hφ ↔
            ((q.1.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
              RingHom.ker (SymmetricAlgebra.lift
                (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                  (Polynomial.X : Polynomial K))).toRingHom)) ∧
          (∀ v : V,
            SymmetricAlgebra.lift
              (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
                (Polynomial.X : Polynomial K))
              (SymmetricAlgebra.ι K V v) = Polynomial.C (φ v) * Polynomial.X) := by
  classical
  let rel (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (q : {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
        q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _})
      (p : Projectivization K (Module.Dual K V)) : Prop :=
    ∃ φ : Module.Dual K V, ∃ hφ : φ ≠ 0,
      Projectivization.mk K φ hφ = p ∧
        (q.1.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
          RingHom.ker (SymmetricAlgebra.lift
            (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight
              (Polynomial.X : Polynomial K))).toRingHom
  have hconstruct (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
      ∃ eV :
        {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
          q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _} ≃
          Projectivization K (Module.Dual K V),
        ∀ q, rel V q (eV q) := by
    let pointType :=
      {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
        q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _}
    let lineType := Projectivization K (Module.Dual K V)
    let f : pointType → lineType := fun q =>
      Classical.choose (ExistsUnique.exists (nativeProjective_point_to_dual_line K V q))
    have hf (q : pointType) : rel V q (f q) := by
      exact (Classical.choose_spec
        (ExistsUnique.exists (nativeProjective_point_to_dual_line K V q)))
    have hinj : Function.Injective f := by
      intro q1 q2 hfeq
      obtain ⟨φ₁, hφ₁, hline₁, hker₁⟩ := hf q1
      obtain ⟨φ₂, hφ₂, hline₂, hker₂⟩ := hf q2
      have hmk : Projectivization.mk K φ₁ hφ₁ = Projectivization.mk K φ₂ hφ₂ :=
        hline₁.trans (hfeq.trans hline₂.symm)
      have hideal :
          (q1.1.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
            (q2.1.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal :=
        hker₁.trans ((nativeProjective_kernel_rep_independent K V φ₁ φ₂ hφ₁ hφ₂ hmk).trans
          hker₂.symm)
      have hpt : q1.1.base (⊥ : PrimeSpectrum K) = q2.1.base (⊥ : PrimeSpectrum K) :=
        ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective hideal)
      have hpt' : q1.1 (IsLocalRing.closedPoint K) = q2.1 (IsLocalRing.closedPoint K) := by
        have hbot : (IsLocalRing.closedPoint K : PrimeSpectrum K) = ⊥ :=
          Subsingleton.elim _ _
        rw [hbot]
        exact hpt
      haveI : IsIso ((AlgebraicGeometry.affineProjectiveBundle.π K V).residueFieldMap
          (q1.1 (IsLocalRing.closedPoint K))) :=
        TauCeti.AlgebraicGeometry.isIso_residueFieldMap_of_section q1.2 _
      apply Subtype.ext
      exact TauCeti.AlgebraicGeometry.hom_ext_of_isIso_residueFieldMap
        (f := AlgebraicGeometry.affineProjectiveBundle.π K V) (by rw [q1.2, q2.2]) hpt'
    have hsurj : Function.Surjective f := by
      intro p
      obtain ⟨φ, hφ, hp⟩ : ∃ φ : Module.Dual K V, ∃ hφ : φ ≠ 0,
          Projectivization.mk K φ hφ = p :=
        ⟨p.rep, p.rep_nonzero, Projectivization.mk_rep p⟩
      obtain ⟨w₀, hw₀⟩ : ∃ w : V, φ w ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        exact hφ (LinearMap.ext h)
      set w : V := (φ w₀)⁻¹ • w₀ with hw_def
      have hφw : φ w = 1 := by
        rw [hw_def, map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
      set 𝒜 : ℕ → Submodule K (SymmetricAlgebra K V) :=
        _root_.SymmetricAlgebra.grading K V with h𝒜def
      set fev : SymmetricAlgebra K V →ₐ[K] K := SymmetricAlgebra.lift φ with hfev_def
      have hfev_ι : ∀ v : V, fev (SymmetricAlgebra.ι K V v) = φ v := fun v => by
        simp [hfev_def, SymmetricAlgebra.lift_ι_apply]
      set Φpoly : SymmetricAlgebra K V →ₐ[K] Polynomial K :=
        SymmetricAlgebra.lift
          (((Algebra.linearMap K (Polynomial K)).comp φ).smulRight Polynomial.X) with hΦ_def
      have hΦ_ι : ∀ v : V, Φpoly (SymmetricAlgebra.ι K V v) =
          Polynomial.C (φ v) * Polynomial.X := fun v => by
        simp [hΦ_def, SymmetricAlgebra.lift_ι_apply]
      have hf1 : SymmetricAlgebra.ι K V w ∈ 𝒜 1 := by
        simpa only [h𝒜def, _root_.SymmetricAlgebra.grading, pow_one] using
          LinearMap.mem_range_self (SymmetricAlgebra.ι K V) w
      have hfevw : fev (SymmetricAlgebra.ι K V w) = 1 := by rw [hfev_ι, hφw]
      have hu : IsUnit (fev.toRingHom (SymmetricAlgebra.ι K V w)) := by
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hfevw]
        exact isUnit_one
      set τ : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V :=
        Stacks.ProjPoint.point 𝒜 fev.toRingHom (SymmetricAlgebra.ι K V w) hf1 Nat.one_pos hu
        with hτ_def
      have hτsec : τ ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _ := by
        have h1 : τ ≫ AlgebraicGeometry.Proj.toSpecZero 𝒜 =
            Spec.map (CommRingCat.ofHom
              (fev.toRingHom.comp (algebraMap (𝒜 0) (SymmetricAlgebra K V)))) := by
          rw [hτ_def]
          exact Stacks.ProjPoint.point_comp_toSpecZero 𝒜 fev.toRingHom _ hf1 Nat.one_pos hu
        have hπ : AlgebraicGeometry.affineProjectiveBundle.π K V =
            AlgebraicGeometry.Proj.toSpecZero 𝒜 ≫
              Spec.map (SymmetricAlgebra.gradingZeroEquiv K V).toCommRingCatIso.hom := rfl
        rw [hπ, ← Category.assoc, h1, ← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext c
        simp [SymmetricAlgebra.gradingZeroEquiv, hfev_def]
      have hmem : ∀ (n : ℕ) (a : SymmetricAlgebra K V) (ha : a ∈ 𝒜 n),
          a ∈ (τ.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal ↔ fev a = 0 := by
        intro n a ha
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · obtain ⟨c, hc⟩ := (SymmetricAlgebra.algebraMap_bijective_gradingZero
            (R := K) (M := V)).2 ⟨a, ha⟩
          have ha_eq : a = algebraMap K (SymmetricAlgebra K V) c := by
            have h := congrArg Subtype.val hc
            simpa using h.symm
          have hfev_eq : fev a = c := by
            rw [ha_eq, fev.commutes]
            simp
          rw [hfev_eq, ha_eq]
          constructor
          · intro ha_mem
            by_contra hc0
            have hunit : IsUnit (algebraMap K (SymmetricAlgebra K V) c) :=
              (Units.mk0 c hc0).isUnit.map (algebraMap K (SymmetricAlgebra K V))
            have htop : (τ.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal = ⊤ :=
              Ideal.eq_top_of_isUnit_mem _ ha_mem hunit
            exact (τ.base (⊥ : PrimeSpectrum K)).isPrime.ne_top htop
          · intro hc0
            rw [hc0, map_zero]
            exact zero_mem _
        · have ha' : a ∈ 𝒜 (n • 1) := by simpa using ha
          have hiso : HomogeneousLocalization.Away.isLocalizationElem hf1 ha =
              HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha' := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk]
            simp
          have hψmk : Stacks.ProjPoint.awayEval 𝒜 fev.toRingHom (SymmetricAlgebra.ι K V w) hu
              (HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha') = fev a := by
            rw [Stacks.ProjPoint.awayEval_mk]
            have hunit : hu.unit = 1 := by
              apply Units.ext
              rw [IsUnit.unit_spec, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hfevw,
                Units.val_one]
            rw [hunit]
            simp
          set ψcat : CommRingCat.of (HomogeneousLocalization.Away 𝒜
              (SymmetricAlgebra.ι K V w)) ⟶ CommRingCat.of K :=
            CommRingCat.ofHom (Stacks.ProjPoint.awayEval 𝒜 fev.toRingHom
              (SymmetricAlgebra.ι K V w) hu) with hψcat_def
          have hqψ : (Spec.map ψcat ≫
                AlgebraicGeometry.Proj.awayι 𝒜 (SymmetricAlgebra.ι K V w) hf1
                  Nat.one_pos).base (⊥ : PrimeSpectrum K) =
              τ.base (⊥ : PrimeSpectrum K) := by
            simp [hτ_def, hψcat_def, Stacks.ProjPoint.point]
          have hpre := AlgebraicGeometry.Proj.awayι_preimage_basicOpen 𝒜 hf1 Nat.one_pos ha hn
          rw [hiso] at hpre
          have h1 : (τ.base (⊥ : PrimeSpectrum K)) ∈
                AlgebraicGeometry.Proj.basicOpen 𝒜 a ↔
              (Spec.map ψcat).base (⊥ : PrimeSpectrum K) ∈
                AlgebraicGeometry.Proj.awayι 𝒜 (SymmetricAlgebra.ι K V w) hf1
                    Nat.one_pos ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 a :=
            Iff.of_eq (congrArg (fun y => y ∈ AlgebraicGeometry.Proj.basicOpen 𝒜 a) hqψ.symm)
          have h2 : (HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha') ∈
                ((Spec.map ψcat).base (⊥ : PrimeSpectrum K)).asIdeal ↔
              ψcat.hom (HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha') = 0 := by
            change HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha' ∈
                Ideal.comap ψcat.hom (⊥ : PrimeSpectrum K).asIdeal ↔ _
            rw [Ideal.mem_comap, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
          have h4 : a ∉ (τ.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal ↔
              ψcat.hom (HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha') ≠ 0 := by
            rw [← AlgebraicGeometry.Proj.mem_basicOpen, h1, hpre]
            exact (PrimeSpectrum.mem_basicOpen _ _).trans (not_congr h2)
          have h5 : ψcat.hom (HomogeneousLocalization.Away.mk 𝒜 hf1 n a ha') = fev a := hψmk
          exact (not_iff_not.mp h4).trans (Iff.of_eq (congrArg (· = 0) h5))
      have hΦcomp : ∀ (n : ℕ) (a : SymmetricAlgebra K V) (ha : a ∈ 𝒜 n),
          Φpoly a = Polynomial.C (fev a) * Polynomial.X ^ n := by
        intro n a ha
        have ha' : a ∈ (LinearMap.range (SymmetricAlgebra.ι K V)) ^ n := ha
        induction ha' using Submodule.pow_induction_on_left' with
        | algebraMap r =>
          rw [Φpoly.commutes r, fev.commutes r]
          simp
        | add x y i hx hy ihx ihy =>
          simp only [map_add, ihx hx, ihy hy]
          rw [add_mul]
        | mem_mul m hm i x hx ihx =>
          obtain ⟨v, rfl⟩ := hm
          simp only [map_mul, hΦ_ι v, ihx hx, hfev_ι v, pow_succ']
          ring
      have hcoeff : ∀ (x : SymmetricAlgebra K V) (n : ℕ),
          (Φpoly x).coeff n =
            fev ((DirectSum.decompose 𝒜 x n : SymmetricAlgebra K V)) := by
        intro x n
        have hsum := DirectSum.sum_support_decompose 𝒜 x
        conv_lhs => rw [← hsum]
        rw [map_sum, Polynomial.finsetSum_coeff]
        by_cases hn : n ∈ DFinsupp.support (DirectSum.decompose 𝒜 x)
        · rw [Finset.sum_eq_single n]
          · simp [hΦcomp n _ (DirectSum.decompose 𝒜 x n).property]
          · intro i _ hine
            simp only [hΦcomp i _ (DirectSum.decompose 𝒜 x i).property,
              Polynomial.coeff_C_mul_X_pow]
            rw [if_neg (Ne.symm hine)]
          · intro hnot
            exact absurd hn hnot
        · have hcomp0 : ((DirectSum.decompose 𝒜 x n : SymmetricAlgebra K V)) = 0 := by
            have h0 : DirectSum.decompose 𝒜 x n = 0 :=
              DFinsupp.notMem_support_iff.mp hn
            rw [h0]
            rfl
          rw [hcomp0, map_zero, Finset.sum_eq_zero]
          intro i hi
          simp only [hΦcomp i _ (DirectSum.decompose 𝒜 x i).property,
            Polynomial.coeff_C_mul_X_pow]
          have hni : n ≠ i := fun h => hn (h.symm ▸ hi)
          rw [if_neg hni]
      have hkerτ : (τ.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.toIdeal =
          RingHom.ker Φpoly.toRingHom := by
        ext x
        simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [(τ.base (⊥ : PrimeSpectrum K)).asHomogeneousIdeal.isHomogeneous.mem_iff]
        constructor
        · intro hx
          apply Polynomial.ext_iff.mpr
          intro n
          rw [hcoeff x n, Polynomial.coeff_zero]
          exact (hmem n _ (DirectSum.decompose 𝒜 x n).property).mp (hx n)
        · intro hx n
          apply (hmem n _ (DirectSum.decompose 𝒜 x n).property).mpr
          rw [← hcoeff x n, hx, Polynomial.coeff_zero]
      refine ⟨⟨τ, hτsec⟩, ?_⟩
      have hrel : rel V ⟨τ, hτsec⟩ (Projectivization.mk K φ hφ) :=
        ⟨φ, hφ, rfl, by rw [← hΦ_def]; exact hkerτ⟩
      have hunique := (nativeProjective_point_to_dual_line K V ⟨τ, hτsec⟩).unique
        (hf ⟨τ, hτsec⟩) hrel
      rw [hunique, hp]
    exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩
  let e : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
        q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _} ≃
        Projectivization K (Module.Dual K V) := fun V =>
    Classical.choose (hconstruct V)
  have he (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (q : {q : Spec (CommRingCat.of K) ⟶ AlgebraicGeometry.affineProjectiveBundle K V //
        q ≫ AlgebraicGeometry.affineProjectiveBundle.π K V = 𝟙 _}) :
      rel V q (e V q) :=
    (Classical.choose_spec (hconstruct V)) q
  refine ⟨e, ?_⟩
  intro V _ _ _ q φ hφ
  refine ⟨?_, ?_⟩
  · constructor
    · intro heq
      rcases he V q with ⟨ψ, hψ, hline, hker⟩
      have hline' : Projectivization.mk K ψ hψ = Projectivization.mk K φ hφ :=
        hline.trans heq
      exact hker.trans (nativeProjective_kernel_rep_independent K V ψ φ hψ hφ hline')
    · intro hker
      have hchosen : rel V q (e V q) := he V q
      have hgiven : rel V q (Projectivization.mk K φ hφ) :=
        ⟨φ, hφ, rfl, hker⟩
      exact (nativeProjective_point_to_dual_line K V q).unique hchosen hgiven
  · intro v
    simp [SymmetricAlgebra.lift_ι_apply]

end HodgeAtoms
