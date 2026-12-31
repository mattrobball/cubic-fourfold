module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.LinearAlgebra.Dimension.Finrank

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A morphism `P¹_K ⟶ P^N_K` over `Spec K` pulling back `𝒪(1)` to `𝒪(1)` is induced by
linear forms `L_j` on `P¹_K`, through a surjective graded ring homomorphism sending `X_j` to
`L_j`. -/
theorem projectiveLineDegreeOneLinearForms
    (K : Type) [Field K] (N : ℕ)
    (h : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K))
    (hOver : h ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (hTwist : Nonempty
      ((Scheme.Modules.pullback h).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) 1) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin 2) K
    ∃ (L : Fin (N + 1) → ℬ 1)
      (ψ : 𝒜 →+*ᵍ ℬ)
      (hIrrel : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ),
      Function.Surjective ψ ∧
      (∀ c : K, ψ (MvPolynomial.C c) = MvPolynomial.C c) ∧
      (∀ j : Fin (N + 1), ψ (MvPolynomial.X j) = (L j : MvPolynomial (Fin 2) K)) ∧
      h = Proj.map ψ hIrrel := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K
  let ℬ := MvPolynomial.homogeneousSubmodule (Fin 2) K
  obtain ⟨α⟩ := hTwist
  -- Coordinate covers of Proj 𝒜 and Proj ℬ.
  have hCovPoly : ∀ (m : ℕ),
      ⨆ j : Fin m, Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin m) K) (MvPolynomial.X j) = ⊤ := by
    intro m
    apply TopologicalSpace.Opens.ext
    ext y
    simp only [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top,
      Set.mem_iUnion, Set.mem_univ, iff_true]
    by_contra hAll
    push Not at hAll
    apply y.not_irrelevant_le
    intro p hp
    have hcoeff0 : p.coeff 0 = 0 := by
      have h0 : GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin m) K) 0 p = 0 :=
        (HomogeneousIdeal.mem_irrelevant_iff _ p).1 hp
      have hproj : GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin m) K) 0 p =
          MvPolynomial.homogeneousComponent 0 p := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
        rw [map_sum]
        have hterm : ∀ k ∈ Finset.range (p.totalDegree + 1),
            GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin m) K) 0
              (MvPolynomial.homogeneousComponent k p) =
            if k = 0 then MvPolynomial.homogeneousComponent 0 p else 0 := by
          intro k _
          have hk : MvPolynomial.homogeneousComponent k p ∈
              MvPolynomial.homogeneousSubmodule (Fin m) K k :=
            (MvPolynomial.mem_homogeneousSubmodule k _).2
              (MvPolynomial.homogeneousComponent_isHomogeneous k p)
          by_cases hk0 : k = 0
          · subst hk0
            simp only [ite_true]
            rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same _ hk]
          · simp only [hk0, ite_false]
            rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne _ hk hk0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        simp
      have hcomp := congrArg (fun q : MvPolynomial (Fin m) K => q.coeff 0) (hproj.symm.trans h0)
      simpa [MvPolynomial.coeff_homogeneousComponent] using hcomp
    rw [p.as_sum]
    apply Ideal.sum_mem
    intro d hd
    have hd0 : d ≠ 0 := by
      intro h0
      subst h0
      exact (MvPolynomial.mem_support_iff.1 hd) hcoeff0
    obtain ⟨j, hj⟩ : ∃ j : Fin m, d j ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hd0 (Finsupp.ext h0)
    have hXj : MvPolynomial.X j ∈ y.asHomogeneousIdeal.toIdeal := by
      by_contra hnot
      exact hAll j hnot
    have hdvd : MvPolynomial.X j ∣ MvPolynomial.monomial d (p.coeff d) := by
      refine ⟨MvPolynomial.monomial (d - Finsupp.single j 1) (p.coeff d), ?_⟩
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))]
    rcases hdvd with ⟨r, hr⟩
    rw [hr]
    exact y.asHomogeneousIdeal.toIdeal.mul_mem_right r hXj
  have hCovA : ⨆ j : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X j) = ⊤ := hCovPoly (N + 1)
  have hCovB : ⨆ j : Fin 2, Proj.basicOpen ℬ (MvPolynomial.X j) = ⊤ := hCovPoly 2
  have _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj 𝒜).ringCatSheaf) (Proj.twistingSheaf 𝒜 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun j : Fin (N + 1) => MvPolynomial.X j)
      (fun j => MvPolynomial.isHomogeneous_X K j) hCovA 1
  have _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj ℬ).ringCatSheaf) (Proj.twistingSheaf ℬ 1) :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun j : Fin 2 => MvPolynomial.X j)
      (fun j => MvPolynomial.isHomogeneous_X K j) hCovB 1
  -- Step 1: Pull back the coordinate sections X_j of 𝒪_{P^N}(1) to global sections of 𝒪_{P^1}(1),
  -- and represent each as a linear form L_j ∈ ℬ 1.
  let x : Fin (N + 1) → Γ(Proj.twistingSheaf 𝒜 1, ⊤) := fun j =>
    Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl ⊤
      ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X K j⟩
  let t : Fin (N + 1) → Γ(Proj.twistingSheaf ℬ 1, ⊤) := fun j =>
    α.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
      (Proj.twistingSheaf 𝒜 1)).app ⊤ (x j))
  have hLinearForms : ∀ j : Fin (N + 1), ∃ L : ℬ 1,
      Proj.toTwistingSheaf ℬ (n := 1) (j := 1) rfl ⊤ L = t j := by
    let E := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun K (Fin 2))
    let fE : TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) →+*ᵍ ℬ :=
      ⟨E.toRingEquiv.toRingHom, fun h =>
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin 2 → K)
          (Pi.basisFun K (Fin 2)) _ _).2 h⟩
    let gE : ℬ →+*ᵍ TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K) :=
      ⟨E.symm.toRingEquiv.toRingHom, fun h =>
        (SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff K (Fin 2 → K)
          (Pi.basisFun K (Fin 2)) _ _).1 (by simpa [E, ← MvPolynomial.mem_homogeneousSubmodule] using h)⟩
    have hfE : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant _).map fE :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective fE E.surjective
    have hgE : HomogeneousIdeal.irrelevant _ ≤ (HomogeneousIdeal.irrelevant ℬ).map gE :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective gE E.symm.surjective
    intro j
    let sSym : Γ(Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) 1, ⊤) :=
      (Proj.twistingSheafMap gE hgE 1).app ⊤ (t j)
    obtain ⟨r, hr⟩ :=
      (TauCeti.SymmetricAlgebra.bijective_toTwistingSheaf_top (R := K) (M := Fin 2 → K)
        1 (Pi.basisFun K (Fin 2))).2 sSym
    refine ⟨⟨fE r, fE.map_mem r.2⟩, ?_⟩
    have h1 := Proj.comap_toTwistingSheaf fE hfE (U := ⊤) (V := ⊤) Set.Subset.rfl rfl r
    have h2 : (Proj.twistingSheafMap fE hfE 1).app ⊤
        (Proj.toTwistingSheaf _ (n := 1) (j := 1) rfl ⊤ r) =
        Proj.toTwistingSheaf ℬ (n := 1) (j := 1) rfl ⊤ ⟨fE r, fE.map_mem r.2⟩ := by
      rw [Proj.twistingSheafMap_app]
      exact h1
    rw [← h2, hr]
    have hcomp := Proj.twistingSheafMap_app_apply_of_eq_comp gE hgE fE hfE
      (GradedRingHom.id ℬ) (by simp) (GradedRingHom.ext fun z => (E.apply_symm_apply z).symm)
      1 ⊤ (t j)
    have hid := Proj.twistingSheafMap_app_apply_of_eq_id (GradedRingHom.id ℬ) (by simp) rfl
      1 ⊤ (t j)
    exact hcomp.symm.trans hid
  choose L hL using hLinearForms
  -- Step 2: Build the graded K-algebra homomorphism ψ : 𝒜 →+*ᵍ ℬ sending X_j ↦ L_j.
  let ψAlg : MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval (fun j => (L j : MvPolynomial (Fin 2) K))
  have hψHom : ∀ {n : ℕ} {p : MvPolynomial (Fin (N + 1)) K}, p ∈ 𝒜 n → ψAlg p ∈ ℬ n := by
    intro n p hp
    have h1 : MvPolynomial.IsHomogeneous p n := (MvPolynomial.mem_homogeneousSubmodule n p).1 hp
    rw [p.as_sum, map_sum]
    refine Submodule.sum_mem (ℬ n) fun m hm => ?_
    have hmn : ∑ j : Fin (N + 1), m j = n := by
      have hw : m.sum (fun _ c => c) = n := by
        simpa [Finsupp.weight_apply] using h1 (MvPolynomial.mem_support_iff.1 hm)
      rw [Finsupp.sum_fintype m (fun _ c => c) (fun _ => rfl)] at hw
      exact hw
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod : (∏ j : Fin (N + 1), (L j : MvPolynomial (Fin 2) K) ^ (m j)) ∈ ℬ n := by
      rw [← hmn]
      have hsub : ∀ s : Finset (Fin (N + 1)),
          (∏ j ∈ s, (L j : MvPolynomial (Fin 2) K) ^ (m j)) ∈ ℬ (∑ j ∈ s, m j) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty =>
          simpa using SetLike.one_mem_graded ℬ
        | @insert j s hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj]
          have hpow : (L j : MvPolynomial (Fin 2) K) ^ (m j) ∈ ℬ (m j) := by
            simpa using SetLike.pow_mem_graded (m j) (L j).2
          exact SetLike.mul_mem_graded hpow ih
      exact hsub Finset.univ
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem (ℬ n) (p.coeff m) hprod
  let ψ : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := ψAlg.toRingHom
      map_mem := fun {n p} hp => hψHom hp }
  -- Step 3: Show h⁻¹ D₊(X_j) = D₊(L_j) and hence ⨆ j, D₊(L_j) = ⊤.
  have hNonvanA : ∀ j : Fin (N + 1),
      (Proj.twistingSheaf 𝒜 1).nonvanishingLocus (x j) = Proj.basicOpen 𝒜 (MvPolynomial.X j) :=
    fun j => Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun k : Fin (N + 1) => MvPolynomial.X k) (fun k => MvPolynomial.isHomogeneous_X K k) hCovA
      1 ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X K j⟩
  have hNonvanB : ∀ j : Fin (N + 1),
      (Proj.twistingSheaf ℬ 1).nonvanishingLocus (t j) = Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K) := by
    intro j
    rw [← hL j]
    exact Proj.twistingSheaf.nonvanishingLocus_toTwistingSheaf
      (fun k : Fin 2 => MvPolynomial.X k) (fun k => MvPolynomial.isHomogeneous_X K k) hCovB 1 (L j)
  have hNonvanIso : ∀ (j : Fin (N + 1)),
      ((Scheme.Modules.pullback h).obj (Proj.twistingSheaf 𝒜 1)).nonvanishingLocus
          (((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
            (Proj.twistingSheaf 𝒜 1)).app ⊤ (x j)) =
        (Proj.twistingSheaf ℬ 1).nonvanishingLocus (t j) := by
    intro j
    have _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj ℬ).ringCatSheaf)
        ((Scheme.Modules.pullback h).obj (Proj.twistingSheaf 𝒜 1)) :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
        ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ |>.property
    exact (Scheme.Modules.nonvanishingLocus_hom_app α _).symm
  have hPreimage : ∀ j : Fin (N + 1),
      h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) = Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K) := by
    intro j
    have _ : TauCeti.SheafOfModules.IsInvertible (R := (Proj ℬ).ringCatSheaf)
        ((Scheme.Modules.pullback h).obj (Proj.twistingSheaf 𝒜 1)) :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
        ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ |>.property
    apply le_antisymm
    · rw [← hNonvanA j, ← hNonvanB j, ← hNonvanIso j]
      exact HodgeAtoms.le_nonvanishingLocus_pullback_unit h (Proj.twistingSheaf 𝒜 1) (x j)
    · have hcovH : ⨆ k : Fin (N + 1), h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X k) = ⊤ := by
        calc ⨆ k : Fin (N + 1), h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X k)
            = h ⁻¹ᵁ (⨆ k : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X k)) := by ext y; simp
          _ = h ⁻¹ᵁ ⊤ := by rw [hCovA]
          _ = ⊤ := rfl
      calc Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K)
          = ⊤ ⊓ Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K) := (top_inf_eq _).symm
        _ = (⨆ k : Fin (N + 1), h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X k)) ⊓
              Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K) := by rw [hcovH]
        _ = ⨆ k : Fin (N + 1), (h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X k) ⊓
              Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K)) := iSup_inf_eq _ _
        _ ≤ h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) := by
          refine iSup_le fun k => ?_
          rw [← hNonvanA k, ← hNonvanA j, ← hNonvanB j, ← hNonvanIso j]
          exact HodgeAtoms.inf_nonvanishingLocus_pullback_unit_le h (Proj.twistingSheaf 𝒜 1) (x j) (x k)
  have hCovL : ⨆ j : Fin (N + 1), Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K) = ⊤ := by
    calc ⨆ j : Fin (N + 1), Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K)
        = ⨆ j : Fin (N + 1), h ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X j) := by
          simp_rw [hPreimage]
      _ = h ⁻¹ᵁ (⨆ j : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X j)) := by
          ext y; simp
      _ = h ⁻¹ᵁ ⊤ := by rw [hCovA]
      _ = ⊤ := rfl
  -- Step 4: Since ⨆ j, D₊(L_j) = ⊤ on P¹_K, the linear forms L_j span ℬ 1, so ψ is surjective.
  have hSpan : Submodule.span K (Set.range L) = ⊤ := by
    -- Basis of ℬ 1 given by X 0 and X 1.
    let eB : (Fin 2 → K) ≃ₗ[K] ℬ 1 :=
      { toFun := fun v =>
          ⟨v 0 • MvPolynomial.X 0 + v 1 • MvPolynomial.X 1,
            Submodule.add_mem _
              (Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X K 0))
              (Submodule.smul_mem _ _ (MvPolynomial.isHomogeneous_X K 1))⟩
        map_add' := fun v w => Subtype.ext (by simp [add_smul]; abel)
        map_smul' := fun c v => Subtype.ext (by simp [smul_add, mul_smul])
        invFun := fun q => fun i => (q : MvPolynomial (Fin 2) K).coeff (Finsupp.single i 1)
        left_inv := fun v => by
          ext i
          fin_cases i <;> simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
        right_inv := fun q => by
          apply Subtype.ext
          ext d
          have hq : MvPolynomial.IsHomogeneous (q : MvPolynomial (Fin 2) K) 1 :=
            (MvPolynomial.mem_homogeneousSubmodule 1 _).1 q.2
          by_cases hd : d.sum (fun _ k => k) = 1
          · have hcases : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 := by
              have hsum : d 0 + d 1 = 1 := by
                have := Finsupp.sum_fintype d (fun _ k => k) (fun _ => rfl)
                simpa [Fin.sum_univ_two] using this.symm.trans hd
              rcases Nat.eq_zero_or_pos (d 0) with h0 | h0
              · right
                ext i; fin_cases i <;> simp <;> omega
              · left
                ext i; fin_cases i <;> simp <;> omega
            rcases hcases with rfl | rfl <;> simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff]
          · have hq0 : (q : MvPolynomial (Fin 2) K).coeff d = 0 := by
              by_contra hne
              exact hd (by simpa [Finsupp.weight_apply] using hq hne)
            have h0 : d ≠ Finsupp.single 0 1 := fun h => hd (by simp [h])
            have h1 : d ≠ Finsupp.single 1 1 := fun h => hd (by simp [h])
            simp [hq0, MvPolynomial.coeff_X, h0.symm, h1.symm] }
    have hFin2 : Module.finrank K (ℬ 1) = 2 := by
      rw [← eB.finrank_eq, Module.finrank_fin_fun]
    by_contra hNeTop
    let W : Submodule K (ℬ 1) := Submodule.span K (Set.range L)
    have hLt : Module.finrank K W < 2 := lt_of_lt_of_eq (Submodule.finrank_lt hNeTop) hFin2
    have hExQ : ∃ q : ℬ 1, q ≠ 0 ∧ ∀ j : Fin (N + 1), ∃ c : K, L j = c • q := by
      by_cases hW0 : W = ⊥
      · refine ⟨⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X K 0⟩, ?_, fun j => ⟨0, ?_⟩⟩
        · intro h0
          exact MvPolynomial.X_ne_zero 0 (congrArg Subtype.val h0)
        · have hj : L j ∈ W := Submodule.subset_span ⟨j, rfl⟩
          rw [hW0, Submodule.mem_bot] at hj
          simp [hj]
      · obtain ⟨q, hqW, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
        have hSpanQ : Submodule.span K ({q} : Set (ℬ 1)) = W := by
          apply Submodule.eq_of_le_of_finrank_eq
          · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 hqW)
          · have h1 : Module.finrank K (Submodule.span K ({q} : Set (ℬ 1))) = 1 :=
              finrank_span_singleton hq0
            have hWpos : 0 < Module.finrank K W :=
              Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨q, hqW⟩, fun h => hq0 (congrArg Subtype.val h)⟩
            omega
        refine ⟨q, hq0, fun j => ?_⟩
        have hj : L j ∈ Submodule.span K ({q} : Set (ℬ 1)) := by
          rw [hSpanQ]
          exact Submodule.subset_span ⟨j, rfl⟩
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hj
        exact ⟨c, hc.symm⟩
    rcases hExQ with ⟨q, hq0, hLq⟩
    -- Every D₊(L j) ≤ D₊(q), so D₊(q) = ⊤.
    have hDqTop : Proj.basicOpen ℬ (q : MvPolynomial (Fin 2) K) = ⊤ := by
      apply top_unique
      rw [← hCovL]
      refine iSup_le fun j => ?_
      rcases hLq j with ⟨c, hcj⟩
      intro y hy
      change (q : MvPolynomial (Fin 2) K) ∉ y.asHomogeneousIdeal.toIdeal
      intro hqy
      apply hy
      change (L j : MvPolynomial (Fin 2) K) ∈ y.asHomogeneousIdeal.toIdeal
      rw [hcj, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
      exact y.asHomogeneousIdeal.toIdeal.mul_mem_left (MvPolynomial.C c) hqy
    -- Construct a homogeneous prime ideal y ∈ Proj ℬ containing q (at [-b : a]).
    let a : K := eB.symm q 0
    let b : K := eB.symm q 1
    have hqab : (q : MvPolynomial (Fin 2) K) = a • MvPolynomial.X 0 + b • MvPolynomial.X 1 :=
      congrArg Subtype.val (eB.apply_symm_apply q).symm
    have hab0 : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hq0
      apply Subtype.ext
      rw [hqab, h0.1, h0.2]
      simp
    let evHom : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K :=
      MvPolynomial.aeval (![Polynomial.C (-b) * Polynomial.X, Polynomial.C a * Polynomial.X])
    let ev : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval (![-b, a])
    have hevHom_monomial : ∀ (d : Fin 2 →₀ ℕ) (c : K),
        evHom (MvPolynomial.monomial d c) =
          Polynomial.C (ev (MvPolynomial.monomial d c)) * Polynomial.X ^ (d 0 + d 1) := by
      intro d c
      rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
      simp only [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_pow, ← map_pow, Polynomial.algebraMap_eq, Algebra.algebraMap_self,
        RingHom.id_apply, pow_add, map_mul]
      ring
    have hevHom_coeff : ∀ (p : MvPolynomial (Fin 2) K) (n : ℕ),
        (evHom p).coeff n = ev (MvPolynomial.homogeneousComponent n p) := by
      intro p n
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      change (Polynomial.lcoeff K n) (∑ x ∈ p.support, evHom (MvPolynomial.monomial x (p.coeff x))) = _
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply]
      rw [MvPolynomial.homogeneousComponent_apply, map_sum]
      have hterm : ∀ d ∈ p.support,
          (evHom (MvPolynomial.monomial d (p.coeff d))).coeff n =
            if d.sum (fun _ k => k) = n then ev (MvPolynomial.monomial d (p.coeff d)) else 0 := by
        intro d _
        have hsum : d.sum (fun _ k => k) = d 0 + d 1 := by
          simpa [Fin.sum_univ_two] using Finsupp.sum_fintype d (fun _ k => k) (fun _ => rfl)
        by_cases hdn : d 0 + d 1 = n
        · simp [hevHom_monomial, hsum, hdn]
        · have hdn' : n ≠ d 0 + d 1 := Ne.symm hdn
          simp [hevHom_monomial, hsum, hdn, hdn']
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      rfl
    let I : HomogeneousIdeal ℬ :=
      ⟨RingHom.ker evHom.toRingHom, fun n p hp => by
        change evHom (DirectSum.decompose ℬ p n : MvPolynomial (Fin 2) K) = 0
        have hcomp : (DirectSum.decompose ℬ p n : MvPolynomial (Fin 2) K) =
            MvPolynomial.homogeneousComponent n p := by
          change GradedRing.proj ℬ n p = MvPolynomial.homogeneousComponent n p
          conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
          rw [map_sum]
          have hterm : ∀ k ∈ Finset.range (p.totalDegree + 1),
              GradedRing.proj ℬ n (MvPolynomial.homogeneousComponent k p) =
                if k = n then MvPolynomial.homogeneousComponent n p else 0 := by
            intro k _
            have hk : MvPolynomial.homogeneousComponent k p ∈ ℬ k :=
              (MvPolynomial.mem_homogeneousSubmodule k _).2
                (MvPolynomial.homogeneousComponent_isHomogeneous k p)
            by_cases hkn : k = n
            · subst hkn
              simp only [ite_true]
              rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same ℬ hk]
            · simp only [hkn, ite_false]
              rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne ℬ hk hkn]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          split_ifs with hn
          · rfl
          · simp only [Finset.mem_range] at hn
            exact (MvPolynomial.homogeneousComponent_eq_zero n p (by omega)).symm
        rw [hcomp]
        ext m
        rw [hevHom_coeff, Polynomial.coeff_zero]
        have hzero : ev (MvPolynomial.homogeneousComponent n p) = 0 := by
          rw [← hevHom_coeff p n]
          exact congrArg (fun f : Polynomial K => f.coeff n) hp
        by_cases hmn : m = n
        · subst hmn
          have hidem : MvPolynomial.homogeneousComponent m (MvPolynomial.homogeneousComponent m p) =
              MvPolynomial.homogeneousComponent m p := by
            ext d
            by_cases hd : d.degree = m <;> simp [MvPolynomial.coeff_homogeneousComponent, hd]
          rw [hidem, hzero]
        · have hdisj : MvPolynomial.homogeneousComponent m (MvPolynomial.homogeneousComponent n p) = 0 := by
            ext d
            simp only [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
            split_ifs with h1 h2
            · exact absurd (h1.symm.trans h2) hmn
            · rfl
            · rfl
          rw [hdisj, map_zero]⟩
    have hNotIrrel : ¬ HomogeneousIdeal.irrelevant ℬ ≤ I := by
      intro hle
      have hXinIrrel : ∀ i : Fin 2, MvPolynomial.X i ∈ HomogeneousIdeal.irrelevant ℬ := by
        intro i
        rw [HomogeneousIdeal.mem_irrelevant_iff]
        change (DirectSum.decompose ℬ (MvPolynomial.X i : MvPolynomial (Fin 2) K) 0 :
          MvPolynomial (Fin 2) K) = 0
        rw [DirectSum.decompose_of_mem_ne ℬ (MvPolynomial.isHomogeneous_X K i) (by decide : 1 ≠ 0)]
      rcases hab0 with ha0 | hb0
      · have hmem : evHom (MvPolynomial.X (1 : Fin 2)) = 0 := hle (hXinIrrel 1)
        have hval : evHom (MvPolynomial.X (1 : Fin 2)) = Polynomial.C a * Polynomial.X := by
          simp [evHom]
        rw [hval] at hmem
        have := congrArg (fun f : Polynomial K => f.coeff 1) hmem
        simp [ha0] at this
      · have hmem : evHom (MvPolynomial.X (0 : Fin 2)) = 0 := hle (hXinIrrel 0)
        have hval : evHom (MvPolynomial.X (0 : Fin 2)) = Polynomial.C (-b) * Polynomial.X := by
          simp [evHom]
        rw [hval] at hmem
        have := congrArg (fun f : Polynomial K => f.coeff 1) hmem
        simp [hb0] at this
    let y : ProjectiveSpectrum ℬ := ⟨I, RingHom.ker_isPrime evHom.toRingHom, hNotIrrel⟩
    have hyIn : y ∈ Proj.basicOpen ℬ (q : MvPolynomial (Fin 2) K) := by
      rw [hDqTop]; trivial
    apply hyIn
    change evHom (q : MvPolynomial (Fin 2) K) = 0
    rw [hqab, map_add, map_smul, map_smul]
    simp only [evHom, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Algebra.smul_def, Polynomial.algebraMap_eq, Polynomial.C_neg]
    ring
  have hSurj : Function.Surjective ψ := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      change ψAlg (MvPolynomial.C c) = MvPolynomial.C c
      simp [ψAlg]
    | add p₁ p₂ h₁ h₂ =>
      rcases h₁ with ⟨a₁, rfl⟩
      rcases h₂ with ⟨a₂, rfl⟩
      exact ⟨a₁ + a₂, map_add ψ a₁ a₂⟩
    | mul_X p i hp =>
      rcases hp with ⟨a, rfl⟩
      have hXi : (⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X K i⟩ : ℬ 1) ∈
          Submodule.span K (Set.range L) := by rw [hSpan]; trivial
      have hXiRange : ∃ b : MvPolynomial (Fin (N + 1)) K, ψ b = MvPolynomial.X i := by
        refine Submodule.span_induction
          (p := fun (u : ℬ 1) _ => ∃ b : MvPolynomial (Fin (N + 1)) K, ψ b = (u : MvPolynomial (Fin 2) K))
          ?_ ?_ ?_ ?_ hXi
        · rintro _ ⟨j, rfl⟩
          exact ⟨MvPolynomial.X j, by simp [ψ, ψAlg]⟩
        · exact ⟨0, map_zero ψ⟩
        · rintro u v _ _ ⟨bu, hbu⟩ ⟨bv, hbv⟩
          exact ⟨bu + bv, by rw [map_add, hbu, hbv]; rfl⟩
        · rintro c u _ ⟨bu, hbu⟩
          exact ⟨MvPolynomial.C c * bu, by
            change ψAlg (MvPolynomial.C c * bu) = c • (u : MvPolynomial (Fin 2) K)
            rw [map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
              one_mul]
            exact congrArg (c • ·) hbu⟩
      rcases hXiRange with ⟨b, hb⟩
      exact ⟨a * b, by rw [map_mul, hb]⟩
  have hIrrel : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective ψ hSurj
  -- Step 5: Show h = Proj.map ψ hIrrel by checking on the affine charts D₊(L_j) → D₊(X_j).
  have hEq : h = Proj.map ψ hIrrel := by
    let U : Fin (N + 1) → (Proj ℬ).Opens := fun j =>
      Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K)
    suffices hChart : ∀ j : Fin (N + 1), (U j).ι ≫ h = (U j).ι ≫ Proj.map ψ hIrrel by
      rw [← cancel_epi (Scheme.topIso (Proj ℬ)).hom, ← cancel_epi (Scheme.isoOfEq (Proj ℬ) hCovL).hom]
      refine (Scheme.Opens.iSupOpenCover U).hom_ext _ _ fun j => ?_
      have hιU : (Scheme.Opens.iSupOpenCover U).f j ≫ (Scheme.isoOfEq (Proj ℬ) hCovL).hom ≫
          (Scheme.topIso (Proj ℬ)).hom = (U j).ι := by
        change (Proj ℬ).homOfLE (le_iSup U j) ≫ (Scheme.isoOfEq (Proj ℬ) hCovL).hom ≫
          (Scheme.topIso (Proj ℬ)).hom = (U j).ι
        rw [Scheme.topIso_hom, Scheme.isoOfEq_hom_ι, Scheme.homOfLE_ι]
      simp only [reassoc_of% hιU]
      exact hChart j
    intro j
    have hXmem : ∀ k : Fin (N + 1), (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) K) ∈ 𝒜 1 :=
      fun k => (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X K k)
    let V : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (MvPolynomial.X j)
    have hU : U j ≤ h ⁻¹ᵁ V := (hPreimage j).ge
    have hψXj : ψ (MvPolynomial.X j) = (L j : MvPolynomial (Fin 2) K) := by
      simp [ψ, ψAlg]
    have hUψ : U j ≤ (Proj.map ψ hIrrel) ⁻¹ᵁ V := by
      rw [Proj.map_preimage_basicOpen, hψXj]
    rw [← Scheme.Hom.resLE_comp_ι h hU, ← Scheme.Hom.resLE_comp_ι (Proj.map ψ hIrrel) hUψ]
    congr 1
    let eV := Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X j) (hXmem j) Nat.one_pos
    rw [← cancel_mono eV.hom]
    have _ : IsIso (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j)))).toSpecΓ := by
      rw [← SpecMap_ΓSpecIso_hom]
      infer_instance
    rw [← cancel_mono (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j)))).toSpecΓ,
      Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality]
    congr 2
    -- Show equality of ring homs into Γ(U j, ⊤), equivalently after cancelling ΓSpecIso and topIso.
    have hAppEq :
        Proj.awayToSection 𝒜 (MvPolynomial.X j) ≫ h.appLE V (U j) hU =
          Proj.awayToSection 𝒜 (MvPolynomial.X j) ≫ (Proj.map ψ hIrrel).appLE V (U j) hUψ := by
      ext z
      dsimp only [CommRingCat.hom_comp, RingHom.comp_apply]
      -- Define the degree-1 generators r_k = X_k / X_j in Away 𝒜 (X_j).
      let r : Fin (N + 1) → HomogeneousLocalization.Away 𝒜 (MvPolynomial.X j) := fun k =>
        HomogeneousLocalization.Away.mk 𝒜 (hXmem j) 1 (MvPolynomial.X k)
          (by simpa only [smul_eq_mul, mul_one] using hXmem k)
      -- (1) Agreement on constants c ∈ K.
      have hConst : ∀ c : K,
          h.appLE V (U j) hU (Proj.awayToSection 𝒜 (MvPolynomial.X j)
            (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X j))
              (algebraMap K (𝒜 0) c))) =
          (Proj.map ψ hIrrel).appLE V (U j) hUψ (Proj.awayToSection 𝒜 (MvPolynomial.X j)
            (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X j))
              (algebraMap K (𝒜 0) c))) := by
        intro c
        have hA : (Proj.toSpecCoeff 𝒜).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv c) =
            Proj.awayToSection 𝒜 (MvPolynomial.X j)
              (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X j))
                (algebraMap K (𝒜 0) c)) := by
          rw [Proj.toSpecCoeff_def,
            ← Scheme.Hom.appLE_comp_appLE (Proj.toSpecZero 𝒜)
              (Spec.map (CommRingCat.ofHom (algebraMap K (𝒜 0)))) ⊤ ⊤ V le_top le_top]
          simp only [CommRingCat.hom_comp, RingHom.comp_apply]
          have hSpec : (Spec.map (CommRingCat.ofHom (algebraMap K (𝒜 0)))).appLE ⊤ ⊤ le_top
              ((Scheme.ΓSpecIso (.of K)).inv c) =
              (Scheme.ΓSpecIso (.of (𝒜 0))).inv (algebraMap K (𝒜 0) c) := by
            have hEqTop : (Spec.map (CommRingCat.ofHom (algebraMap K (𝒜 0)))).appLE ⊤ ⊤ le_top =
                (Spec.map (CommRingCat.ofHom (algebraMap K (𝒜 0)))).appTop :=
              Scheme.Hom.appLE_eq_app _
            rw [hEqTop]
            exact (congrFun (congrArg DFunLike.coe
              (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
                (CommRingCat.ofHom (algebraMap K (𝒜 0)))))) c).symm
          rw [hSpec, Proj.toSpecZero_appLE_basicOpen 𝒜 (hXmem j) Nat.one_pos]
          simp
        have hOverψ : Proj.map ψ hIrrel ≫ Proj.toSpecCoeff 𝒜 = Proj.toSpecCoeff ℬ :=
          Proj.map_toSpecCoeff 𝒜 ψ hIrrel fun r₀ => Subtype.ext (by
            change ψAlg (MvPolynomial.C r₀) = MvPolynomial.C r₀
            simp [ψAlg])
        have hComp : h.appLE V (U j) hU ((Proj.toSpecCoeff 𝒜).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv c)) =
            (Proj.toSpecCoeff ℬ).appLE ⊤ (U j) le_top ((Scheme.ΓSpecIso (.of K)).inv c) := by
          have := Scheme.Hom.appLE_comp_appLE h (Proj.toSpecCoeff 𝒜) ⊤ V (U j) le_top hU
          rw [hOver] at this
          exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom this)) _
        have hCompψ : (Proj.map ψ hIrrel).appLE V (U j) hUψ
            ((Proj.toSpecCoeff 𝒜).appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv c)) =
            (Proj.toSpecCoeff ℬ).appLE ⊤ (U j) le_top ((Scheme.ΓSpecIso (.of K)).inv c) := by
          have := Scheme.Hom.appLE_comp_appLE (Proj.map ψ hIrrel) (Proj.toSpecCoeff 𝒜) ⊤ V (U j) le_top hUψ
          rw [hOverψ] at this
          exact congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom this)) _
        rw [← hA, hComp, hCompψ]
      -- (2) Agreement on degree-1 ratios r k = X k / X j.
      have hGen : ∀ k : Fin (N + 1),
          h.appLE V (U j) hU (Proj.awayToSection 𝒜 (MvPolynomial.X j) (r k)) =
          (Proj.map ψ hIrrel).appLE V (U j) hUψ (Proj.awayToSection 𝒜 (MvPolynomial.X j) (r k)) := by
        let Φ : Γ(Proj.twistingSheaf 𝒜 1, V) → Γ(Proj.twistingSheaf ℬ 1, U j) :=
          fun s => α.hom.app (U j) (h.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) V (U j) hU s)
        have hΦsmul : ∀ (a : Γ(Proj 𝒜, V)) (s : Γ(Proj.twistingSheaf 𝒜 1, V)),
            Φ (a • s) = (h.appLE V (U j) hU a) • Φ s := by
          intro a s
          dsimp only [Φ]
          rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul]
        have hΦsec : ∀ k : Fin (N + 1),
            Φ (Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl V ⟨MvPolynomial.X k, hXmem k⟩) =
              Proj.toTwistingSheaf ℬ (n := 1) (j := 1) rfl (U j) (L k) := by
          intro k
          dsimp only [Φ]
          have hresA : Proj.toTwistingSheaf 𝒜 (n := 1) (j := 1) rfl V
              ⟨MvPolynomial.X k, hXmem k⟩ =
              (Proj.twistingSheaf 𝒜 1).presheaf.map (homOfLE le_top).op (x k) := rfl
          have hUtop : U j ≤ h ⁻¹ᵁ ⊤ := fun _ _ => trivial
          rw [hresA, Scheme.Hom.pullbackSectionsLE_map h (Proj.twistingSheaf 𝒜 1) ⊤ (U j) hUtop
            (homOfLE le_top) hU (x k), Scheme.Hom.pullbackSectionsLE_apply]
          have hnat := PresheafOfModules.naturality_apply α.hom.val (homOfLE hUtop).op
            (h.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ (x k))
          refine Eq.trans hnat ?_
          have ht : (α.hom.val.app (Opposite.op (h ⁻¹ᵁ ⊤)))
              (h.pullbackSections (Proj.twistingSheaf 𝒜 1) ⊤ (x k)) = t k := by
            rw [Scheme.Hom.pullbackSections_apply]
            rfl
          rw [ht, ← hL k]
          rfl
        have hChart : Φ (Proj.twistingSheaf.chartGenerator ((1 : ℕ) : ℤ) (MvPolynomial.X j)
              (hXmem j) (Proj.basicOpen 𝒜 (MvPolynomial.X j)) le_rfl) =
            Proj.twistingSheaf.chartGenerator ((1 : ℕ) : ℤ) (L j : MvPolynomial (Fin 2) K)
              (L j).2 (Proj.basicOpen ℬ (L j : MvPolynomial (Fin 2) K)) le_rfl := by
          have hj := hΦsec j
          rw [Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1
              ⟨MvPolynomial.X j, hXmem j⟩ (hXmem j),
            Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 (L j) (L j).2] at hj
          have hrj : r j = 1 := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
            simp [pow_one]
          have hLj : HomogeneousLocalization.Away.mk ℬ (L j).2 1 (L j : MvPolynomial (Fin 2) K)
              (by simpa only [smul_eq_mul, mul_one] using (L j).2) = 1 := by
            apply HomogeneousLocalization.val_injective
            rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_one]
            simp [pow_one]
          change Φ ((Proj.awayToSection 𝒜 (MvPolynomial.X j) (r j)) • _) =
            (Proj.awayToSection ℬ (L j : MvPolynomial (Fin 2) K)
              (HomogeneousLocalization.Away.mk ℬ (L j).2 1 (L j : MvPolynomial (Fin 2) K) _)) • _ at hj
          simpa [hrj, hLj] using hj
        intro k
        have hk := hΦsec k
        rw [Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1
            ⟨MvPolynomial.X k, hXmem k⟩ (hXmem j),
          Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 (L k) (L j).2,
          hΦsmul, hChart] at hk
        have hk' :
            Proj.twistingSheaf.chartSectionsLinearEquiv ((1 : ℕ) : ℤ) (L j : MvPolynomial (Fin 2) K)
              (L j).2 (U j) le_rfl
              (h.appLE V (U j) hU (Proj.awayToSection 𝒜 (MvPolynomial.X j) (r k))) =
            Proj.twistingSheaf.chartSectionsLinearEquiv ((1 : ℕ) : ℤ) (L j : MvPolynomial (Fin 2) K)
              (L j).2 (U j) le_rfl
              (Proj.awayToSection ℬ (L j : MvPolynomial (Fin 2) K)
                (HomogeneousLocalization.Away.mk ℬ (L j).2 1 (L k : MvPolynomial (Fin 2) K)
                  (by simpa only [smul_eq_mul, mul_one] using (L k).2))) := by
          rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
            Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
          exact hk
        have hEqSec : h.appLE V (U j) hU (Proj.awayToSection 𝒜 (MvPolynomial.X j) (r k)) =
            Proj.awayToSection ℬ (L j : MvPolynomial (Fin 2) K)
              (HomogeneousLocalization.Away.mk ℬ (L j).2 1 (L k : MvPolynomial (Fin 2) K)
                (by simpa only [smul_eq_mul, mul_one] using (L k).2)) :=
          (Proj.twistingSheaf.chartSectionsLinearEquiv ((1 : ℕ) : ℤ) (L j : MvPolynomial (Fin 2) K)
            (L j).2 (U j) le_rfl).injective hk'
        rw [hEqSec]
        apply Subtype.ext
        funext y
        apply HomogeneousLocalization.val_injective
        have h1 := Proj.awayToSection_comp_appLE ψ hIrrel (hXmem j)
        have hz := congrFun (congrArg DFunLike.coe (congrArg CommRingCat.Hom.hom h1)) (r k)
        dsimp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hz
        have hy : y.val ∈ Proj.basicOpen ℬ (ψ (MvPolynomial.X j)) := by
          change ψ (MvPolynomial.X j) ∉ y.val.asHomogeneousIdeal
          rw [hψXj]
          exact y.property
        have hval := congrArg (fun s : Γ(Proj ℬ, Proj.basicOpen ℬ (ψ (MvPolynomial.X j))) =>
          (s.val ⟨y.val, hy⟩).val) hz
        have hψXk : ψ (MvPolynomial.X k) = (L k : MvPolynomial (Fin 2) K) := by
          simp [ψ, ψAlg]
        refine Eq.trans ?_ (hval.symm.trans rfl)
        have hmap : HomogeneousLocalization.Away.map ψ (MvPolynomial.X j) (r k) =
            HomogeneousLocalization.Away.mk ℬ (Graded.map_mem ψ (hXmem j)) 1
              (ψ (MvPolynomial.X k))
              (by simpa only [smul_eq_mul, mul_one] using Graded.map_mem ψ (hXmem k)) := by
          apply HomogeneousLocalization.val_injective
          simp [r, HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.Away.val_mk]
        rw [hmap]
        erw [Proj.val_awayToSection_mk_apply, Proj.val_awayToSection_mk_apply]
        simp [hψXk, hψXj]
      -- (3) Express arbitrary z ∈ Away 𝒜 (X j) in terms of constants and r_k.
      obtain ⟨d, p, hp, rfl⟩ := z.mk_surjective 𝒜 (hXmem j)
      have hpHom : MvPolynomial.IsHomogeneous p d := by
        simpa [𝒜, MvPolynomial.mem_homogeneousSubmodule, smul_eq_mul, mul_one] using hp
      have hzDecomp :
          HomogeneousLocalization.Away.mk 𝒜 (hXmem j) d p hp =
            ∑ m ∈ p.support,
              HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X j))
                (algebraMap K (𝒜 0) (p.coeff m)) *
              ∏ k : Fin (N + 1), (r k) ^ (m k) := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.Away.val_mk, ← HomogeneousLocalization.algebraMap_apply, map_sum]
        simp_rw [HomogeneousLocalization.algebraMap_apply]
        have hterm : ∀ m ∈ p.support,
            (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X j))
                (algebraMap K (𝒜 0) (p.coeff m)) *
              ∏ k : Fin (N + 1), (r k) ^ (m k)).val =
            Localization.mk (MvPolynomial.monomial m (p.coeff m))
              (⟨(MvPolynomial.X j) ^ d, ⟨d, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K)) := by
          intro m hm
          have hmd : ∑ k : Fin (N + 1), m k = d := by
            have hw : m.sum (fun _ c => c) = d := by
              simpa [Finsupp.weight_apply] using hpHom (MvPolynomial.mem_support_iff.1 hm)
            rwa [Finsupp.sum_fintype m (fun _ c => c) (fun _ => rfl)] at hw
          rw [HomogeneousLocalization.val_mul]
          have hprodVal : (∏ k : Fin (N + 1), r k ^ m k).val = ∏ k : Fin (N + 1), (r k ^ m k).val := by
            rw [← HomogeneousLocalization.algebraMap_apply, map_prod]
            simp_rw [HomogeneousLocalization.algebraMap_apply]
          rw [hprodVal]
          have hprod : (∏ k : Fin (N + 1), ((r k) ^ (m k)).val) =
              Localization.mk (∏ k : Fin (N + 1), (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) K) ^ (m k))
                (⟨(MvPolynomial.X j) ^ d, ⟨d, rfl⟩⟩ :
                  Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K)) := by
            have hpow : ∀ k : Fin (N + 1), ((r k) ^ (m k)).val =
                Localization.mk ((MvPolynomial.X k : MvPolynomial (Fin (N + 1)) K) ^ (m k))
                  (⟨(MvPolynomial.X j) ^ (m k), ⟨m k, rfl⟩⟩ :
                    Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K)) := fun k => by
              rw [HomogeneousLocalization.val_pow, HomogeneousLocalization.Away.val_mk,
                Localization.mk_pow]
              congr 1; simp
            simp_rw [hpow]
            have hprod_mk : ∀ (s : Finset (Fin (N + 1))),
                (∏ k ∈ s, Localization.mk ((MvPolynomial.X k : MvPolynomial (Fin (N + 1)) K) ^ (m k))
                  (⟨(MvPolynomial.X j) ^ (m k), ⟨m k, rfl⟩⟩ :
                    Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K))) =
                Localization.mk (∏ k ∈ s, (MvPolynomial.X k : MvPolynomial (Fin (N + 1)) K) ^ (m k))
                  (∏ k ∈ s, (⟨(MvPolynomial.X j) ^ (m k), ⟨m k, rfl⟩⟩ :
                    Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K))) := by
              intro s
              classical
              induction s using Finset.induction_on with
              | empty => simp [Localization.mk_one]
              | @insert k s hk ih =>
                rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.prod_insert hk, ih,
                  Localization.mk_mul]
            rw [hprod_mk]
            apply Localization.mk_eq_mk_iff.mpr
            apply Localization.r_of_eq
            have hden : (∏ k : Fin (N + 1), (⟨(MvPolynomial.X j) ^ (m k), ⟨m k, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K))).val =
                (MvPolynomial.X j) ^ d := by
              change (Submonoid.subtype _) (∏ k : Fin (N + 1), (⟨(MvPolynomial.X j) ^ (m k), ⟨m k, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K))) = _
              rw [map_prod]
              change (∏ k : Fin (N + 1), (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K) ^ (m k)) = _
              rw [Finset.prod_pow_eq_pow_sum, hmd]
            simp [hden]
          rw [hprod]
          have hc : (HomogeneousLocalization.fromZeroRingHom 𝒜 (Submonoid.powers (MvPolynomial.X j))
              (algebraMap K (𝒜 0) (p.coeff m))).val =
              Localization.mk (MvPolynomial.C (p.coeff m)) 1 := by
            simp [HomogeneousLocalization.fromZeroRingHom]
            rfl
          rw [hc, Localization.mk_mul, one_mul]
          congr 1
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        rw [Finset.sum_congr rfl hterm]
        have hsum : ∀ (s : Finset (Fin (N + 1) →₀ ℕ)),
            ∑ m ∈ s, Localization.mk (MvPolynomial.monomial m (p.coeff m))
              (⟨(MvPolynomial.X j) ^ d, ⟨d, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K)) =
            Localization.mk (∑ m ∈ s, MvPolynomial.monomial m (p.coeff m))
              (⟨(MvPolynomial.X j) ^ d, ⟨d, rfl⟩⟩ :
                Submonoid.powers (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K)) := by
          intro s
          classical
          induction s using Finset.induction_on with
          | empty => simp [Localization.mk_zero]
          | @insert m s hm ih =>
            rw [Finset.sum_insert hm, Finset.sum_insert hm, ih, Localization.add_mk_self]
        rw [hsum p.support, ← p.as_sum]
      rw [hzDecomp]
      simp only [map_sum, map_mul, map_prod, map_pow, hConst, hGen]
    -- Now conclude from hAppEq that the appTop maps of both morphisms agree.
    have hRes : ∀ (f : Proj ℬ ⟶ Proj 𝒜) (hf : U j ≤ f ⁻¹ᵁ V),
        (f.resLE V (U j) hf ≫ eV.hom).appTop =
        (Scheme.ΓSpecIso _).hom ≫
          Proj.awayToSection 𝒜 (MvPolynomial.X j) ≫ f.appLE V (U j) hf ≫ (U j).topIso.inv := by
      intro f hf
      dsimp only [eV, V, U]
      rw [Scheme.Hom.comp_appTop, Proj.basicOpenIsoSpec_hom,
        show (Proj.basicOpenToSpec 𝒜 (MvPolynomial.X j)).appTop = _ from
          Proj.basicOpenToSpec_app_top 𝒜 (MvPolynomial.X j)]
      simp only [Category.assoc]
      congr 2
      simp [Scheme.Opens.topIso_inv]
      erw [← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl]
    rw [hRes h hU, hRes (Proj.map ψ hIrrel) hUψ]
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc, hAppEq]
  have hConst : ∀ c : K, ψ (MvPolynomial.C c) = MvPolynomial.C c := by
    intro c
    simp [ψ, ψAlg]
  have hX : ∀ j : Fin (N + 1), ψ (MvPolynomial.X j) = (L j : MvPolynomial (Fin 2) K) := by
    intro j
    simp [ψ, ψAlg]
  exact ⟨L, ψ, hIrrel, hSurj, hConst, hX, hEq⟩

end HodgeAtoms
