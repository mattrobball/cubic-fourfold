module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.scalar_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.curve_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.v1.novikov_projection_abstract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.retained_bulk_coefficient.laurent_discard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.blowup_target_completion_wt_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_shift

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical BigOperators

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "EvenIdxN[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdxN[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}

section

attribute [local irreducible] blowupCoefficientRings equivariantCurveLattice
attribute [local irreducible] Scheme.IdealSheafData.blowUp

/-- Concrete existence of the `ℂ`-linear Novikov projection `p : 𝔸 →ₗ[ℂ] S` in the blowup
Euler-similarity setting: it realizes `IsNovikovImage`, maps `1 ↦ 1`, absorbs `σ₀`, kills
left and right multiples of `z`, and satisfies the conditional product rule on `x, y`-free
elements. -/
theorem novikovProjection_exists
    (Y Z : SmoothProjectiveComplexVariety)
    (I : Y.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ Y.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry Y.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[Y.over,I].blowUp)
    (NZ : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hNZ : Nonempty (NZ.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (ℓY : ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓY : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓY x)
    (ℓYt : ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓYt : ∀ x ∈ (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓYt x)
    (db : {a : ℕ // 0 < a} → ℕ)
    (AY : InvertibleSheaf Y.scheme) (hAY : IsAmple Y.scheme AY)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L0 : ℕ) (jQ0 : Fin (L0 + 1) → {i : ℕ // 0 < i}) (hjQ0 : Function.Injective jQ0)
    (L2 : ℕ) (φQ2 : Module.Basis (Fin (L2 + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eQ2 : Fin (L2 + 1) → ℕ) (hQ2 : ∀ i, ∃ a, φQ2 i = DirectSum.of _ (eQ2 i) a)
    (hunitQ2 : φQ2 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jQ2 : Fin (L2 + 1) → {i : ℕ // 0 < i}) (hjQ2 : Function.Injective jQ2)
    (hjdeg2 : ∀ i, db (jQ2 i) = eQ2 i)
    (τA : TopologicalSpace (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (z a : (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (Q : (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 →
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (b : {k : ℕ // 0 < k} → (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (hpres : CenterLaurentOperatorsPresented Y Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω NZ hNZ AZ hAZ
      L2 φQ2 eQ2 hQ2 hunitQ2 db jQ2 hjQ2 hjdeg2
      ℓY hℓY ℓYt hℓYt τA z a Q b)
    (ops : @LaurentConeBulkOperators
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1
      _ _ τA _ _ db z a Q b)
    (s0 : ℕ) (H0 : Finset (Fin (L0 + 1))) (idx0 : Fin (s0 + 1) ≃ H0)
    (heven : ∀ i : Fin (s0 + 1), Even (db (jQ0 (idx0 i).1)))
    (σ₀ : (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1 →ₐ[ℂ]
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1)
    (hσ₀ : @IsBulkFreeSubstitution
      (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1
      _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ H0, jQ0 α = k then 0 else b k))
    (N : ℕ) (hN : 0 < N) (hdiv : (if Even r then r - 1 else 2 * (r - 1)) ∣ N) :
    let 𝔸 := (blowupCoefficientRings (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db).2.2.2.1
    let tc := blowupTargetCompletion (K := ℂ) ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    let toCompletion := ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db)))
    letI := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
      fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
    let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let MY := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let energyY := energyOnEffectiveNumericalClasses Y.structureMap AY
    let B := TauCeti.NovikovSeries (LaurentSeries ℂ) MY energyY
    letI : CommRing B := TauCeti.NovikovSeries.instCommRing
    let S := MvPowerSeries (Fin (s0 + 1)) B
    letI : CommRing S := MvPowerSeries.instCommRing
    let emb : MY →+ ((oneCycleGroup Y.over.left ⧸
      (⨅ L : InvertibleSheaf Y.over.left, (oneCyclePairing Y.over.hom L).ker)) × (Fin 3 → ℤ)) :=
      (AddMonoidHom.inl _ (Fin 3 → ℤ)).comp (effectiveNumericalCurveClasses Y.structureMap).subtype
    let bulkCoord (i : Fin (s0 + 1)) := jQ0 (idx0 i).1
    let QW := (equivariantCurveLattice ℂ Y.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1
    let χx : QW →+ ℂ := (Int.castAddHom ℂ).comp
      ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0).comp ((AddMonoidHom.snd _ _).comp QW.subtype))
    let χy : QW →+ ℂ := (Int.castAddHom ℂ).comp
      (((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) + (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)).comp
        ((AddMonoidHom.snd _ _).comp QW.subtype))
    let Good (x : 𝔸) : Prop := ops.curveDerivation χx 0 x = 0 ∧ ops.curveDerivation χy 0 x = 0
    ∃ p : 𝔸 →ₗ[ℂ] S,
      (∀ x, IsNovikovImage (QW := tc.1) (degM := tc.2.1) (wt := tc.2.2.1) (d := db)
        tc.2.2.2 lc (N / 𝔰) emb energyY bulkCoord heven (toCompletion x) (p x)) ∧
      p 1 = 1 ∧
      (∀ x, p (σ₀ x) = p x) ∧
      (∀ x, p (x * z) = 0 ∧ p (z * x) = 0) ∧
      (∀ x y, Good x ∨ Good y → p (x * y) = p x * p y) := by
  have bridge : ∀
      {Amb : Type} [AddCommMonoid Amb]
      {C : AddSubmonoid Amb} [Finset.HasAntidiagonal C]
      {degC : C →+ ℤ} {wtC : C →+ ℝ}
      (data : @ConeBulkCompletionData ℂ inferInstance (blowupLaurent ℂ (r : ℤ)).1
        (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C inferInstance degC wtC db)
      {A : AlgCat.{0} ℂ} (hEq : A = @coneBulkCompletedAlgebra ℂ inferInstance
        (blowupLaurent ℂ (r : ℤ)).1 (blowupLaurent ℂ (r : ℤ)).2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.1
        C inferInstance degC wtC db data)
      {τ : TopologicalSpace A} {z' a' : A} {Q' : C → A} {b' : {k : ℕ // 0 < k} → A}
      (ops' : @LaurentConeBulkOperators A _ _ τ C _ db z' a' Q' b')
      (hc' : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then (-2 : ℤ) else -1)
        (blowupLaurent ℂ (r : ℤ)) C degC wtC db data A τ z' a' Q' b')
      (σ' : A →ₐ[ℂ] A)
      (hσ' : @IsBulkFreeSubstitution A _ _ τ _ _ db z' a' Q' b' ops' σ'
        (fun k => if ∃ α ∉ H0, jQ0 α = k then 0 else b' k))
      {MY : Type} [AddCommMonoid MY] (ι : MY →+ Amb) (hι : Function.Injective ι)
      (energy : MY →+ ℝ)
      (hcompat : ∀ E : ℝ, ∃ K : ℝ, ∀ (β : MY) (c : C), (c : Amb) = ι β → energy β < E → wtC c ≤ K)
      (hMY_anti : ∀ β : MY, {p : MY × MY | p.1 + p.2 = β}.Finite)
      (χ₁ χ₂ : C →+ ℂ)
      (hZero_mem : ∀ q : C, χ₁ q = 0 → χ₂ q = 0 → ∃ β : MY, (q : Amb) = ι β)
      (hDiff_mem : ∀ (q₁ q₂ : C) (β β₁ : MY),
        (q₁ : Amb) + (q₂ : Amb) = ι β → (q₁ : Amb) = ι β₁ → ∃ β₂ : MY, (q₂ : Amb) = ι β₂),
      letI := (blowupLaurent ℂ (r : ℤ)).2.1
      letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
      let lc : ℤ → (blowupLaurent ℂ (r : ℤ)).1 →ₗ[ℂ] ℂ :=
        fun k => (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 k
      let 𝔰 := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
      let B := TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy
      letI : CommRing B := TauCeti.NovikovSeries.instCommRing
      let S := MvPowerSeries (Fin (s0 + 1)) B
      letI : CommRing S := MvPowerSeries.instCommRing
      let bulkCoord (i : Fin (s0 + 1)) := jQ0 (idx0 i).1
      let toC : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data := (eqToIso hEq).toAlgEquiv
      let Good' (x : A) : Prop := ops'.curveDerivation χ₁ 0 x = 0 ∧ ops'.curveDerivation χ₂ 0 x = 0
      ∃ p : A →ₗ[ℂ] S,
        (∀ x, IsNovikovImage data lc (N / 𝔰) ι energy bulkCoord heven (toC x) (p x)) ∧
        p 1 = 1 ∧
        (∀ x, p (σ' x) = p x) ∧
        (∀ x, p (x * z') = 0 ∧ p (z' * x) = 0) ∧
        (∀ x y, Good' x ∨ Good' y → p (x * y) = p x * p y) := by
    intro Amb _ C _ degC wtC data A hEq τ z' a' Q' b' ops' hc' σ' hσ'
      MY _ ι hι energy hcompat hMY_anti χ₁ χ₂ hZero_mem hDiff_mem
      lc 𝔰 B S bulkCoord toC Good'
    have hdegA : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by
      split_ifs <;> omega
    obtain ⟨f, hf⟩ := blowupLaurent_toLaurentSeries_exists r hr N hN hdiv
    have hbulk_inj : Function.Injective bulkCoord := fun i₁ i₂ h =>
      idx0.injective (Subtype.ext (hjQ0 h))
    have hσ_lc : ∀ (I₀ : Fin (s0 + 1) →₀ ℕ) (c : C) (k : ℤ) (x : A),
        lc k (coneBulkCoefficient data c
            (I₀.mapDomain (fun i => (⟨bulkCoord i, heven i⟩ : EvenIdxN[db])), ∅)
            (toC (σ' x))) =
          lc k (coneBulkCoefficient data c
            (I₀.mapDomain (fun i => (⟨bulkCoord i, heven i⟩ : EvenIdxN[db])), ∅)
            (toC x)) := by
      intro I₀ c k x
      let discard : Set {k : ℕ // 0 < k} := {k | ∃ α ∉ H0, jQ0 α = k}
      have hkeep : ∀ i : Fin (s0 + 1), bulkCoord i ∉ discard := by
        intro i ⟨α, hα, heq⟩
        have hαeq : α = (idx0 i).1 := hjQ0 heq
        exact hα (hαeq ▸ (idx0 i).2)
      exact laurentCoefficient_bulkFreeSubstitution_discard
        (if Even (r : ℤ) then (-2 : ℤ) else -1) hdegA (blowupLaurent ℂ (r : ℤ))
        rfl degC wtC db data hEq hc' ops' discard σ' hσ' bulkCoord heven hkeep I₀ c k x
    have hz_facts := presented_z_eq_canonical_and_central (blowupLaurent ℂ (r : ℤ))
      degC wtC db data hc' hEq
    have hz_mul : ∀ (x : A) (c : C) (mb : (EvenIdxN[db] →₀ ℕ) × Finset OddIdxN[db]) (k : ℤ),
        lc k (coneBulkCoefficient data c mb (toC (x * z'))) = 0 := by
      intro x c mb k
      rw [map_mul, hz_facts.1]
      have hshift := coneBulkZCoefficient_mul_z ℂ (r : ℤ) data (toC x) c mb 0 k
      simpa only [lt_irrefl, ↓reduceIte] using hshift
    have hGood_supp : ∀ x : A, Good' x → ∀ (q : C)
        (ν : (EvenIdxN[db] →₀ ℕ) × Finset OddIdxN[db]),
        coneBulkCoefficient data q ν (toC x) ≠ 0 → ∃ β : MY, (q : Amb) = ι β := by
      intro x hx q ν hne
      have hx0 : χ₁ q = 0 :=
        coneBulkCoefficient_chi_eq_zero_of_derivation_eq_zero hdegA (blowupLaurent ℂ (r : ℤ))
          degC wtC db data ops' hc' hEq χ₁ x q ν hx.1 hne
      have hy0 : χ₂ q = 0 :=
        coneBulkCoefficient_chi_eq_zero_of_derivation_eq_zero hdegA (blowupLaurent ℂ (r : ℤ))
          degC wtC db data ops' hc' hEq χ₂ x q ν hx.2 hne
      exact hZero_mem q hx0 hy0
    exact novikovProjection_exists_abstract data lc (N / 𝔰) f hf
      (fun _ y _ => blowupLaurent_lc_bddBelow (r : ℤ) y) ι hι energy hcompat hMY_anti
      bulkCoord hbulk_inj heven toC σ' hσ_lc z' hz_mul hz_facts.2
      Good' hGood_supp hDiff_mem
  intro 𝔸 tc toCompletion lc 𝔰 MY energyY B S emb bulkCoord QW χx χy Good
  have hwt_facts := blowupTargetCompletion_wt_facts Y Z I eZ r hr hcodim g ω NZ hNZ
    ℓY hℓY ℓYt hℓYt db AZ hAZ L2 φQ2 eQ2 hQ2 hunitQ2 jQ2 hjQ2 hjdeg2 τA z a Q b hpres
  have hEq := blowupTargetCompletion_eq (K := ℂ) ℂ Y.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓY hℓY ℓYt hℓYt db
  let _ : Finset.HasAntidiagonal tc.1 :=
    blowupTargetCurve_hasAntidiagonal Y I r hr hcodim g ω db
  have hemb_inj : Function.Injective emb := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have hZero_mem : ∀ q : tc.1, χx q = 0 → χy q = 0 → ∃ β : MY, q.1 = emb β := by
    intro q hx0 hy0
    have hq2_eff := blowupTargetCurve_third_zero_and_fst_effective Y I r hr hcodim g q
    have h0 : q.1.2 0 = 0 := Int.cast_eq_zero.mp hx0
    have h2 : q.1.2 2 = 0 := hq2_eff.1
    have h12 : q.1.2 1 + q.1.2 2 = 0 := Int.cast_eq_zero.mp hy0
    have h1 : q.1.2 1 = 0 := by omega
    refine ⟨⟨q.1.1, hq2_eff.2⟩, Prod.ext rfl (funext fun i => ?_)⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hDiff_mem : ∀ (q₁ q₂ : tc.1) (β β₁ : MY),
      q₁.1 + q₂.1 = emb β → q₁.1 = emb β₁ → ∃ β₂ : MY, q₂.1 = emb β₂ := by
    intro q₁ q₂ β β₁ hsum h1
    have hfst := (blowupTargetCurve_third_zero_and_fst_effective Y I r hr hcodim g q₂).2
    have hsnd : q₂.1.2 = 0 := by
      have h12 := congrArg Prod.snd hsum
      have h1s := congrArg Prod.snd h1
      change q₁.1.2 + q₂.1.2 = 0 at h12
      change q₁.1.2 = 0 at h1s
      rw [h1s, zero_add] at h12
      exact h12
    exact ⟨⟨q₂.1.1, hfst⟩, Prod.ext rfl hsnd⟩
  have hres := bridge tc.2.2.2 hEq ops hwt_facts.2 σ₀ hσ₀ emb hemb_inj energyY
    (effectiveY_weight_bdd_of_energy_lt Y I r hr hcodim g ω db AY hAY)
    (effectiveY_antidiagonal_finite Y AY hAY) χx χy hZero_mem hDiff_mem
  exact hres

end

end HodgeAtoms
