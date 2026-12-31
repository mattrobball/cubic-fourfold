module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_character_raw_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.laurent_derivation_rigidity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_character_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology.api
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf.api

public section

open CategoryTheory
open scoped TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "Raw[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- The coefficient of a product with a homogeneous Laurent scalar on the left. -/
theorem coneBulkCoefficient_homogeneous_scalar_mul
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (c : M)
    (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) (w : ℤ) (s : GS w)
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    coneBulkCoefficient data c mb
        (degreewiseCompletionCanonicalMap data.quotData
          ((((s : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
            Raw[R, S, M, d])) * x) =
      (s : S) * coneBulkCoefficient data c mb x := by
  classical
  let Q := data.quotData
  let n := coneBulkCoefficientLevel wt c mb
  let f := coneTensorCoefficient (R := R) (S := S) (M := M) d c mb
  let raw : Raw[R, S, M, d] := (((s : S) ⊗ₜ[R] 1) ⊗ₜ[R] 1)
  have hraw : raw ∈ data.grading w := by
    obtain ⟨hS, hG⟩ := data.grading_eq
    let Gs : TauCeti.InternalGrading R S ℤ := ⟨GS, hS⟩
    let Gm : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let Gb : TauCeti.InternalGrading R BulkPoly[R, d] ℤ :=
      ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (u, p),
        (superPolyBulkFiltration R d).2.1⟩
    have hm : (1 : AddMonoidAlgebra R M) ∈ Gm.piece 0 :=
      SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R degM)
    have hb : (1 : BulkPoly[R, d]) ∈ Gb.piece 0 :=
      (superPolyBulkFiltration R d).2.2.1
    rw [hG]
    simpa only [add_zero] using
      TauCeti.InternalGrading.tmul_mem_tensorProduct (Gs.tensorProduct Gm) Gb
        (TauCeti.InternalGrading.tmul_mem_tensorProduct Gs Gm s.2 hm) hb
  have hf (g : Raw[R, S, M, d]) : f (raw * g) = (s : S) * f g := by
    let : Ring BulkPoly[R, d] := Algebra.TensorProduct.instRing
    let : Algebra R BulkPoly[R, d] := Algebra.TensorProduct.instAlgebra
    let : Ring (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instRing
    let : Algebra R (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instAlgebra
    let : Ring Raw[R, S, M, d] := Algebra.TensorProduct.instRing
    let : Algebra R Raw[R, S, M, d] := Algebra.TensorProduct.instAlgebra
    induction g using TensorProduct.inductionOn with
    | add a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
    | tmul a b =>
      induction a using TensorProduct.inductionOn with
      | add a₁ a₂ h₁ h₂ =>
        rw [TensorProduct.add_tmul, mul_add, map_add, h₁, h₂, map_add, mul_add]
      | tmul a m =>
        simp only [raw, f]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, one_mul, coneTensorCoefficient_tmul, coneTensorCoefficient_tmul,
          mul_smul_comm, mul_smul_comm]
  let : Ring BulkPoly[R, d] := Algebra.TensorProduct.instRing
  let : Algebra R BulkPoly[R, d] := Algebra.TensorProduct.instAlgebra
  let : Ring (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instRing
  let : Algebra R (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instAlgebra
  let : Ring Raw[R, S, M, d] := Algebra.TensorProduct.instRing
  let : Algebra R Raw[R, S, M, d] := Algebra.TensorProduct.instAlgebra
  let g : data.grading w := ⟨raw, hraw⟩
  let y : (Q.quotientTower w).lim :=
    TauCeti.ModuleTower.toLimQuotients _ (Q.kernel_antitone w) g
  have hy : degreewiseCompletionCanonicalMap Q raw = degreewiseCompletionOf Q w y := by
    exact (degreewiseCompletionCanonicalMap_of_mem Q w g).trans
      (degreewiseCompletionOf_apply Q w y).symm
  have hyg : TauCeti.ModuleTower.quotientsObjEquiv _ (Q.kernel_antitone w) n (y.val n) =
      Submodule.Quotient.mk g := by
    rw [TauCeti.ModuleTower.coe_toLimQuotients_apply,
      TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
  change coneBulkCoefficient data c mb (degreewiseCompletionCanonicalMap Q raw * x) = _
  rw [hy, coneBulkCoefficient_eq_levelLift, coneBulkCoefficient_eq_levelLift]
  induction x using degreewiseCompletion_induction Q with
  | h0 => simp only [mul_zero, map_zero]
  | hadd a b ha hb => rw [mul_add, map_add, ha, hb, map_add, mul_add]
  | hof u x =>
    obtain ⟨a, ha⟩ := degreewiseCompletion_exists_rep Q n u x
    let b : data.grading (w + u) := ⟨raw * (a : Raw[R, S, M, d]), data.hmul w u g a⟩
    let xy := Q.coordinatewiseProduct w u y x
    have hb : TauCeti.ModuleTower.quotientsObjEquiv _ (Q.kernel_antitone (w + u)) n
        (xy.val n) = Submodule.Quotient.mk b := by
      change TauCeti.ModuleTower.quotientsObjEquiv _ (Q.kernel_antitone (w + u)) n
        ((Q.coordinatewiseProduct w u y x).val n) = _
      rw [Q.degreewise_inverse_limits.2.1 w u y x n, ha, hyg, Q.product_mk]
    rw [degreewiseCompletionOf_mul Q w u y x]
    rw [degreewiseCompletionLevelLift_of Q n f
        (coneTensorCoefficient_eq_zero_of_mem data c mb) (w + u) xy b hb,
      degreewiseCompletionLevelLift_of Q n f
        (coneTensorCoefficient_eq_zero_of_mem data c mb) u x a ha]
    exact hf a

/-- The coefficient of a product with an arbitrary Laurent scalar on either side. -/
theorem coneBulkCoefficient_scalar_both
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (c : M)
    (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) (s : S)
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    coneBulkCoefficient data c mb
        (degreewiseCompletionCanonicalMap data.quotData
          (((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
            Raw[R, S, M, d])) * x) =
      s * coneBulkCoefficient data c mb x ∧
    coneBulkCoefficient data c mb
        (x * degreewiseCompletionCanonicalMap data.quotData
          (((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
            Raw[R, S, M, d]))) =
      coneBulkCoefficient data c mb x * s := by
  obtain ⟨hS, -⟩ := data.grading_eq
  have hs : s ∈ ⨆ w, GS w := by
    rw [hS.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction GS (motive := fun s =>
    coneBulkCoefficient data c mb
        (degreewiseCompletionCanonicalMap data.quotData
          (((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
            Raw[R, S, M, d])) * x) =
      s * coneBulkCoefficient data c mb x ∧
    coneBulkCoefficient data c mb
        (x * degreewiseCompletionCanonicalMap data.quotData
          (((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
            Raw[R, S, M, d]))) =
      coneBulkCoefficient data c mb x * s) hs ?_ ?_ ?_
  · intro w s hs
    exact ⟨coneBulkCoefficient_homogeneous_scalar_mul data c mb w ⟨s, hs⟩ x,
      coneBulkCoefficient_mul_scalar data c mb w ⟨s, hs⟩ x⟩
  · simp only [TensorProduct.zero_tmul, map_zero, zero_mul, mul_zero, and_self]
  · intro u v hu hv
    simp only [TensorProduct.add_tmul, map_add, add_mul, mul_add, hu.1, hu.2, hv.1, hv.2,
      and_self]

/-- A Leibniz operator on the completion that acts on the scalars, curve and bulk generators
like the curve character agrees with the raw character operator on the polynomial algebra. -/
theorem coneBulkDerivation_canonical_eq_character
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (χ : M →+ R)
    (D : degreewiseBulkCoordinateCompletion data.quotData →ₗ[R]
      degreewiseBulkCoordinateCompletion data.quotData)
    (hmul : ∀ x y, D (x * y) = D x * y + x * D y)
    (hs : ∀ s : S, D (degreewiseCompletionCanonicalMap data.quotData
      (((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
        Raw[R, S, M, d]))) = 0)
    (hQ : ∀ c, D (degreewiseCompletionCanonicalMap data.quotData
      ((((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
        Raw[R, S, M, d]))) =
      χ c • degreewiseCompletionCanonicalMap data.quotData
        ((((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
          Raw[R, S, M, d])))
    (hb : ∀ k, D (degreewiseCompletionCanonicalMap data.quotData
      ((((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k :
        Raw[R, S, M, d]))) = 0)
    (p : Raw[R, S, M, d]) :
    D (degreewiseCompletionCanonicalMap data.quotData p) =
      degreewiseCompletionCanonicalMap data.quotData (coneBulkCharacterRaw R S M d χ p) := by
  classical
  let : Ring BulkPoly[R, d] := Algebra.TensorProduct.instRing
  let : Algebra R BulkPoly[R, d] := Algebra.TensorProduct.instAlgebra
  let : Ring (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instRing
  let : Algebra R (S ⊗[R] AddMonoidAlgebra R M) := Algebra.TensorProduct.instAlgebra
  let : Ring Raw[R, S, M, d] := Algebra.TensorProduct.instRing
  let : Algebra R Raw[R, S, M, d] := Algebra.TensorProduct.instAlgebra
  obtain ⟨hf1, hfmul, hfs, hfQ, hfb⟩ := coneBulkCharacterRaw_derivation R S M d χ
  let can : Raw[R, S, M, d] →ₐ[R] degreewiseBulkCoordinateCompletion data.quotData :=
    degreewiseCompletionCanonicalMap data.quotData
  let f : Raw[R, S, M, d] →ₗ[R] Raw[R, S, M, d] := coneBulkCharacterRaw R S M d χ
  let E : Raw[R, S, M, d] → Prop := fun p => D (can p) = can (f p)
  change E p
  have hD1 : D 1 = 0 := by
    have h := hmul 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  have hzero : E 0 := by simp only [E, map_zero]
  have hone : E 1 := by
    have h1 : f 1 = 0 := hf1
    simp only [E, map_one, hD1, h1, map_zero]
  have hadd : ∀ x y, E x → E y → E (x + y) := by
    intro x y hx hy
    simp only [E] at hx hy ⊢
    simp only [map_add, hx, hy]
  have hsmul : ∀ (r : R) x, E x → E (r • x) := by
    intro r x hx
    simp only [E] at hx ⊢
    simp only [map_smul, hx]
  have hprod : ∀ x y, E x → E y → E (x * y) := by
    intro x y hx hy
    simp only [E] at hx hy ⊢
    have h : f (x * y) = f x * y + x * f y := hfmul x y
    rw [h, map_add, map_mul can, map_mul can, map_mul can, hmul, hx, hy]
  have hS : ∀ s : S, E ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d])) := by
    intro s
    have h : f ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d])) = 0 := hfs s
    simp only [E, h, map_zero]
    exact hs s
  have hCurve : ∀ c, E (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
      (1 : BulkPoly[R, d])) := by
    intro c
    have h : f (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
        (1 : BulkPoly[R, d])) =
        χ c • (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
          (1 : BulkPoly[R, d])) := hfQ c
    simp only [E, h, map_smul]
    exact hQ c
  have hBulk : ∀ k, E (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
      natBulkGenerator R d k) := by
    intro k
    have h : f (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k) = 0 :=
      hfb k
    simp only [E, h, map_zero]
    exact hb k
  have hsm : ∀ u : S ⊗[R] AddMonoidAlgebra R M, E (u ⊗ₜ[R] (1 : BulkPoly[R, d])) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.add_tmul]; exact hadd _ _ ha hb
    | tmul s m =>
      have hm : E (((1 : S) ⊗ₜ[R] m) ⊗ₜ[R] (1 : BulkPoly[R, d])) := by
        induction m using AddMonoidAlgebra.induction_linear with
        | zero => simpa only [TensorProduct.tmul_zero, TensorProduct.zero_tmul] using hzero
        | add a b ha hb =>
          rw [TensorProduct.tmul_add, TensorProduct.add_tmul]; exact hadd _ _ ha hb
        | single c r =>
          have h : AddMonoidAlgebra.single c r = r • AddMonoidAlgebra.single c (1 : R) := by
            rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
          rw [h, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
          exact hsmul _ _ (hCurve c)
      have h := hprod _ _ (hS s) hm
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] using h
  have hincl : ∀ x y : BulkPoly[R, d], E ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R] x) →
      E ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R] y) →
      E ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R] (x * y)) := by
    intro x y hx hy
    have h := hprod _ _ hx hy
    rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  have hinclAlg : ∀ r : R, E ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R]
      (algebraMap R BulkPoly[R, d] r)) := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]
    exact hsmul _ _ hone
  have hpoly : ∀ q : MvPolynomial EvenIdx[d] R, E ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R]
      (q ⊗ₜ[R] (1 : ExteriorAlgebra R (OddIdx[d] →₀ R)))) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => exact hinclAlg r
    | add p q hp hq =>
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add]; exact hadd _ _ hp hq
    | mul_X p k hp =>
      have hX : E ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R]
          (MvPolynomial.X k ⊗ₜ[R] (1 : ExteriorAlgebra R (OddIdx[d] →₀ R)))) := by
        have h := hBulk k.1
        rwa [natBulkGenerator_of_even R d k.1 k.2] at h
      have h := hincl _ _ hp hX
      rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h
  have hext : ∀ e : ExteriorAlgebra R (OddIdx[d] →₀ R),
      E ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R]
        ((1 : MvPolynomial EvenIdx[d] R) ⊗ₜ[R] e)) := by
    intro e
    induction e using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
      exact hsmul _ _ hone
    | ι v =>
      induction v using Finsupp.induction_linear with
      | zero => simpa only [map_zero, TensorProduct.tmul_zero] using hzero
      | add a b ha hb =>
        rw [map_add, TensorProduct.tmul_add, TensorProduct.tmul_add]; exact hadd _ _ ha hb
      | single k r =>
        have h : Finsupp.single k r = r • Finsupp.single k (1 : R) := by
          rw [Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [h, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]
        refine hsmul _ _ ?_
        have h' := hBulk k.1
        rwa [natBulkGenerator_of_odd R d k.1 k.2] at h'
    | mul a b ha hb =>
      have h := hincl _ _ ha hb
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
    | add a b ha hb =>
      rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; exact hadd _ _ ha hb
  have hbulk : ∀ v : BulkPoly[R, d], E ((1 : S ⊗[R] AddMonoidAlgebra R M) ⊗ₜ[R] v) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.tmul_add]; exact hadd _ _ ha hb
    | tmul q e =>
      have h := hincl _ _ (hpoly q) (hext e)
      rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h
  induction p using TensorProduct.inductionOn with
  | add a b ha hb => exact hadd _ _ ha hb
  | tmul u v =>
    have h := hprod _ _ (hsm u) (hbulk v)
    rwa [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h

/-- The raw curve character multiplies the `(c, mb)` coefficient by `χ c`. -/
theorem coneTensorCoefficient_characterRaw
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {M : Type} [AddCommMonoid M] {d : {a : ℕ // 0 < a} → ℕ} (χ : M →+ R) (c : M)
    (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) (p : Raw[R, S, M, d]) :
    coneTensorCoefficient (R := R) (S := S) (M := M) d c mb
        (coneBulkCharacterRaw R S M d χ p) =
      χ c • coneTensorCoefficient (R := R) (S := S) (M := M) d c mb p := by
  rw [coneBulkCharacterRaw_eq]
  induction p using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | tmul u v =>
    induction u using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb, smul_add]
    | tmul s m =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      rw [coneTensorCoefficient_tmul, coneTensorCoefficient_tmul]
      have h : ((AddMonoidAlgebra.weightDerivation χ :
          AddMonoidAlgebra R M →ₗ[R] AddMonoidAlgebra R M) m).coeff c = χ c * m.coeff c :=
        AddMonoidAlgebra.coeff_weightDerivation χ m c
      rw [h, mul_smul, smul_comm]

/-- A continuous Leibniz operator killing the scalars and bulk generators and acting on the curve
generators by `χ` multiplies every `(c, mb)` coefficient by `χ c`. -/
theorem coneBulkCoefficient_characterDerivation
    {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (χ : M →+ R)
    (D : degreewiseBulkCoordinateCompletion data.quotData →ₗ[R]
      degreewiseBulkCoordinateCompletion data.quotData)
    (hD : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) D)
    (hmul : ∀ x y, D (x * y) = D x * y + x * D y)
    (hs : ∀ s : S, D (degreewiseCompletionCanonicalMap data.quotData
      (((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
        Raw[R, S, M, d]))) = 0)
    (hQ : ∀ c, D (degreewiseCompletionCanonicalMap data.quotData
      ((((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
        Raw[R, S, M, d]))) =
      χ c • degreewiseCompletionCanonicalMap data.quotData
        ((((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R] (1 : BulkPoly[R, d]) :
          Raw[R, S, M, d])))
    (hb : ∀ k, D (degreewiseCompletionCanonicalMap data.quotData
      ((((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] natBulkGenerator R d k :
        Raw[R, S, M, d]))) = 0)
    (c : M) (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
    (x : degreewiseBulkCoordinateCompletion data.quotData) :
    coneBulkCoefficient data c mb (D x) = χ c • coneBulkCoefficient data c mb x := by
  classical
  let : TopologicalSpace (degreewiseBulkCoordinateCompletion data.quotData) :=
    degreewiseCompletionTopology data.quotData
  let Q := data.quotData
  let n := coneBulkCoefficientLevel wt c mb
  let g : degreewiseBulkCoordinateCompletion Q →
      (∀ w : ℤ, (Q.quotientTower w).obj (Opposite.op n)) :=
    fun x w => (Q.quotientTower w).limπ n (degreewiseCompletionComponent Q x w)
  have hg : @Continuous _ _ (degreewiseCompletionTopology Q) ⊥ g := by
    have h : g = fun x w => (Q.quotientTower w).limπ n (degreewiseCompletionComponent Q x w) :=
      rfl
    rw [degreewiseCompletionTopology_eq_iInf]
    exact continuous_iInf_dom (i := n) continuous_induced_dom
  have hopen : ∀ y, IsOpen (g ⁻¹' {y}) := by
    intro y
    exact @IsOpen.preimage _ _ (degreewiseCompletionTopology Q) ⊥ g hg _ trivial
  have hcomp : ∀ (a b : degreewiseBulkCoordinateCompletion Q) (w : ℤ),
      degreewiseCompletionComponent Q (a + b) w =
        degreewiseCompletionComponent Q a w + degreewiseCompletionComponent Q b w := by
    intro a b w
    rw [degreewiseCompletionComponent_eq_apply, degreewiseCompletionComponent_eq_apply,
      degreewiseCompletionComponent_eq_apply]
    exact DirectSum.add_apply _ _ _
  have hfactor : ∀ a b, g a = g b →
      coneBulkCoefficient data c mb a = coneBulkCoefficient data c mb b := by
    intro a b hab
    have hsub : coneBulkCoefficient data c mb (a - b) = 0 := by
      rw [coneBulkCoefficient_eq_levelLift]
      refine degreewiseCompletionLevelLift_eq_zero_of_forall_limπ Q _ _ (a - b) (fun w => ?_)
      have h1 : (Q.quotientTower w).limπ n (degreewiseCompletionComponent Q a w) =
          (Q.quotientTower w).limπ n (degreewiseCompletionComponent Q b w) := congrFun hab w
      have h2 : degreewiseCompletionComponent Q a w =
          degreewiseCompletionComponent Q b w + degreewiseCompletionComponent Q (a - b) w := by
        rw [← hcomp, add_sub_cancel]
      rw [h2, map_add] at h1
      exact add_eq_left.mp h1
    rwa [map_sub, sub_eq_zero] at hsub
  let F : degreewiseBulkCoordinateCompletion Q → S := fun x =>
    coneBulkCoefficient data c mb (D x) - χ c • coneBulkCoefficient data c mb x
  have hF : IsLocallyConstant F := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x₀
    refine ⟨g ⁻¹' {g x₀} ∩ D ⁻¹' (g ⁻¹' {g (D x₀)}), (hopen _).inter ((hopen _).preimage hD),
      ⟨rfl, rfl⟩, fun y hy => ?_⟩
    simp only [F, hfactor y x₀ hy.1, hfactor (D y) (D x₀) hy.2]
  have hrange : Set.range (degreewiseCompletionCanonicalMap Q) ⊆ F ⁻¹' {0} := by
    rintro _ ⟨p, rfl⟩
    have h := coneBulkDerivation_canonical_eq_character data χ D hmul hs hQ hb p
    change coneBulkCoefficient data c mb (D (degreewiseCompletionCanonicalMap data.quotData p)) -
      χ c • coneBulkCoefficient data c mb (degreewiseCompletionCanonicalMap data.quotData p) = 0
    rw [h, finiteConeBulkCoefficientCanonical, finiteConeBulkCoefficientCanonical,
      coneTensorCoefficient_characterRaw, sub_self]
  have hdense : Dense (Set.range (degreewiseCompletionCanonicalMap Q)) :=
    (degreewiseCompletionDenseRange Q).2
  have hx : x ∈ F ⁻¹' {0} :=
    closure_minimal hrange (hF.isClosed_fiber 0) (hdense x)
  exact sub_eq_zero.mp hx

/-- Over the graded Laurent scalars, a Leibniz operator that kills `z` and `a` kills every
Laurent scalar of the completion. -/
theorem coneBulkDerivation_laurentScalar_eq_zero
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (D : degreewiseBulkCoordinateCompletion data.quotData →ₗ[ℂ]
        degreewiseBulkCoordinateCompletion data.quotData),
      (∀ x y, D (x * y) = D x * y + x * D y) →
      D (laurentConeBulkGenerators degA laur C degC wt d data).1 = 0 →
      D (laurentConeBulkGenerators degA laur C degC wt d data).2.1 = 0 →
      ∀ s : laur.1, D (degreewiseCompletionCanonicalMap data.quotData
        (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]) :
          Raw[ℂ, laur.1, C, d]))) = 0 := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro D hmul hz ha s
  let : Ring BulkPoly[ℂ, d] := Algebra.TensorProduct.instRing
  let : Algebra ℂ BulkPoly[ℂ, d] := Algebra.TensorProduct.instAlgebra
  let : Ring (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instRing
  let : Algebra ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) := Algebra.TensorProduct.instAlgebra
  let : Ring Raw[ℂ, laur.1, C, d] := Algebra.TensorProduct.instRing
  let : Algebra ℂ Raw[ℂ, laur.1, C, d] := Algebra.TensorProduct.instAlgebra
  let can : Raw[ℂ, laur.1, C, d] →ₐ[ℂ] degreewiseBulkCoordinateCompletion data.quotData :=
    degreewiseCompletionCanonicalMap data.quotData
  let t : laur.1 →ₗ[ℂ] Raw[ℂ, laur.1, C, d] :=
    (TensorProduct.mk ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) BulkPoly[ℂ, d]).flip 1 ∘ₗ
      (TensorProduct.mk ℂ laur.1 (AddMonoidAlgebra ℂ C)).flip 1
  have ht : ∀ u : laur.1, t u =
      (u ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[ℂ, d]) := fun _ => rfl
  have htmul : ∀ u v : laur.1, can (t (u * v)) = can (t u) * can (t v) := by
    intro u v
    rw [← map_mul can, ht, ht, ht, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul]
  change D (can (t s)) = 0
  refine coneBulkCoefficient_separation data _ (fun c mb => ?_)
  let φ : laur.1 →ₗ[ℂ] laur.1 :=
    coneBulkCoefficient data c mb ∘ₗ D ∘ₗ can.toLinearMap ∘ₗ t
  have hφ : ∀ u, φ u = coneBulkCoefficient data c mb (D (can (t u))) := fun _ => rfl
  have hleib : ∀ u v : laur.1, φ (u * v) = φ u * v + u * φ v := by
    intro u v
    rw [hφ, htmul, hmul, map_add]
    have h1 : coneBulkCoefficient data c mb (D (can (t u)) * can (t v)) =
        coneBulkCoefficient data c mb (D (can (t u))) * v :=
      (coneBulkCoefficient_scalar_both data c mb v _).2
    have h2 : coneBulkCoefficient data c mb (can (t u) * D (can (t v))) =
        u * coneBulkCoefficient data c mb (D (can (t v))) :=
      (coneBulkCoefficient_scalar_both data c mb u _).1
    rw [h1, h2, ← hφ, ← hφ]
  obtain ⟨hzg, hag⟩ := laurentConeBulkGenerators_z_a degA laur C degC wt d data
  rw [hzg] at hz
  rw [hag] at ha
  have hφz : φ (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.C Polynomial.X)) = 0 := by
    have h : D (can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.C Polynomial.X)))) = 0 := hz
    rw [hφ, h, map_zero]
  have hφa : φ (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.T 1)) = 0 := by
    have h : D (can (t (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.T 1)))) = 0 := ha
    rw [hφ, h, map_zero]
  exact laurentDerivation_eq_zero_of_kills_z_a degA hdegA laur φ hleib hφz hφa s

/-- On a presented Laurent cone-and-bulk completion, a continuous Leibniz operator that kills
`z`, `a` and the bulk coordinates and acts on the curve coordinates by `χ` multiplies every
`(c, mb)` coefficient by `χ c`. -/
theorem coneBulkCoefficient_of_coordinateDerivation
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (χ : C →+ ℂ) (D : A →ₗ[ℂ] A), @Continuous A A τ τ D →
      (∀ x y, D (x * y) = D x * y + x * D y) → D z = 0 → D a = 0 →
      (∀ c, D (Q c) = χ c • Q c) → (∀ k, D (b k) = 0) →
      ∀ (h : A = coneBulkCompletedAlgebra data) (c : C)
        (mb : (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]) (x : A),
        coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv (D x)) =
          χ c • coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc χ D hD hmul hz ha hQ hb h c mb x
  obtain ⟨hA, hτ, hz', ha', hQ', hb'⟩ := hc
  subst hA
  have hτ' := eq_of_heq hτ
  have hz'' := eq_of_heq hz'
  have ha'' := eq_of_heq ha'
  have hQ'' := eq_of_heq hQ'
  have hb'' := eq_of_heq hb'
  subst hτ' hz'' ha'' hQ'' hb''
  have he : ∀ y, (eqToIso h).toAlgEquiv y = y := fun _ => rfl
  rw [he, he]
  have hscalar := coneBulkDerivation_laurentScalar_eq_zero degA hdegA laur C degC wt d data
    D hmul hz ha
  refine coneBulkCoefficient_characterDerivation data χ D hD hmul hscalar
    (fun c => ?_) (fun k => ?_) c mb x
  · have h := hQ c
    rwa [laurentConeBulkGenerators_curve] at h
  · have h := hb k
    rwa [laurentConeBulkGenerators_bulk] at h

end HodgeAtoms
