module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_degree_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.sigma_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_signs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_raw_map_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_parity_lTensor_preserves_grading_general
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_scalar_reflection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_extends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_continuous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_map_mul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.quotient_completion_lift_scalar_unit
public import Mathlib.Topology.Separation.Hausdorff
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom_public.degreewiseCompletionOf.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_dense_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.monomial_sum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique_canonical_adjoin_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

public section

open CategoryTheory
open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open scoped Topology

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BulkIdx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

set_option quotPrecheck false

local notation "ScalC[" data "," s "]" =>
  degreewiseCompletionCanonicalMap (data).quotData ((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)
local notation "CurveC[" data "," β "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] 1)
local notation "BulkC[" data "," d "," a "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)

/-- Naturality of `degreewiseCompletionLevelLift` along `liftQuotientCompletionMap`: a graded
linear endomorphism of the ground ring that preserves the defining quotient ideals commutes
with the level lifts. Used to build the `z ↦ -z` and parity endomorphisms of the cone-bulk
completion in `znegLM_exists` and `parityLM_exists`. -/
theorem liftQuotientCompletionMap_levelLift
    {R : Type} [CommRing R] {P : Type} [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {alg_mem : ∀ a : R, algebraMap R P a ∈ G 0}
    {hmul : ∀ u v (x : G u) (y : G v), (x : P) * (y : P) ∈ G (u + v)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    (hK : ∀ w n, K w n = ((J n).restrictScalars R).comap (G w).subtype)
    (f : P →ₗ[R] P) (hf_grad : ∀ w x, x ∈ G w → f x ∈ G w)
    (hf_J : ∀ n x, x ∈ J n → f x ∈ J n)
    {N₀ : Type} [AddCommGroup N₀] [Module R N₀] (n : ℕ) (f0 : P →ₗ[R] N₀)
    (hf0 : ∀ x, x ∈ J n → f0 x = 0) (φ₀ : N₀ →ₗ[R] N₀)
    (hf0f : ∀ g : P, f0 (f g) = φ₀ (f0 g))
    (x : degreewiseBulkCoordinateCompletion q) :
    degreewiseCompletionLevelLift q n f0 hf0
        (liftQuotientCompletionMap q hK f hf_grad hf_J x) =
      φ₀ (degreewiseCompletionLevelLift q n f0 hf0 x) := by
  classical
  induction x using degreewiseCompletion_induction q with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof w t =>
    obtain ⟨g, hg⟩ := degreewiseCompletion_exists_rep q n w t
    have htπ : (q.quotientTower w).limπ n t =
        TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n g := by
      rw [TauCeti.ModuleTower.limπ_apply]
      apply (TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n).injective
      rw [hg, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    have hΦof : liftQuotientCompletionMap q hK f hf_grad hf_J
          (degreewiseCompletionOf q w t) =
        degreewiseCompletionOf q w
          (TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone w)
            (q.kernel_antitone w) (f.restrict (hf_grad w))
            (fun k => ⟨k, fun y hy => by
              rw [hK w k] at hy ⊢
              exact hf_J k y.1 hy⟩) t) := by
      simp only [degreewiseCompletionOf_apply]
      change DirectSum.lmap (fun u => TauCeti.ModuleTower.limQuotientsMap
          (q.kernel_antitone u) (q.kernel_antitone u) (f.restrict (hf_grad u))
          (fun nn => ⟨nn, fun x hx => by
            rw [hK u nn] at hx ⊢
            exact hf_J nn x.1 hx⟩))
          (DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w t) =
        DirectSum.of (fun u => ↥((q.quotientTower u).lim)) w
          (TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone w)
            (q.kernel_antitone w) (f.restrict (hf_grad w))
            (fun k => ⟨k, fun y hy => by
              rw [hK w k] at hy ⊢
              exact hf_J k y.1 hy⟩) t)
      erw [DirectSum.lmap_of]
      rfl
    have hlimπ : (q.quotientTower w).limπ n
        (TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone w)
          (q.kernel_antitone w) (f.restrict (hf_grad w))
          (fun k => ⟨k, fun y hy => by
            rw [hK w k] at hy ⊢
            exact hf_J k y.1 hy⟩) t) =
        TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n
          ⟨f (g : P), hf_grad w g g.2⟩ :=
      TauCeti.ModuleTower.limπ_limQuotientsMap (q.kernel_antitone w)
        (q.kernel_antitone w) (f.restrict (hf_grad w))
        (fun k => ⟨k, fun y hy => by
          rw [hK w k] at hy ⊢
          exact hf_J k y.1 hy⟩)
        (fun y hy => by rw [hK w n] at hy ⊢; exact hf_J n y.1 hy) htπ.symm
    have hg' : TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n
        ((TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone w)
          (q.kernel_antitone w) (f.restrict (hf_grad w))
          (fun k => ⟨k, fun y hy => by
            rw [hK w k] at hy ⊢
            exact hf_J k y.1 hy⟩) t).val n) =
        Submodule.Quotient.mk (⟨f (g : P), hf_grad w g g.2⟩ : G w) := by
      have hval : (TauCeti.ModuleTower.limQuotientsMap (q.kernel_antitone w)
          (q.kernel_antitone w) (f.restrict (hf_grad w))
          (fun k => ⟨k, fun y hy => by
            rw [hK w k] at hy ⊢
            exact hf_J k y.1 hy⟩) t).val n =
          TauCeti.ModuleTower.quotientsπ (K w) (q.kernel_antitone w) n
            ⟨f (g : P), hf_grad w g g.2⟩ := by
        rw [← TauCeti.ModuleTower.limπ_apply]
        exact hlimπ
      rw [hval, TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ]
    rw [hΦof,
      degreewiseCompletionLevelLift_of q n f0 hf0 w _
        ⟨f (g : P), hf_grad w g g.2⟩ hg',
      degreewiseCompletionLevelLift_of q n f0 hf0 w t g hg, hf0f]

/-- Over an abstract graded Laurent completion with a negative-degree variable and abstract
cone-bulk data, the involution of the ground Laurent ring that sends `z` to `-z` lifts to a
continuous complex-linear endomorphism of the completed cone-bulk algebra that is
multiplicative, fixes the algebra-map images of the complex scalars, and multiplies every
degree-`(z, k)` Laurent coefficient of every `(curve class, bulk monomial)` coefficient by
`(-1) ^ z`. Abstract-completion twin of `zneg_completion_exists`. -/
theorem znegLM_exists {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 M inferInstance degM wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (reflect : laur.1 →ₐ[ℂ] laur.1),
      (∀ (w : ℤ) (x : laur.1), x ∈ laur.2.2.2.1 w → reflect x ∈ laur.2.2.2.1 w) →
      (∀ (j : ℕ) (k : ℤ) (f : laur.1),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k (reflect f) =
          (-1 : ℂ) ^ j * LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k f) →
      ∃ (Z : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : BulkIdx[d]),
        coneBulkCoefficient data β ν (Z x) = reflect (coneBulkCoefficient data β ν x)) ∧
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : BulkIdx[d]) (z : ℕ) (k : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
            (coneBulkCoefficient data β ν (Z x)) =
          (-1 : ℂ) ^ z * LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
            (coneBulkCoefficient data β ν x)) ∧
      (∀ x y : coneBulkCompletedAlgebra data, Z (x * y) = Z x * Z y) ∧
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) Z ∧
      (∀ r : ℂ, Z (algebraMap ℂ (coneBulkCompletedAlgebra data) r) =
        algebraMap ℂ (coneBulkCompletedAlgebra data) r) := by
  intro reflect hr_grad hr_coeff
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  let S := laur.1
  let B := NatBulkSuperPolynomialAlgebra ℂ d
  let SM := S ⊗[ℂ] AddMonoidAlgebra ℂ M
  let RawP := SM ⊗[ℂ] B
  set T : RawP →ₗ[ℂ] RawP :=
    TensorProduct.map (TensorProduct.map reflect.toLinearMap LinearMap.id) LinearMap.id with hT
  set zRaw : RawP →ₐ[ℂ] RawP :=
    Algebra.TensorProduct.map (Algebra.TensorProduct.map reflect (AlgHom.id ℂ _))
      (AlgHom.id ℂ _) with hzRaw
  have hTeq : T = zRaw.toLinearMap := by
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul sm b =>
      induction sm using TensorProduct.inductionOn with
      | add sm₁ sm₂ hsm₁ hsm₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, hsm₁, hsm₂]
      | tmul s m =>
        rw [hT, hzRaw, AlgHom.coe_toLinearMap,
          TensorProduct.map_tmul, TensorProduct.map_tmul,
          Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.toLinearMap_apply, LinearMap.id_apply, LinearMap.id_apply,
          AlgHom.id_apply, AlgHom.id_apply]
  have hT_lin : ∀ x : RawP, zRaw.toLinearMap x = T x := fun x => by rw [hTeq]
  have hgrade : ∀ (w : ℤ) (x : RawP), x ∈ data.grading w → zRaw.toLinearMap x ∈ data.grading w := by
    intro w x hx
    rw [← hTeq]
    obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
    let GS : TauCeti.InternalGrading ℂ S ℤ := ⟨laur.2.2.2.1, hS_int⟩
    let GM : TauCeti.InternalGrading ℂ (AddMonoidAlgebra ℂ M) ℤ :=
      ⟨AddMonoidAlgebra.gradeBy ℂ degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
    let GB : TauCeti.InternalGrading ℂ B ℤ :=
      ⟨fun u => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent ℂ d (u, p),
        (superPolyBulkFiltration ℂ d).2.1⟩
    let GSM := TauCeti.InternalGrading.tensorProduct GS GM
    rw [hgrad_eq] at hx ⊢
    refine GSM.tensorProduct_piece_le_of_add_eq GB
      (C := ((GSM.tensorProduct GB).piece w).comap T) ?_ hx
    intro u₁ u₂ hu sm hsm b hb
    change T (sm ⊗ₜ[ℂ] b) ∈ (GSM.tensorProduct GB).piece w
    rw [hT, TensorProduct.map_tmul, ← hu]
    have hsm' : (TensorProduct.map reflect.toLinearMap LinearMap.id) sm ∈ GSM.piece u₁ := by
      refine GS.tensorProduct_piece_le_of_add_eq GM
        (C := (GSM.piece u₁).comap (TensorProduct.map reflect.toLinearMap LinearMap.id)) ?_ hsm
      intro v₁ v₂ hv a ha m hm
      change (TensorProduct.map reflect.toLinearMap LinearMap.id) (a ⊗ₜ[ℂ] m) ∈
        GSM.piece u₁
      rw [TensorProduct.map_tmul, ← hv]
      exact TauCeti.InternalGrading.tmul_mem_tensorProduct GS GM (hr_grad v₁ a ha) hm
    exact TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB hsm' hb
  have hJ : ∀ (n : ℕ) (x : RawP), x ∈ data.J n → zRaw.toLinearMap x ∈ data.J n := by
    intro n x hx
    have hJ_eq := data.J_eq
    change x ∈ (data.J n).restrictScalars ℂ at hx
    rw [← hTeq]
    change T x ∈ (data.J n).restrictScalars ℂ
    rw [hJ_eq n] at hx ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s', m, b, rfl, hmb⟩
      rw [hT, TensorProduct.map_tmul, TensorProduct.map_tmul]
      exact Submodule.subset_span ⟨reflect s', m, b, rfl, hmb⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [map_add]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [map_smul]; exact Submodule.smul_mem _ c hu
  let Z : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data :=
    liftQuotientCompletionMap data.quotData (fun _ _ => rfl) zRaw.toLinearMap hgrade hJ
  have hcoeff_Z : ∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : BulkIdx[d]),
      coneBulkCoefficient data β ν (Z x) = reflect (coneBulkCoefficient data β ν x) := by
    intro x β ν
    let N := coneBulkCoefficientLevel wt β ν
    have hlevel := liftQuotientCompletionMap_levelLift data.quotData (fun _ _ => rfl) zRaw.toLinearMap
      hgrade hJ N (coneTensorCoefficient (R := ℂ) (S := S) (M := M) d β ν)
      (coneTensorCoefficient_eq_zero_of_mem data β ν)
      reflect.toLinearMap (fun g => by
        rw [hT_lin, hT]
        exact coneTensorCoefficient_map (d := d) (q := β) (mb := ν) reflect.toLinearMap g)
    rw [coneBulkCoefficient_eq_levelLift data β ν (Z x),
      coneBulkCoefficient_eq_levelLift data β ν x]
    exact hlevel x
  have hcoeff : ∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : BulkIdx[d])
      (z : ℕ) (k : ℤ),
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
          (coneBulkCoefficient data β ν (Z x)) =
        (-1 : ℂ) ^ z * LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
          (coneBulkCoefficient data β ν x) := by
    intro x β ν z k
    rw [hcoeff_Z x β ν]
    exact hr_coeff z k _
  have hmap : ∀ x y : coneBulkCompletedAlgebra data, Z (x * y) = Z x * Z y :=
    fun x y => liftQuotientCompletionMap_map_mul data.quotData (fun _ _ => rfl) zRaw hgrade hJ x y
  have hcont : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) Z :=
    liftQuotientCompletionMap_continuous data.quotData (fun _ _ => rfl) zRaw.toLinearMap hgrade hJ
  have hscal : ∀ r : ℂ, Z (algebraMap ℂ (coneBulkCompletedAlgebra data) r) =
      algebraMap ℂ (coneBulkCompletedAlgebra data) r :=
    (liftQuotientCompletionMap_scalar_unit data.quotData (fun _ _ => rfl) zRaw hgrade hJ).1
  exact ⟨Z, hcoeff_Z, hcoeff, hmap, hcont, hscal⟩

/-- Over an abstract graded Laurent completion and abstract cone-bulk data, the linear map
that multiplies every Laurent coefficient of a bulk monomial by `(-1)` to the power of its
number of odd bulk coordinates lifts to a continuous complex-linear endomorphism of the
completed cone-bulk algebra that is multiplicative and fixes the algebra-map images of the
complex scalars. Abstract-completion twin of `parity_completion_exists`. -/
theorem parityLM_exists {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 M inferInstance degM wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∃ P : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data,
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : BulkIdx[d]),
        coneBulkCoefficient data β ν (P x) =
          ((-1 : ℂ) ^ ν.2.card) • coneBulkCoefficient data β ν x) ∧
      (∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : BulkIdx[d]) (z : ℕ) (k : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
            (coneBulkCoefficient data β ν (P x)) =
          (-1 : ℂ) ^ ν.2.card * LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
            (coneBulkCoefficient data β ν x)) ∧
      (∀ x y : coneBulkCompletedAlgebra data, P (x * y) = P x * P y) ∧
      @Continuous _ _ (degreewiseCompletionTopology data.quotData)
        (degreewiseCompletionTopology data.quotData) P ∧
      (∀ r : ℂ, P (algebraMap ℂ (coneBulkCompletedAlgebra data) r) =
        algebraMap ℂ (coneBulkCompletedAlgebra data) r) := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  obtain ⟨π, hπ_tmul, hπ_lin, -⟩ := coneBulkParityRawMap_general_exists ℂ laur.1 M d
  let S := laur.1
  let B := NatBulkSuperPolynomialAlgebra ℂ d
  let SM := S ⊗[ℂ] AddMonoidAlgebra ℂ M
  let RawP := SM ⊗[ℂ] B
  let pB := natBulkSuperParityMap ℂ d
  have hπ_linP : ∀ x : RawP,
      π.toLinearMap x = LinearMap.lTensor _ pB x := fun x => hπ_lin x
  have hgrade : ∀ (w : ℤ) (x : RawP), x ∈ data.grading w →
      π.toLinearMap x ∈ data.grading w := by
    intro w x hx
    rw [hπ_linP]
    exact coneBulkParityLTensor_preservesGrading_general ℂ laur.1 laur.2.2.2.1 M degM wt d
      data w x hx
  have hJ_eq := data.J_eq
  have hJ : ∀ (n : ℕ) (x : RawP), x ∈ data.J n → π.toLinearMap x ∈ data.J n := by
    intro n x hx
    change x ∈ (data.J n).restrictScalars ℂ at hx
    change π.toLinearMap x ∈ (data.J n).restrictScalars ℂ
    rw [hJ_eq n] at hx ⊢
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨s', m, b, rfl, hmb⟩
      rw [hπ_linP ((s' ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b), LinearMap.lTensor_def,
        TensorProduct.map_tmul, LinearMap.id_apply]
      exact Submodule.subset_span ⟨s', m, pB b, rfl,
        hmb.elim Or.inl (fun hb =>
          Or.inr (natConeBulkSuperParityMap_preservesFiltration ℂ d n b hb))⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      rw [map_smul]
      exact Submodule.smul_mem _ c hu
  let E : Type := {a : Pos // Even (d a)}
  let O : Type := {a : Pos // Odd (d a)}
  let Bb : Module.Basis ((E →₀ ℕ) × Finset O) ℂ B :=
    (MvPolynomial.basisMonomials E ℂ).tensorProduct (Finsupp.basisSingleOne).ExteriorAlgebra
  have hBbasis : ∀ (mb : BulkIdx[d]),
      pB (Bb mb) = ((-1 : ℂ) ^ mb.2.card) • Bb mb := by
    intro mb
    rw [show Bb mb = (MvPolynomial.basisMonomials E ℂ) mb.1 ⊗ₜ[ℂ]
        (Finsupp.basisSingleOne).ExteriorAlgebra mb.2 from
      Module.Basis.tensorProduct_apply _ _ _ _]
    rw [show pB = natBulkSuperParityMap ℂ d from rfl, natBulkSuperParityMap_tmul]
    simp [TauCeti.ExteriorAlgebra.involute_basis]
  have hrepr : ∀ (b : B) (mb : BulkIdx[d]),
      Bb.repr (pB b) mb = (-1 : ℂ) ^ mb.2.card * Bb.repr b mb := by
    intro b mb
    conv_lhs => rw [← Bb.linearCombination_repr b]
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
      ← Finsupp.applyAddHom_apply, map_sum]
    simp only [Finsupp.applyAddHom_apply, hBbasis,
      smul_comm (Bb.repr b _), map_smul, Finsupp.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply]
    rw [Finset.sum_eq_single mb]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot
      simp [Finsupp.notMem_support_iff.mp hnot]
  have hfP : ∀ (g : RawP) (β : M) (ν : BulkIdx[d]),
      coneTensorCoefficient (R := ℂ) (S := S) (M := M) d β ν (π.toLinearMap g) =
        ((-1 : ℂ) ^ ν.2.card) •
          coneTensorCoefficient (R := ℂ) (S := S) (M := M) d β ν g := by
    intro g β ν
    induction g using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | tmul sm b =>
      induction sm using TensorProduct.inductionOn with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
      | tmul s m =>
        rw [show π.toLinearMap ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b) =
            (s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] pB b from by
              rw [hπ_linP ((s ⊗ₜ[ℂ] m) ⊗ₜ[ℂ] b), LinearMap.lTensor_def,
                TensorProduct.map_tmul, LinearMap.id_apply]]
        rw [coneTensorCoefficient_tmul, coneTensorCoefficient_tmul, hrepr]
        change ((-1 : ℂ) ^ ν.2.card * (Bb.repr b) ν) • (m.coeff β • s) =
          (-1 : ℂ) ^ ν.2.card • ((Bb.repr b) ν • (m.coeff β • s))
        simp only [← smul_smul, mul_assoc]
  let P : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data :=
    liftQuotientCompletionMap data.quotData (fun _ _ => rfl) π.toLinearMap hgrade hJ
  have hcoeff_P : ∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : BulkIdx[d]),
      coneBulkCoefficient data β ν (P x) =
        ((-1 : ℂ) ^ ν.2.card) • coneBulkCoefficient data β ν x := by
    intro x β ν
    let N := coneBulkCoefficientLevel wt β ν
    let φ : S →ₗ[ℂ] S :=
      { toFun := fun s => ((-1 : ℂ) ^ ν.2.card) • s
        map_add' := fun a b => smul_add _ _ _
        map_smul' := fun c a => by simp [smul_smul, mul_comm] }
    have hlevel := liftQuotientCompletionMap_levelLift data.quotData (fun _ _ => rfl) π.toLinearMap
      hgrade hJ N
      (coneTensorCoefficient (R := ℂ) (S := S) (M := M) d β ν)
      (coneTensorCoefficient_eq_zero_of_mem data β ν)
      φ (fun g => hfP g β ν)
    rw [coneBulkCoefficient_eq_levelLift data β ν (P x),
      coneBulkCoefficient_eq_levelLift data β ν x]
    exact hlevel x
  have hcoeff : ∀ (x : coneBulkCompletedAlgebra data) (β : M) (ν : BulkIdx[d])
      (z : ℕ) (k : ℤ),
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
          (coneBulkCoefficient data β ν (P x)) =
        (-1 : ℂ) ^ ν.2.card * LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
          (coneBulkCoefficient data β ν x) := by
    intro x β ν z k
    rw [hcoeff_P x β ν]
    exact (LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k).map_smul _ _
      |>.trans (by simp)
  have hmap : ∀ x y : coneBulkCompletedAlgebra data, P (x * y) = P x * P y :=
    fun x y => liftQuotientCompletionMap_map_mul data.quotData (fun _ _ => rfl) π hgrade hJ x y
  have hcont : @Continuous _ _ (degreewiseCompletionTopology data.quotData)
      (degreewiseCompletionTopology data.quotData) P :=
    liftQuotientCompletionMap_continuous data.quotData (fun _ _ => rfl) π.toLinearMap hgrade hJ
  have hscal : ∀ r : ℂ, P (algebraMap ℂ (coneBulkCompletedAlgebra data) r) =
      algebraMap ℂ (coneBulkCompletedAlgebra data) r :=
    (liftQuotientCompletionMap_scalar_unit data.quotData (fun _ _ => rfl) π hgrade hJ).1
  exact ⟨P, hcoeff_P, hcoeff, hmap, hcont, hscal⟩

/-- The cone-bulk coefficient of a pure Laurent-scalar image is the scalar at `(0, 0)`. -/
theorem coneBulkCoefficient_scalC
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f : M →+ ℤ} {w : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance f w d)
    (s : laur.1) (β : M) (ν : BulkIdx[d]) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkCoefficient data β ν (ScalC[data, s]) =
      if (β, ν) = ((0 : M), (0, ∅)) then s else 0 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have hWord :
      (List.map (fun a => BulkC[data, d, a.1] ^ ((0 : EvenIdx[d] →₀ ℕ) a))
          (Finset.sort (0 : EvenIdx[d] →₀ ℕ).support)).prod *
        (List.map (fun a' => BulkC[data, d, a'.1])
          (Finset.sort (∅ : Finset OddIdx[d]))).prod =
      1 := by
    simp [Finsupp.support_zero, Finset.sort_empty]
  have hC0 : CurveC[data, (0 : M)] = ScalC[data, (1 : laur.1)] := by
    rw [show AddMonoidAlgebra.single (0 : M) (1 : ℂ) = (1 : AddMonoidAlgebra ℂ M) from rfl]
  have hScalmul : ScalC[data, s] * ScalC[data, (1 : laur.1)] = ScalC[data, s] := by
    rw [show ScalC[data, s] * ScalC[data, (1 : laur.1)] =
        degreewiseCompletionCanonicalMap data.quotData
          (((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) * (((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) from (map_mul _ _ _).symm]
    congr 1
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have heq : ScalC[data, s] = ScalC[data, s] * CurveC[data, (0 : M)] *
      ((List.map (fun a => BulkC[data, d, a.1] ^ ((0 : EvenIdx[d] →₀ ℕ) a))
          (Finset.sort (0 : EvenIdx[d] →₀ ℕ).support)).prod *
        (List.map (fun a' => BulkC[data, d, a'.1])
          (Finset.sort (∅ : Finset OddIdx[d]))).prod) := by
    rw [hWord, hC0, hScalmul, mul_one]
  have hmain := coneBulkCoefficient_monomial data s (0 : M) ((0, ∅) : BulkIdx[d]) β ν
  rw [← heq] at hmain
  exact hmain

/-- The cone-bulk coefficient of the curve generator `Q_k` is `1` at `(k, 0)` only. -/
theorem coneBulkCoefficient_curveC
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f : M →+ ℤ} {w : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance f w d)
    (k : M) (β : M) (ν : BulkIdx[d]) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkCoefficient data β ν (CurveC[data, k]) =
      if (β, ν) = (k, (0, ∅)) then (1 : laur.1) else 0 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have hWord :
      (List.map (fun a => BulkC[data, d, a.1] ^ ((0 : EvenIdx[d] →₀ ℕ) a))
          (Finset.sort (0 : EvenIdx[d] →₀ ℕ).support)).prod *
        (List.map (fun a' => BulkC[data, d, a'.1])
          (Finset.sort (∅ : Finset OddIdx[d]))).prod =
      1 := by
    simp [Finsupp.support_zero, Finset.sort_empty]
  have hS1C : ScalC[data, (1 : laur.1)] * CurveC[data, k] = CurveC[data, k] := by
    rw [show ScalC[data, (1 : laur.1)] * CurveC[data, k] =
        degreewiseCompletionCanonicalMap data.quotData
          ((((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) *
            ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single k (1 : ℂ)) ⊗ₜ[ℂ] 1)) from (map_mul _ _ _).symm]
    congr 1
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have heq : CurveC[data, k] = ScalC[data, (1 : laur.1)] * CurveC[data, k] *
      ((List.map (fun a => BulkC[data, d, a.1] ^ ((0 : EvenIdx[d] →₀ ℕ) a))
          (Finset.sort (0 : EvenIdx[d] →₀ ℕ).support)).prod *
        (List.map (fun a' => BulkC[data, d, a'.1])
          (Finset.sort (∅ : Finset OddIdx[d]))).prod) := by
    rw [hWord, mul_one, hS1C]
  have hmain := coneBulkCoefficient_monomial data (1 : laur.1) k (0, ∅) β ν
  rw [← heq] at hmain
  exact hmain

/-- The cone-bulk coefficient of the bulk generator `b_a` is `1` at its own bulk monomial only. -/
theorem coneBulkCoefficient_bulkC
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f : M →+ ℤ} {w : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance f w d)
    (a : Pos) (β : M) (ν : BulkIdx[d]) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    coneBulkCoefficient data β ν (BulkC[data, d, a]) =
      if (β, ν) = ((0 : M), (if h : Even (d a) then
            ((Finsupp.single (⟨a, h⟩ : EvenIdx[d]) (1 : ℕ), (∅ : Finset OddIdx[d])) : BulkIdx[d])
          else ((0 : EvenIdx[d] →₀ ℕ),
            ({(⟨a, Nat.not_even_iff_odd.mp h⟩ : OddIdx[d])} : Finset OddIdx[d]))))
      then (1 : laur.1) else 0 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have hC0 : CurveC[data, (0 : M)] = ScalC[data, (1 : laur.1)] := by
    rw [show AddMonoidAlgebra.single (0 : M) (1 : ℂ) = (1 : AddMonoidAlgebra ℂ M) from rfl]
  have hScalmul : ScalC[data, (1 : laur.1)] * ScalC[data, (1 : laur.1)] = ScalC[data, (1 : laur.1)] := by
    rw [show ScalC[data, (1 : laur.1)] * ScalC[data, (1 : laur.1)] =
        degreewiseCompletionCanonicalMap data.quotData
          ((((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) * (((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)) from
      (map_mul _ _ _).symm]
    congr 1
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have h1scale : ScalC[data, (1 : laur.1)] * BulkC[data, d, a] = BulkC[data, d, a] := by
    rw [show ScalC[data, (1 : laur.1)] * BulkC[data, d, a] =
        degreewiseCompletionCanonicalMap data.quotData
          ((((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1) * ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)) from
      (map_mul _ _ _).symm]
    congr 1
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  by_cases h : Even (d a)
  · rw [dite_eq_left h]
    have hWord :
        (List.map (fun a' => BulkC[data, d, a'.1] ^ ((Finsupp.single (⟨a, h⟩ : EvenIdx[d]) (1 : ℕ)) a'))
            (Finset.sort (Finsupp.single (⟨a, h⟩ : EvenIdx[d]) (1 : ℕ)).support)).prod *
          (List.map (fun a' => BulkC[data, d, a'.1])
            (Finset.sort (∅ : Finset OddIdx[d]))).prod =
        BulkC[data, d, a] := by
      rw [Finsupp.support_single (⟨a, h⟩ : EvenIdx[d]) one_ne_zero, Finset.sort_singleton]
      simp
    have heq : ScalC[data, (1 : laur.1)] * CurveC[data, (0 : M)] *
          ((List.map (fun a' => BulkC[data, d, a'.1] ^ ((Finsupp.single (⟨a, h⟩ : EvenIdx[d]) (1 : ℕ)) a'))
              (Finset.sort (Finsupp.single (⟨a, h⟩ : EvenIdx[d]) (1 : ℕ)).support)).prod *
            (List.map (fun a' => BulkC[data, d, a'.1])
              (Finset.sort (∅ : Finset OddIdx[d]))).prod) =
        BulkC[data, d, a] := by
      rw [hWord, hC0, hScalmul, h1scale]
    have hmain := coneBulkCoefficient_monomial data (1 : laur.1) (0 : M)
      ((Finsupp.single (⟨a, h⟩ : EvenIdx[d]) (1 : ℕ), (∅ : Finset OddIdx[d])) : BulkIdx[d]) β ν
    rw [heq] at hmain
    exact hmain
  · rw [dite_eq_right h]
    have hWord :
        (List.map (fun a' => BulkC[data, d, a'.1] ^ ((0 : EvenIdx[d] →₀ ℕ) a'))
            (Finset.sort (0 : EvenIdx[d] →₀ ℕ).support)).prod *
          (List.map (fun a' => BulkC[data, d, a'.1])
            (Finset.sort ({(⟨a, Nat.not_even_iff_odd.mp h⟩ : OddIdx[d])} : Finset OddIdx[d]))).prod =
        BulkC[data, d, a] := by
      rw [Finsupp.support_zero, Finset.sort_empty, Finset.sort_singleton]
      simp
    have heq : ScalC[data, (1 : laur.1)] * CurveC[data, (0 : M)] *
          ((List.map (fun a' => BulkC[data, d, a'.1] ^ ((0 : EvenIdx[d] →₀ ℕ) a'))
              (Finset.sort (0 : EvenIdx[d] →₀ ℕ).support)).prod *
            (List.map (fun a' => BulkC[data, d, a'.1])
              (Finset.sort ({(⟨a, Nat.not_even_iff_odd.mp h⟩ : OddIdx[d])} : Finset OddIdx[d]))).prod) =
        BulkC[data, d, a] := by
      rw [hWord, hC0, hScalmul, h1scale]
    have hmain := coneBulkCoefficient_monomial data (1 : laur.1) (0 : M)
      (((0 : EvenIdx[d] →₀ ℕ),
        ({(⟨a, Nat.not_even_iff_odd.mp h⟩ : OddIdx[d])} : Finset OddIdx[d])) : BulkIdx[d]) β ν
    rw [heq] at hmain
    exact hmain

/-- A map of a graded cone-bulk completion to another such completion that carries
truncation-zero elements at level `m` to truncation-zero elements at level `n` is
continuous for the completion topology. Two-completion variant of
`continuous_of_truncation_control`. -/
theorem continuous_of_truncation_control_signs
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f g : M →+ ℤ} {w v : M →+ ℝ}
    {d t : Pos → ℕ}
    (D : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance f w d)
    (E : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance g v t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E),
      (∀ n : ℕ, ∃ m : ℕ, ∀ x : coneBulkCompletedAlgebra D,
        ConeBulkTruncationZero D m x → ConeBulkTruncationZero E n (σ x)) →
      @Continuous _ _ (degreewiseCompletionTopology D.quotData)
        (degreewiseCompletionTopology E.quotData) σ := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro σ hcontrol
  let A := coneBulkCompletedAlgebra D
  let B := coneBulkCompletedAlgebra E
  let truncD (n : ℕ) (x : A) : (w : ℤ) → (D.quotData.quotientTower w).obj (Opposite.op n) :=
    fun w => (D.quotData.quotientTower w).limπ n (degreewiseCompletionComponent D.quotData x w)
  let truncE (n : ℕ) (y : B) : (w : ℤ) → (E.quotData.quotientTower w).obj (Opposite.op n) :=
    fun w => (E.quotData.quotientTower w).limπ n (degreewiseCompletionComponent E.quotData y w)
  have hnhdsD : ∀ x : A, @nhds A (degreewiseCompletionTopology D.quotData) x =
      ⨅ n : ℕ, Filter.comap (truncD n) (pure (truncD n x)) := by
    intro x
    change @nhds A (⨅ n : ℕ, TopologicalSpace.induced
      (fun (x : A) (w : ℤ) =>
        (D.quotData.quotientTower w).limπ n (degreewiseCompletionComponent D.quotData x w)) ⊥) x = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace ((w : ℤ) → (D.quotData.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology ((w : ℤ) → (D.quotData.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  have hnhdsE : ∀ y : B, @nhds B (degreewiseCompletionTopology E.quotData) y =
      ⨅ n : ℕ, Filter.comap (truncE n) (pure (truncE n y)) := by
    intro y
    change @nhds B (⨅ n : ℕ, TopologicalSpace.induced
      (fun (y : B) (w : ℤ) =>
        (E.quotData.quotientTower w).limπ n (degreewiseCompletionComponent E.quotData y w)) ⊥) y = _
    rw [nhds_iInf]
    refine iInf_congr fun n => ?_
    let : TopologicalSpace ((w : ℤ) → (E.quotData.quotientTower w).obj (Opposite.op n)) := ⊥
    have : DiscreteTopology ((w : ℤ) → (E.quotData.quotientTower w).obj (Opposite.op n)) :=
      discreteTopology_bot _
    rw [nhds_induced, nhds_discrete]
  let : TopologicalSpace A := degreewiseCompletionTopology D.quotData
  let : TopologicalSpace B := degreewiseCompletionTopology E.quotData
  have hcomp_subD : ∀ (p q : A) (u : ℤ),
      degreewiseCompletionComponent D.quotData (p - q) u =
        degreewiseCompletionComponent D.quotData p u -
          degreewiseCompletionComponent D.quotData q u := by
    intro p q u
    unfold degreewiseCompletionComponent
    exact map_sub (DirectSum.component ℂ ℤ (fun i => ↥((D.quotData.quotientTower i).lim)) u) p q
  have hcomp_subE : ∀ (p q : B) (u : ℤ),
      degreewiseCompletionComponent E.quotData (p - q) u =
        degreewiseCompletionComponent E.quotData p u -
          degreewiseCompletionComponent E.quotData q u := by
    intro p q u
    unfold degreewiseCompletionComponent
    exact map_sub (DirectSum.component ℂ ℤ (fun i => ↥((E.quotData.quotientTower i).lim)) u) p q
  have htrunc_sub : ∀ n (x y : A),
      truncD n (x - y) = truncD n x - truncD n y := by
    intro n x y
    funext w
    change (D.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent D.quotData (x - y) w) =
      (D.quotData.quotientTower w).limπ n (degreewiseCompletionComponent D.quotData x w) -
        (D.quotData.quotientTower w).limπ n (degreewiseCompletionComponent D.quotData y w)
    rw [hcomp_subD]
    exact map_sub ((D.quotData.quotientTower w).limπ n) _ _
  rw [continuous_iff_continuousAt]
  intro x
  change Filter.Tendsto σ (𝓝 x) (𝓝 (σ x))
  rw [hnhdsD x, hnhdsE (σ x), Filter.tendsto_iInf]
  intro n
  obtain ⟨m, hm⟩ := hcontrol n
  rw [Filter.tendsto_comap_iff, Filter.tendsto_pure]
  filter_upwards [Filter.mem_iInf_of_mem m
    (Filter.preimage_mem_comap (m := truncD m) (t := {truncD m x}) (by simp))] with y hy
  change truncD m y = truncD m x at hy
  have hdiff : truncD m (y - x) = 0 := by
    rw [htrunc_sub, hy, sub_self]
  have hzC : ConeBulkTruncationZero D m (y - x) :=
    coneBulkTruncationZero_of_components D m (y - x) (fun w => congrFun hdiff w)
  have hz : ∀ w : ℤ, (E.quotData.quotientTower w).limπ n
      (degreewiseCompletionComponent E.quotData (σ (y - x)) w) = 0 :=
    fun w => coneBulkTruncationZero_component E n (σ (y - x)) (hm (y - x) hzC) w
  have hσy_sub : σ (y - x) = σ y - σ x := map_sub σ y x
  have hz' : truncE n (σ y) = truncE n (σ x) := by
    funext w
    have hw : (E.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent E.quotData (σ y - σ x) w) = 0 := by
      rw [← hσy_sub]
      exact hz w
    have hw' : (E.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent E.quotData (σ y) w) -
        (E.quotData.quotientTower w).limπ n
          (degreewiseCompletionComponent E.quotData (σ x) w) = 0 := by
      rw [← map_sub]
      change (E.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent E.quotData (σ y - σ x) w) = 0 at hw
      rw [hcomp_subE] at hw
      exact hw
    exact sub_eq_zero.mp hw'
  exact hz'

/-- Two elements whose cone-bulk coefficients agree on every `(curve class, bulk monomial)`
coefficient agree. Both sides are compared coefficientwise in the Laurent completion. -/
theorem eq_of_coeff_ℂ
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f : M →+ ℤ} {w : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance f w d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (x y : coneBulkCompletedAlgebra data),
    (∀ (q : M) (mb : BulkIdx[d]) (p : ℕ) (n : ℤ),
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data q mb x) =
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data q mb y)) →
    x = y := by
  intro x y h
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  have hsub : x - y = 0 := by
    apply coneBulkCoefficient_separation data
    intro q mb
    rw [map_sub]
    apply LaurentCompletionPresentation.eq_zero_of_coefficient laur.2.2.2.2 _
    intro p n
    rw [map_sub]
    exact sub_eq_zero.mpr (h q mb p n)
  exact sub_eq_zero.mp hsub

/-- On the algebra generated by the Laurent scalars, the curve monomials and the bulk
coordinates, σ intertwines the two `z ↦ -z` linear maps `ZD` and `ZE`. Helper for
`coneBulkMap_signs` (induction on `Algebra.adjoin_induction`). -/
lemma zsign_eqOn_adjoin
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f g : M →+ ℤ} {w v : M →+ ℝ}
    {d t : Pos → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d)
    (E : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ g v t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E)
      (hscalar : ∀ x : laur.1, σ (laurentConeBulkScalar du laur M f w d D x) =
        laurentConeBulkScalar du laur M g v t E x)
      (hcurve : ∀ k : M, σ ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.1 k)
      (hbulk : ∀ (a : Pos) (c : M) (mb : BulkIdx[t]) (p : ℕ) (n : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient E c mb
            (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a))) ≠ 0 →
          p = 0 ∧ (mb.2.card : ZMod 2) = (d a : ZMod 2))
      (ZD : coneBulkCompletedAlgebra D →ₗ[ℂ] coneBulkCompletedAlgebra D)
      (ZE : coneBulkCompletedAlgebra E →ₗ[ℂ] coneBulkCompletedAlgebra E)
      (reflect : laur.1 →ₐ[ℂ] laur.1)
      (hZDScal : ∀ s : laur.1, ZD (laurentConeBulkScalar du laur M f w d D s) =
        laurentConeBulkScalar du laur M f w d D (reflect s))
      (hZEScal : ∀ s : laur.1, ZE (laurentConeBulkScalar du laur M g v t E s) =
        laurentConeBulkScalar du laur M g v t E (reflect s))
      (hZDCurve : ∀ k : M, ZD ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M f w d D).2.2.1 k)
      (hZECurve : ∀ k : M, ZE ((laurentConeBulkGenerators du laur M g v t E).2.2.1 k) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.1 k)
      (hZDBulk : ∀ a : Pos, ZD ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a) =
        (laurentConeBulkGenerators du laur M f w d D).2.2.2 a)
      (hZElaur : ∀ (x : coneBulkCompletedAlgebra E) (β : M) (ν : BulkIdx[t]) (z : ℕ) (k : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
            (coneBulkCoefficient E β ν (ZE x)) =
          (-1 : ℂ) ^ z * LaurentCompletionPresentation.coefficient laur.2.2.2.2 z k
            (coneBulkCoefficient E β ν x))
      (hZDmap : ∀ x y : coneBulkCompletedAlgebra D, ZD (x * y) = ZD x * ZD y)
      (hZEmap : ∀ x y : coneBulkCompletedAlgebra E, ZE (x * y) = ZE x * ZE y)
      (hZDscal : ∀ r : ℂ, ZD (algebraMap ℂ (coneBulkCompletedAlgebra D) r) =
        algebraMap ℂ (coneBulkCompletedAlgebra D) r)
      (hZEscal : ∀ r : ℂ, ZE (algebraMap ℂ (coneBulkCompletedAlgebra E) r) =
        algebraMap ℂ (coneBulkCompletedAlgebra E) r),
    Set.EqOn (fun y => σ (ZD y)) (fun y => ZE (σ y))
      (↑(Algebra.adjoin ℂ
        (Set.range (laurentConeBulkScalar du laur M f w d D) ∪
          (Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.1 ∪
            Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.2))) :
        Set (coneBulkCompletedAlgebra D)) := by
  intro σ hscalar hcurve hbulk ZD ZE reflect hZDScal hZEScal
    hZDCurve hZECurve hZDBulk hZElaur hZDmap hZEmap hZDscal hZEscal
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  classical
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    show σ (ZD y) = ZE (σ y)
    rcases hy with hs | hcb
    · obtain ⟨s, rfl⟩ := Set.mem_range.mp hs
      rw [hZDScal, hscalar (reflect s), hscalar s]
      exact (hZEScal s).symm
    · rcases hcb with hc | hb
      · obtain ⟨k, rfl⟩ := Set.mem_range.mp hc
        rw [hZDCurve, hcurve, hZECurve]
      · obtain ⟨a, rfl⟩ := Set.mem_range.mp hb
        rw [hZDBulk]
        symm
        apply eq_of_coeff_ℂ laur E
        intro q mb p n
        by_cases h0 : LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient E q mb
              (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a))) = 0
        · rw [h0, hZElaur _ q mb p n, h0, mul_zero]
        · have hp0 : p = 0 := (hbulk a q mb p n h0).1
          rw [hZElaur _ q mb p n, hp0, pow_zero, one_mul]
  | algebraMap r =>
    show σ (ZD (algebraMap ℂ (coneBulkCompletedAlgebra D) r)) =
      ZE (σ (algebraMap ℂ (coneBulkCompletedAlgebra D) r))
    rw [hZDscal, AlgHom.commutes σ r, hZEscal]
  | add x y _ _ ihx ihy =>
    show σ (ZD (x + y)) = ZE (σ (x + y))
    calc σ (ZD (x + y)) = σ (ZD x + ZD y) := by rw [map_add]
      _ = σ (ZD x) + σ (ZD y) := by rw [map_add]
      _ = ZE (σ x) + ZE (σ y) := by rw [show σ (ZD x) = ZE (σ x) from ihx,
          show σ (ZD y) = ZE (σ y) from ihy]
      _ = ZE (σ x + σ y) := (map_add ZE _ _).symm
      _ = ZE (σ (x + y)) := by rw [map_add σ]
  | mul x y _ _ ihx ihy =>
    show σ (ZD (x * y)) = ZE (σ (x * y))
    calc σ (ZD (x * y)) = σ (ZD x * ZD y) := by rw [hZDmap x y]
      _ = σ (ZD x) * σ (ZD y) := by rw [map_mul σ]
      _ = ZE (σ x) * ZE (σ y) := by rw [show σ (ZD x) = ZE (σ x) from ihx,
          show σ (ZD y) = ZE (σ y) from ihy]
      _ = ZE (σ x * σ y) := (hZEmap (σ x) (σ y)).symm
      _ = ZE (σ (x * y)) := by rw [map_mul σ]

/-- On the algebra generated by the Laurent scalars, the curve monomials and the bulk
coordinates, σ intertwines the two parity-sign linear maps `PD` and `PE`. Helper for
`coneBulkMap_signs` (induction on `Algebra.adjoin_induction`). -/
lemma parity_eqOn_adjoin
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f g : M →+ ℤ} {w v : M →+ ℝ}
    {d t : Pos → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d)
    (E : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ g v t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E)
      (hscalar : ∀ x : laur.1, σ (laurentConeBulkScalar du laur M f w d D x) =
        laurentConeBulkScalar du laur M g v t E x)
      (hcurve : ∀ k : M, σ ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.1 k)
      (PD : coneBulkCompletedAlgebra D →ₗ[ℂ] coneBulkCompletedAlgebra D)
      (PE : coneBulkCompletedAlgebra E →ₗ[ℂ] coneBulkCompletedAlgebra E)
      (hPDScal : ∀ s : laur.1, PD (laurentConeBulkScalar du laur M f w d D s) =
        laurentConeBulkScalar du laur M f w d D s)
      (hPEScal : ∀ s : laur.1, PE (laurentConeBulkScalar du laur M g v t E s) =
        laurentConeBulkScalar du laur M g v t E s)
      (hPDCurve : ∀ k : M, PD ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M f w d D).2.2.1 k)
      (hPECurve : ∀ k : M, PE ((laurentConeBulkGenerators du laur M g v t E).2.2.1 k) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.1 k)
      (hPDBulk : ∀ a : Pos, PD ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a) =
        (-1 : ℂ) ^ (d a) • (laurentConeBulkGenerators du laur M f w d D).2.2.2 a)
      (hPEbulk : ∀ a : Pos, PE (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a)) =
        (-1 : ℂ) ^ (d a) • σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a))
      (hPDmap : ∀ x y : coneBulkCompletedAlgebra D, PD (x * y) = PD x * PD y)
      (hPEmap : ∀ x y : coneBulkCompletedAlgebra E, PE (x * y) = PE x * PE y)
      (hPDscal : ∀ r : ℂ, PD (algebraMap ℂ (coneBulkCompletedAlgebra D) r) =
        algebraMap ℂ (coneBulkCompletedAlgebra D) r)
      (hPEscal : ∀ r : ℂ, PE (algebraMap ℂ (coneBulkCompletedAlgebra E) r) =
        algebraMap ℂ (coneBulkCompletedAlgebra E) r),
    Set.EqOn (fun y => σ (PD y)) (fun y => PE (σ y))
      (↑(Algebra.adjoin ℂ
        (Set.range (laurentConeBulkScalar du laur M f w d D) ∪
          (Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.1 ∪
            Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.2))) :
        Set (coneBulkCompletedAlgebra D)) := by
  intro σ hscalar hcurve PD PE hPDScal hPEScal hPDCurve hPECurve hPDBulk hPEbulk
    hPDmap hPEmap hPDscal hPEscal
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  classical
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    show σ (PD y) = PE (σ y)
    rcases hy with hs | hcb
    · obtain ⟨s, rfl⟩ := Set.mem_range.mp hs
      rw [hPDScal, hscalar s, hPEScal]
    · rcases hcb with hc | hb
      · obtain ⟨k, rfl⟩ := Set.mem_range.mp hc
        rw [hPDCurve, hcurve, hPECurve]
      · obtain ⟨a, rfl⟩ := Set.mem_range.mp hb
        by_cases hE : Even (d a)
        · rw [hPEbulk a, hE.neg_one_pow, one_smul, hPDBulk, hE.neg_one_pow, one_smul]
        · have hO : Odd (d a) := Nat.not_even_iff_odd.mp hE
          rw [hPEbulk a, hO.neg_one_pow, neg_one_smul, hPDBulk, hO.neg_one_pow,
            neg_one_smul, map_neg σ]
  | algebraMap r =>
    show σ (PD (algebraMap ℂ (coneBulkCompletedAlgebra D) r)) =
      PE (σ (algebraMap ℂ (coneBulkCompletedAlgebra D) r))
    rw [hPDscal, AlgHom.commutes σ r, hPEscal]
  | add x y _ _ ihx ihy =>
    show σ (PD (x + y)) = PE (σ (x + y))
    calc σ (PD (x + y)) = σ (PD x + PD y) := by rw [map_add]
      _ = σ (PD x) + σ (PD y) := by rw [map_add]
      _ = PE (σ x) + PE (σ y) := by rw [show σ (PD x) = PE (σ x) from ihx,
          show σ (PD y) = PE (σ y) from ihy]
      _ = PE (σ x + σ y) := (map_add PE _ _).symm
      _ = PE (σ (x + y)) := by rw [map_add σ]
  | mul x y _ _ ihx ihy =>
    show σ (PD (x * y)) = PE (σ (x * y))
    calc σ (PD (x * y)) = σ (PD x * PD y) := by rw [hPDmap x y]
      _ = σ (PD x) * σ (PD y) := by rw [map_mul σ]
      _ = PE (σ x) * PE (σ y) := by rw [show σ (PD x) = PE (σ x) from ihx,
          show σ (PD y) = PE (σ y) from ihy]
      _ = PE (σ x * σ y) := (hPEmap (σ x) (σ y)).symm
      _ = PE (σ (x * y)) := by rw [map_mul σ]

/-- A continuous algebra map of completed cone-and-bulk algebras that fixes the Laurent scalars and
the curve monomials and sends every bulk coordinate to an element without `z` and of the same
parity commutes with `z ↦ -z` and with the parity sign. -/
theorem coneBulkMap_signs
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f g : M →+ ℤ} {w v : M →+ ℝ}
    {d t : {a : ℕ // 0 < a} → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d)
    (E : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ g v t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let coeffD (x : coneBulkCompletedAlgebra D) (c : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
        (p : ℕ) (n : ℤ) : ℂ :=
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient D c mb x)
    let coeffE (x : coneBulkCompletedAlgebra E) (c : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (t a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (t a)})
        (p : ℕ) (n : ℤ) : ℂ :=
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient E c mb x)
    ∀ (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E),
      (∀ x, σ (laurentConeBulkScalar du laur M f w d D x) =
        laurentConeBulkScalar du laur M g v t E x) →
      (∀ k, σ ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.1 k) →
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero D m x → ConeBulkTruncationZero E n (σ x)) →
      (∀ a c mb p n, coeffE (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a)) c mb p n ≠ 0 →
        p = 0 ∧ (mb.2.card : ZMod 2) = (d a : ZMod 2)) →
      ∀ (zD pD : coneBulkCompletedAlgebra D →ₗ[ℂ] coneBulkCompletedAlgebra D)
        (zE pE : coneBulkCompletedAlgebra E →ₗ[ℂ] coneBulkCompletedAlgebra E),
        (∀ x c mb p n, coeffD (zD x) c mb p n = (-1 : ℂ) ^ p * coeffD x c mb p n) →
        (∀ x c mb p n, coeffD (pD x) c mb p n = (-1 : ℂ) ^ mb.2.card * coeffD x c mb p n) →
        (∀ x c mb p n, coeffE (zE x) c mb p n = (-1 : ℂ) ^ p * coeffE x c mb p n) →
        (∀ x c mb p n, coeffE (pE x) c mb p n = (-1 : ℂ) ^ mb.2.card * coeffE x c mb p n) →
        ∀ x, σ (zD x) = zE (σ x) ∧ σ (pD x) = pE (σ x) := by
  intro coeffD coeffE σ hscalar hcurve htrun hbulk zD pD zE pE hzD hpD hzE hpE x
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  classical
  obtain ⟨reflect, hreflectG, hreflectC, -, -⟩ := laurentScalarReflection_exists du laur
  obtain ⟨ZD, hZDref, hZDlaur, hZDmap, hZDcont, hZDscal⟩ :=
    znegLM_exists laur D reflect hreflectG hreflectC
  obtain ⟨ZE, hZEref, hZElaur, hZEmap, hZEcont, hZEscal⟩ :=
    znegLM_exists laur E reflect hreflectG hreflectC
  obtain ⟨PD, hPDcoef, hPDlaur, hPDmap, hPDcont, hPDscal⟩ := parityLM_exists laur D
  obtain ⟨PE, hPEcoef, hPElaur, hPEmap, hPEcont, hPEscal⟩ := parityLM_exists laur E
  -- The four given maps agree with the two constructed models.
  have hzDeq : zD = ZD := by
    ext y
    apply eq_of_coeff_ℂ laur D
    intro q mb p n
    calc LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient D q mb (zD y))
        = (-1 : ℂ) ^ p * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient D q mb y) := hzD y q mb p n
      _ = LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient D q mb (ZD y)) := (hZDlaur y q mb p n).symm
  have hpDeq : pD = PD := by
    ext y
    apply eq_of_coeff_ℂ laur D
    intro q mb p n
    calc LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient D q mb (pD y))
        = (-1 : ℂ) ^ mb.2.card * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient D q mb y) := hpD y q mb p n
      _ = LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient D q mb (PD y)) := (hPDlaur y q mb p n).symm
  have hzEeq : zE = ZE := by
    ext y
    apply eq_of_coeff_ℂ laur E
    intro q mb p n
    calc LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient E q mb (zE y))
        = (-1 : ℂ) ^ p * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient E q mb y) := hzE y q mb p n
      _ = LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient E q mb (ZE y)) := (hZElaur y q mb p n).symm
  have hpEeq : pE = PE := by
    ext y
    apply eq_of_coeff_ℂ laur E
    intro q mb p n
    calc LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient E q mb (pE y))
        = (-1 : ℂ) ^ mb.2.card * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient E q mb y) := hpE y q mb p n
      _ = LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient E q mb (PE y)) := (hPElaur y q mb p n).symm
  -- Action of the two constructed models on the generators.
  have hZDScal : ∀ s : laur.1,
      ZD (laurentConeBulkScalar du laur M f w d D s) =
        laurentConeBulkScalar du laur M f w d D (reflect s) := by
    intro s
    rw [laurentConeBulkScalar_apply du laur M f w d D s,
      laurentConeBulkScalar_apply du laur M f w d D (reflect s)]
    apply eq_of_coeff_ℂ laur D
    intro q mb p n
    rw [hZDref]
    by_cases hcond : (q, mb) = ((0 : M), ((0, ∅) : BulkIdx[d]))
    · rw [coneBulkCoefficient_scalC laur D s q mb, coneBulkCoefficient_scalC laur D (reflect s) q mb,
        if_pos hcond, if_pos hcond]
    · rw [coneBulkCoefficient_scalC laur D s q mb, coneBulkCoefficient_scalC laur D (reflect s) q mb,
        if_neg hcond, if_neg hcond, map_zero]
  have hZEScal : ∀ s : laur.1,
      ZE (laurentConeBulkScalar du laur M g v t E s) =
        laurentConeBulkScalar du laur M g v t E (reflect s) := by
    intro s
    rw [laurentConeBulkScalar_apply du laur M g v t E s,
      laurentConeBulkScalar_apply du laur M g v t E (reflect s)]
    apply eq_of_coeff_ℂ laur E
    intro q mb p n
    rw [hZEref]
    by_cases hcond : (q, mb) = ((0 : M), ((0, ∅) : BulkIdx[t]))
    · rw [coneBulkCoefficient_scalC laur E s q mb, coneBulkCoefficient_scalC laur E (reflect s) q mb,
        if_pos hcond, if_pos hcond]
    · rw [coneBulkCoefficient_scalC laur E s q mb, coneBulkCoefficient_scalC laur E (reflect s) q mb,
        if_neg hcond, if_neg hcond, map_zero]
  have hZDCurve : ∀ k : M,
      ZD ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M f w d D).2.2.1 k := by
    intro k
    rw [laurentConeBulkGenerators_curve du laur M f w d D k]
    apply eq_of_coeff_ℂ laur D
    intro q mb p n
    rw [hZDref, coneBulkCoefficient_curveC laur D k q mb]
    by_cases hcond : (q, mb) = (k, ((0, ∅) : BulkIdx[d]))
    · rw [if_pos hcond, map_one]
    · rw [if_neg hcond, map_zero]
  have hZECurve : ∀ k : M,
      ZE ((laurentConeBulkGenerators du laur M g v t E).2.2.1 k) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.1 k := by
    intro k
    rw [laurentConeBulkGenerators_curve du laur M g v t E k]
    apply eq_of_coeff_ℂ laur E
    intro q mb p n
    rw [hZEref, coneBulkCoefficient_curveC laur E k q mb]
    by_cases hcond : (q, mb) = (k, ((0, ∅) : BulkIdx[t]))
    · rw [if_pos hcond, map_one]
    · rw [if_neg hcond, map_zero]
  have hZDBulk : ∀ a : Pos,
      ZD ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a) =
        (laurentConeBulkGenerators du laur M f w d D).2.2.2 a := by
    intro a
    rw [laurentConeBulkGenerators_bulk du laur M f w d D a]
    apply eq_of_coeff_ℂ laur D
    intro q mb p n
    have hb := coneBulkCoefficient_bulkC laur D a q mb
    rw [hZDref]
    by_cases hEven : Even (d a)
    · rw [dite_eq_left hEven] at hb
      by_cases hcond : (q, mb) =
          ((0 : M), ((Finsupp.single (⟨a, hEven⟩ : EvenIdx[d]) (1 : ℕ),
            (∅ : Finset OddIdx[d])) : BulkIdx[d]))
      · rw [hb, if_pos hcond, map_one]
      · rw [hb, if_neg hcond, map_zero]
    · have hNotEven : ¬ Even (d a) := hEven
      rw [dite_eq_right hNotEven] at hb
      by_cases hcond : (q, mb) =
          ((0 : M), ((0 : EvenIdx[d] →₀ ℕ),
            ({(⟨a, Nat.not_even_iff_odd.mp hNotEven⟩ : OddIdx[d])} : Finset OddIdx[d])))
      · rw [hb, if_pos hcond, map_one]
      · rw [hb, if_neg hcond, map_zero]
  have hZEBulk : ∀ a : Pos,
      ZE ((laurentConeBulkGenerators du laur M g v t E).2.2.2 a) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.2 a := by
    intro a
    rw [laurentConeBulkGenerators_bulk du laur M g v t E a]
    apply eq_of_coeff_ℂ laur E
    intro q mb p n
    have hb := coneBulkCoefficient_bulkC laur E a q mb
    rw [hZEref]
    by_cases hEven : Even (t a)
    · rw [dite_eq_left hEven] at hb
      by_cases hcond : (q, mb) =
          ((0 : M), ((Finsupp.single (⟨a, hEven⟩ : EvenIdx[t]) (1 : ℕ),
            (∅ : Finset OddIdx[t])) : BulkIdx[t]))
      · rw [hb, if_pos hcond, map_one]
      · rw [hb, if_neg hcond, map_zero]
    · have hNotEven : ¬ Even (t a) := hEven
      rw [dite_eq_right hNotEven] at hb
      by_cases hcond : (q, mb) =
          ((0 : M), ((0 : EvenIdx[t] →₀ ℕ),
            ({(⟨a, Nat.not_even_iff_odd.mp hNotEven⟩ : OddIdx[t])} : Finset OddIdx[t])))
      · rw [hb, if_pos hcond, map_one]
      · rw [hb, if_neg hcond, map_zero]
  have hPDScal : ∀ s : laur.1,
      PD (laurentConeBulkScalar du laur M f w d D s) =
        laurentConeBulkScalar du laur M f w d D s := by
    intro s
    rw [laurentConeBulkScalar_apply du laur M f w d D s]
    apply eq_of_coeff_ℂ laur D
    intro q mb p n
    have h1 := hPDlaur (ScalC[D, s]) q mb p n
    rw [h1, coneBulkCoefficient_scalC laur D s q mb]
    by_cases hcond : (q, mb) = ((0 : M), ((0, ∅) : BulkIdx[d]))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcond
      rw [if_pos rfl]
      simp
    · rw [if_neg hcond]
      simp
  have hPEScal : ∀ s : laur.1,
      PE (laurentConeBulkScalar du laur M g v t E s) =
        laurentConeBulkScalar du laur M g v t E s := by
    intro s
    rw [laurentConeBulkScalar_apply du laur M g v t E s]
    apply eq_of_coeff_ℂ laur E
    intro q mb p n
    have h1 := hPElaur (ScalC[E, s]) q mb p n
    rw [h1, coneBulkCoefficient_scalC laur E s q mb]
    by_cases hcond : (q, mb) = ((0 : M), ((0, ∅) : BulkIdx[t]))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcond
      rw [if_pos rfl]
      simp
    · rw [if_neg hcond]
      simp
  have hPDCurve : ∀ k : M,
      PD ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M f w d D).2.2.1 k := by
    intro k
    rw [laurentConeBulkGenerators_curve du laur M f w d D k]
    apply eq_of_coeff_ℂ laur D
    intro q mb p n
    have h1 := hPDlaur (CurveC[D, k]) q mb p n
    rw [h1, coneBulkCoefficient_curveC laur D k q mb]
    by_cases hcond : (q, mb) = (k, ((0, ∅) : BulkIdx[d]))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcond
      rw [if_pos rfl]
      simp
    · rw [if_neg hcond]
      simp
  have hPECurve : ∀ k : M,
      PE ((laurentConeBulkGenerators du laur M g v t E).2.2.1 k) =
        (laurentConeBulkGenerators du laur M g v t E).2.2.1 k := by
    intro k
    rw [laurentConeBulkGenerators_curve du laur M g v t E k]
    apply eq_of_coeff_ℂ laur E
    intro q mb p n
    have h1 := hPElaur (CurveC[E, k]) q mb p n
    rw [h1, coneBulkCoefficient_curveC laur E k q mb]
    by_cases hcond : (q, mb) = (k, ((0, ∅) : BulkIdx[t]))
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcond
      rw [if_pos rfl]
      simp
    · rw [if_neg hcond]
      simp
  have hPDBulk : ∀ a : Pos,
      PD ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a) =
        (-1 : ℂ) ^ (d a) • (laurentConeBulkGenerators du laur M f w d D).2.2.2 a := by
    intro a
    rw [laurentConeBulkGenerators_bulk du laur M f w d D a]
    apply eq_of_coeff_ℂ laur D
    intro q mb p n
    have h1 := hPDlaur (BulkC[D, d, a]) q mb p n
    rw [h1,
      map_smul (coneBulkCoefficient D q mb) ((-1 : ℂ) ^ d a) (BulkC[D, d, a]),
      map_smul (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n)
        ((-1 : ℂ) ^ d a) (coneBulkCoefficient D q mb (BulkC[D, d, a])),
      smul_eq_mul]
    have hb := coneBulkCoefficient_bulkC laur D a q mb
    by_cases hEven : Even (d a)
    · rw [Even.neg_one_pow hEven]
      rw [dite_eq_left hEven] at hb
      by_cases hcond : (q, mb) =
          ((0 : M), ((Finsupp.single (⟨a, hEven⟩ : EvenIdx[d]) (1 : ℕ),
            (∅ : Finset OddIdx[d])) : BulkIdx[d]))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcond
        rw [hb, if_pos rfl]
        simp
      · rw [hb, if_neg hcond]
        simp
    · have hNotEven : ¬ Even (d a) := hEven
      have hOdd : Odd (d a) := Nat.not_even_iff_odd.mp hNotEven
      rw [Odd.neg_one_pow hOdd]
      rw [dite_eq_right hNotEven] at hb
      by_cases hcond : (q, mb) =
          ((0 : M), ((0 : EvenIdx[d] →₀ ℕ),
            ({(⟨a, Nat.not_even_iff_odd.mp hNotEven⟩ : OddIdx[d])} : Finset OddIdx[d])))
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcond
        rw [hb, if_pos rfl]
        simp
      · rw [hb, if_neg hcond]
        simp
  have hPEbulk : ∀ a : Pos,
      PE (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a)) =
        (-1 : ℂ) ^ (d a) •
          σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a) := by
    intro a
    apply eq_of_coeff_ℂ laur E
    intro q mb p n
    have h1 := hPElaur (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a)) q mb p n
    rw [h1,
      map_smul (coneBulkCoefficient E q mb) ((-1 : ℂ) ^ d a)
        (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a)),
      map_smul (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n)
        ((-1 : ℂ) ^ d a)
        (coneBulkCoefficient E q mb (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a))),
      smul_eq_mul]
    by_cases h0 : LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
        (coneBulkCoefficient E q mb
          (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a))) = 0
    · rw [h0]
      simp
    · have hcard : (mb.2.card : ZMod 2) = (d a : ZMod 2) := (hbulk a q mb p n h0).2
      have hmod : mb.2.card % 2 = d a % 2 :=
        (ZMod.natCast_eq_natCast_iff mb.2.card (d a) 2).mp hcard
      have hsign : (-1 : ℂ) ^ mb.2.card = (-1 : ℂ) ^ d a := by
        by_cases hE : Even mb.2.card
        · have hE' : Even (d a) := Nat.even_iff.mpr (hmod.symm.trans (Nat.even_iff.mp hE))
          rw [Even.neg_one_pow hE, Even.neg_one_pow hE']
        · have hO : Odd mb.2.card := Nat.not_even_iff_odd.mp hE
          have hO' : Odd (d a) := Nat.not_even_iff_odd.mp (fun he =>
            hE (Nat.even_iff.mpr (hmod.trans (Nat.even_iff.mp he))))
          rw [Odd.neg_one_pow hO, Odd.neg_one_pow hO']
      rw [hsign]
  -- The dense-adjoined generating set drops the Laurent `z` generator.
  have hSsubset : (Set.range (laurentConeBulkScalar du laur M f w d D) ∪
        ({(laurentConeBulkGenerators du laur M f w d D).1} ∪
          (Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.1 ∪
            Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.2))) ⊆
      ↑(Algebra.adjoin ℂ
        (Set.range (laurentConeBulkScalar du laur M f w d D) ∪
          (Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.1 ∪
            Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.2))) := by
    intro y hy
    rcases hy with hs | h2
    · exact Algebra.subset_adjoin (Set.mem_union_left _ hs)
    · rcases h2 with h1 | hcb
      · rw [Set.mem_singleton_iff] at h1
        subst y
        have hz1 : (laurentConeBulkGenerators du laur M f w d D).1 =
            laurentConeBulkScalar du laur M f w d D
              (laur.2.2.2.2.1.2.1 (LaurentPolynomial.C Polynomial.X)) := by
          rw [(laurentConeBulkGenerators_z_a du laur M f w d D).1, laurentConeBulkScalar_apply]
        rw [hz1]
        exact Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self _))
      · rcases hcb with hc | hb
        · exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_union_left _ hc))
        · exact Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_union_right _ hb))
  have hadj := Algebra.adjoin_le_iff.mpr hSsubset
  have hsubset : (↑(Algebra.adjoin ℂ
        (Set.range (laurentConeBulkScalar du laur M f w d D) ∪
          ({(laurentConeBulkGenerators du laur M f w d D).1} ∪
            (Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.1 ∪
              Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.2)))) :
          Set (coneBulkCompletedAlgebra D)) ⊆
      ↑(Algebra.adjoin ℂ
        (Set.range (laurentConeBulkScalar du laur M f w d D) ∪
          (Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.1 ∪
            Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.2))) :=
    fun y hy => hadj hy
  letI : TopologicalSpace (coneBulkCompletedAlgebra D) := degreewiseCompletionTopology D.quotData
  letI : TopologicalSpace (coneBulkCompletedAlgebra E) := degreewiseCompletionTopology E.quotData
  letI : T2Space (coneBulkCompletedAlgebra E) := (degreewiseCompletionDenseRange E.quotData).1
  have hdense' : @Dense (coneBulkCompletedAlgebra D)
      (degreewiseCompletionTopology D.quotData)
      (↑(Algebra.adjoin ℂ
        (Set.range (laurentConeBulkScalar du laur M f w d D) ∪
          (Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.1 ∪
            Set.range (laurentConeBulkGenerators du laur M f w d D).2.2.2))) :
        Set (coneBulkCompletedAlgebra D)) :=
    Dense.mono hsubset (bulkFreeSubstitutionCanonicalAdjoinDense du laur f w D)
  -- Continuity of the four composites.
  have hcontσ : @Continuous (coneBulkCompletedAlgebra D) (coneBulkCompletedAlgebra E)
      (degreewiseCompletionTopology D.quotData) (degreewiseCompletionTopology E.quotData) σ :=
    continuous_of_truncation_control_signs laur D E σ htrun
  have hΦcont := hcontσ.comp hZDcont
  have hΨcont := hZEcont.comp hcontσ
  have hΦPcont := hcontσ.comp hPDcont
  have hΨPcont := hPEcont.comp hcontσ
  have hEqZ := zsign_eqOn_adjoin laur D E σ hscalar hcurve hbulk
    ZD ZE reflect hZDScal hZEScal hZDCurve hZECurve hZDBulk hZElaur hZDmap hZEmap
    hZDscal hZEscal
  have hEqP := parity_eqOn_adjoin laur D E σ hscalar hcurve
    PD PE hPDScal hPEScal hPDCurve hPECurve hPDBulk hPEbulk hPDmap hPEmap hPDscal hPEscal
  have hfun := Continuous.ext_on hdense' hΦcont hΨcont hEqZ
  have hfunP := Continuous.ext_on hdense' hΦPcont hΨPcont hEqP
  constructor
  · rw [hzDeq, hzEeq]
    exact congrFun hfun x
  · rw [hpDeq, hpEeq]
    exact congrFun hfunP x

end HodgeAtoms

