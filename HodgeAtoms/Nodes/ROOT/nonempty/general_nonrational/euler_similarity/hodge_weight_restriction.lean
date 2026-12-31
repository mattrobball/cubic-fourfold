module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.RingQuot
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.equivariance_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.weight_two_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.circle_action_intertwining
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import Mathlib.CategoryTheory.Adhesive.Subobject
import Mathlib.Data.Sum.Interval

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

set_option cleanup.letToHave false in
/-- The matrix specialization of the decomposition map first takes the quotient by the
connection variable and then takes coefficients in the image of the descended parameter
projection. This predicate asserts that the specialized map carries the indicated
base-changed subspaces bijectively onto one another. -/
def IsWeightTwoSpecializationBijective
    {T V VX VZ : Type} [Ring T] [Algebra ℂ T]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ] {m LX LXt LZ : ℕ}
    (z : T) (σ₀ : T →ₐ[ℂ] T) (hz : σ₀ z = z)
    (cV : Module.Basis (Fin LXt) ℂ V)
    (cX : Module.Basis (Fin LX) ℂ VX)
    (cZ : Module.Basis (Fin LZ) ℂ VZ)
    (Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T))
    (VXt : Submodule ℂ V) (VW : Submodule ℂ (VX × (Fin m → VZ))) : Prop :=
    let rel := fun x y : T => x = z ∧ y = 0
    let Λ := RingQuot rel
    let ev₀ := RingQuot.mkAlgHom ℂ rel
    let descend (s : T →ₐ[ℂ] T) (hs : s z = z) : Λ →ₐ[ℂ] Λ :=
      RingQuot.liftAlgHom ℂ ⟨ev₀.comp s, by
        rintro x y ⟨hx, hy⟩
        change ev₀ (s x) = ev₀ (s y)
        rw [hx, hy, hs, map_zero]
        exact RingQuot.mkAlgHom_rel ℂ (show rel z 0 from ⟨rfl, rfl⟩)⟩
    let restrictBulk := descend σ₀ hz
    let ΛA := restrictBulk.range
    let W := VX × (Fin m → VZ)
    let bW : Module.Basis (Fin LX ⊕ ((_ : Fin m) × Fin LZ)) ℂ W :=
      cX.prod (Pi.basis fun _ : Fin m => cZ)
    let eCod : ((VX ⊗[ℂ] T) × (Fin m → (VZ ⊗[ℂ] T))) ≃ₗ[ℂ] (T ⊗[ℂ] W) :=
      ((LinearEquiv.prodCongr (TensorProduct.comm ℂ VX T)
          (LinearEquiv.piCongrRight fun _ => TensorProduct.comm ℂ VZ T)).trans
        (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
          (TensorProduct.piRight ℂ ℂ T (fun _ : Fin m => VZ)).symm)).trans
        (TensorProduct.prodRight ℂ ℂ T VX (Fin m → VZ)).symm
    let ΨC : T ⊗[ℂ] V ≃ₗ[ℂ] T ⊗[ℂ] W :=
      ((TensorProduct.comm ℂ T V).trans Ψ).trans eCod
    ∀ (Ψ₀ : Λ ⊗[ℂ] V →ₗ[Λ] Λ ⊗[ℂ] W)
      (_hΨ₀ : ∀ i j,
        (bW.baseChange Λ).repr (Ψ₀ (cV.baseChange Λ j)) i =
          ev₀ ((bW.baseChange T).repr (ΨC (cV.baseChange T j)) i))
      (P : ΛA ⊗[ℂ] V →ₗ[ΛA] ΛA ⊗[ℂ] W)
      (_hP : ∀ i j,
        (bW.baseChange ΛA).repr (P (cV.baseChange ΛA j)) i =
          restrictBulk.rangeRestrict ((bW.baseChange Λ).repr (Ψ₀ (cV.baseChange Λ j)) i)),
      Set.BijOn P (VXt.baseChange ΛA : Set (ΛA ⊗[ℂ] V))
        (VW.baseChange ΛA : Set (ΛA ⊗[ℂ] W))

/-- Absorption under the row-image convention: `bulkLinearSubstitution b jXt Mz`
sends `b (jXt gamma)` to `sum_alpha Mz gamma alpha • b (jXt alpha)` (row `gamma`)
and fixes `b k` for `k` outside the image of `jXt`, while `sigma_0` acts as an
arbitrary bulk-free substitution `u` that keeps the `SXt`-indexed coordinates
and sends the off-`SXt` indexed coordinates to `0`. If the columns of `Mz` at
`SXt` are unit columns, then `sigma_0.comp sigma_z = sigma_0`. -/
private theorem bulkFreeSubstitution_comp_absorb
    {T : Type} [Ring T] [Algebra ℂ T] [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] {db : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C db z a Q b)
    {LXt : ℕ} (jXt : Fin (LXt + 1) → {k : ℕ // 0 < k}) (hjXt : Function.Injective jXt)
    (SXt : Finset (Fin (LXt + 1)))
    (Mz : Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ)
    (hMz_fix : ∀ α ∈ SXt, ∀ β, Mz β α = if β = α then 1 else 0)
    (u : {k : ℕ // 0 < k} → T)
    (hu : ∀ α, u (jXt α) = if α ∈ SXt then b (jXt α) else 0)
    (σ₀ σ_z : T →ₐ[ℂ] T)
    (hσ₀ : IsBulkFreeSubstitution ops σ₀ u)
    (hσ_z : IsBulkFreeSubstitution ops σ_z
      (bulkLinearSubstitution b jXt Mz)) :
    σ₀.comp σ_z = σ₀ := by
  have hcoord (α : Fin (LXt + 1)) :
      σ₀ (b (jXt α)) = if α ∈ SXt then b (jXt α) else 0 :=
    (hσ₀.1.2.2.2.2 (jXt α)).trans (hu α)
  refine isBulkFreeSubstitution_unique ops
    ⟨⟨hσ₀.1.1.comp hσ_z.1.1, ?_, ?_, ?_, ?_⟩, ?_⟩ hσ₀
  · simp [hσ_z.1.2.1, hσ₀.1.2.1]
  · simp [hσ_z.1.2.2.1, hσ₀.1.2.2.1]
  · intro q
    simp [hσ_z.1.2.2.2.1, hσ₀.1.2.2.2.1]
  · intro k
    rw [AlgHom.comp_apply, hσ_z.1.2.2.2.2]
    by_cases hk : ∃ β, jXt β = k
    · obtain ⟨β, rfl⟩ := hk
      rw [bulkLinearSubstitution_apply_of_mem _ _ _ hjXt, map_sum]
      refine (Finset.sum_eq_single β ?_ ?_).trans ?_
      · intro α _ hαβ
        by_cases hα : α ∈ SXt
        · rw [map_smul, hMz_fix α hα β, ite_eq_right (Ne.symm hαβ), zero_smul]
        · rw [map_smul, hcoord, ite_eq_right hα, smul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ β))
      · refine Eq.trans ?_ (hu β).symm
        by_cases hβ : β ∈ SXt
        · rw [map_smul, hMz_fix β hβ β, ite_eq_left rfl, one_smul, hcoord, ite_eq_left hβ]
        · rw [map_smul, hcoord, ite_eq_right hβ, smul_zero]
    · rw [bulkLinearSubstitution_apply_of_not_mem _ _ _ _ hk]
      exact hσ₀.1.2.2.2.2 k
  · intro x hx
    change σ₀ (σ_z x) = x
    rw [hσ_z.2 x hx, hσ₀.2 x hx]

private theorem ringQuot_restrictBulk_fix
    {T : Type} [Ring T] [Algebra ℂ T] (z : T)
    (σ₀ σ_z : T →ₐ[ℂ] T) (hs₀ : σ₀ z = z) (hs_z : σ_z z = z)
    (habsorb : σ₀.comp σ_z = σ₀) :
    let rel := fun x y : T => x = z ∧ y = 0
    let Λ := RingQuot rel
    let ev₀ := RingQuot.mkAlgHom ℂ rel
    let descend (s : T →ₐ[ℂ] T) (hs : s z = z) : Λ →ₐ[ℂ] Λ :=
      RingQuot.liftAlgHom ℂ ⟨ev₀.comp s, by
        rintro x y ⟨hx, hy⟩
        change ev₀ (s x) = ev₀ (s y)
        rw [hx, hy, hs, map_zero]
        exact RingQuot.mkAlgHom_rel ℂ (show rel z 0 from ⟨rfl, rfl⟩)⟩
    let restrictBulk := descend σ₀ hs₀
    let σ_Λ := descend σ_z hs_z
    (∀ f : T, ev₀ (σ_z f) = σ_Λ (ev₀ f)) ∧
      (∀ f : Λ, restrictBulk.rangeRestrict (σ_Λ f) = restrictBulk.rangeRestrict f) := by
  intro rel Λ ev₀ descend restrictBulk σ_Λ
  have descend_eval (s : T →ₐ[ℂ] T) (hs : s z = z) (x : T) :
      descend s hs (ev₀ x) = ev₀ (s x) :=
    RingQuot.liftAlgHom_mkAlgHom_apply ℂ (ev₀.comp s) _ x
  refine ⟨fun f => (descend_eval σ_z hs_z f).symm, fun f => ?_⟩
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ rel f
  apply Subtype.ext
  change restrictBulk (σ_Λ (ev₀ x)) = restrictBulk (ev₀ x)
  rw [descend_eval σ_z hs_z x]
  exact (descend_eval σ₀ hs₀ (σ_z x)).trans
    ((congrArg ev₀ (DFunLike.congr_fun habsorb x)).trans (descend_eval σ₀ hs₀ x).symm)

set_option cleanup.letToHave false in
/-- General specialization step: for a coefficient-linear isomorphism `Psi`
equivariant for the row-image linear substitutions of circle matrices `M`
(column-fixing on `SXt`, degree-preserving), applying the quotient-by-`z`
coefficient homomorphism and then the descended `sigma_0` range restriction
to matrix entries gives a bijection on base-changed simultaneous weight-two
eigenspaces. -/
private theorem hodgeWeightRestriction_core
    {T V VX VZ : Type} [Ring T] [Algebra ℂ T] [τA : TopologicalSpace T]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup VX] [Module ℂ VX]
    [AddCommGroup VZ] [Module ℂ VZ]
    {C : Type} [AddCommMonoid C] {db : {k : ℕ // 0 < k} → ℕ}
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C db z a Q b)
    {m LX LXt LZ : ℕ}
    (jXt : Fin (LXt + 1) → {k : ℕ // 0 < k}) (hjXt : Function.Injective jXt)
    (eXt : Fin (LXt + 1) → ℕ) (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (cV : Module.Basis (Fin (LXt + 1)) ℂ V)
    (cX : Module.Basis (Fin (LX + 1)) ℂ VX)
    (cZ : Module.Basis (Fin (LZ + 1)) ℂ VZ)
    (τc : Fin (LX + 1) → T) (ςc : Fin m → Fin (LZ + 1) → T)
    (Ψ : V ⊗[ℂ] T ≃ₗ[ℂ] (VX ⊗[ℂ] T) × (Fin m → VZ ⊗[ℂ] T))
    (hΨ : ∀ (f : T) (y : V ⊗[ℂ] T),
      Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j)))
    (SXt : Finset (Fin (LXt + 1)))
    (u : {k : ℕ // 0 < k} → T)
    (hu : ∀ α, u (jXt α) = if α ∈ SXt then b (jXt α) else 0)
    (σ₀ : T →ₐ[ℂ] T)
    (hσ₀ : IsBulkFreeSubstitution ops σ₀ u)
    (M : Circle → Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ)
    (MX : Circle → Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ)
    (MZ : Circle → Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ)
    (hM_deg : ∀ (z_c : Circle) (β α : Fin (LXt + 1)), M z_c β α ≠ 0 → eXt β = eXt α)
    (hM_fix : ∀ (z_c : Circle) (α : Fin (LXt + 1)), α ∈ SXt → ∀ β, M z_c β α = if β = α then 1 else 0)
    (hEquiv : ∀ z_c : Circle,
      ∀ σ : T →ₐ[ℂ] T,
        IsBulkFreeSubstitution ops σ (bulkLinearSubstitution b jXt (M z_c)) →
        (∀ σ' : T →ₐ[ℂ] T,
          IsBulkFreeSubstitution ops σ' (bulkLinearSubstitution b jXt (M z_c)) →
          σ' = σ) →
        IsSubstitutionEquivariant cV cX cZ σ (M z_c) (MX z_c) (MZ z_c) τc ςc Ψ)
    (VXt : Submodule ℂ V)
    (VW : Submodule ℂ (VX × (Fin m → VZ)))
    (hVXt_eig : (VXt : Set V) =
      {v : V | ∀ z_c : Circle, Matrix.toLin cV cV (M z_c) v = (z_c : ℂ) ^ (2 : ℤ) • v})
    (hVW_eig : (VW : Set (VX × (Fin m → VZ))) =
      {w : VX × (Fin m → VZ) | ∀ z_c : Circle,
        ((Matrix.toLin cX cX (MX z_c)).prodMap
          (LinearMap.pi fun j => (Matrix.toLin cZ cZ (MZ z_c)).comp (LinearMap.proj j))) w =
            (z_c : ℂ) ^ (2 : ℤ) • w})
    (hChild2 : ∀ (K B B' V' W' I₁ I₂ : Type) [Field K] [Ring B] [Ring B']
      [Algebra K B] [Algebra K B']
      [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
      (bV : Module.Basis I₁ K V') (bW : Module.Basis I₂ K W')
      (σ₀' : B →ₐ[K] B) (ρ : B →ₐ[K] B'),
      (∀ f : B, ρ (σ₀' f) = ρ f) →
      ∀ (M' : V' →ₗ[K] V') (G' : W' →ₗ[K] W')
        (Ψ₀ : B ⊗[K] V' →ₗ[B] B ⊗[K] W')
        (P : B' ⊗[K] V' →ₗ[B'] B' ⊗[K] W'),
        (∀ i j,
          (bW.baseChange B').repr (P (bV.baseChange B' j)) i =
            ρ ((bW.baseChange B).repr (Ψ₀ (bV.baseChange B j)) i)) →
        (∀ y : B ⊗[K] V',
          (TensorProduct.map σ₀'.toLinearMap LinearMap.id)
              (Ψ₀ ((TensorProduct.map LinearMap.id M') y)) =
            (TensorProduct.map LinearMap.id G')
              (Ψ₀ ((TensorProduct.map σ₀'.toLinearMap LinearMap.id) y))) →
        ∀ y : B' ⊗[K] V',
          P ((TensorProduct.map LinearMap.id M') y) =
            (TensorProduct.map LinearMap.id G') (P y)) :
    IsWeightTwoSpecializationBijective z σ₀ hσ₀.1.2.1 cV cX cZ Ψ VXt VW := by
  unfold IsWeightTwoSpecializationBijective
  intro rel Λ ev₀ descend restrictBulk ΛA W bW eCod ΨC Ψ₀ hΨ₀ P hP
  obtain ⟨ΨA, hΨA_eq, hΨA_equiv⟩ := hodgeWeightRestriction_equivarianceBridge cV cX cZ Ψ hΨ
  have hΨ₀' : ∀ i j,
      (bW.baseChange Λ).repr (Ψ₀ (cV.baseChange Λ j)) i =
        ev₀ ((bW.baseChange T).repr (ΨA (cV.baseChange T j)) i) := by
    intro i j
    rw [hΨ₀ i j, hΨA_eq]
  obtain ⟨eP, heP_eq, _⟩ := hodgeWeightRestrictionChild4 cV bW
    ev₀.toRingHom restrictBulk.rangeRestrict.toRingHom ΨA P
    (fun i j => (hP i j).trans (congrArg restrictBulk.rangeRestrict (hΨ₀' i j)))
  let Mlin : Circle → V →ₗ[ℂ] V := fun z_c => Matrix.toLin cV cV (M z_c)
  let Glin : Circle → W →ₗ[ℂ] W := fun z_c =>
    (Matrix.toLin cX cX (MX z_c)).prodMap
      (LinearMap.pi fun j => (Matrix.toLin cZ cZ (MZ z_c)).comp (LinearMap.proj j))
  have hinter : ∀ (z_c : Circle) (y : ΛA ⊗[ℂ] V),
      eP ((TensorProduct.map LinearMap.id (Mlin z_c)) y) =
        (TensorProduct.map LinearMap.id (Glin z_c)) (eP y) := by
    intro z_c y
    have hPeq : ∀ u, eP u = P u := fun u => congrArg (fun f : _ →ₗ[ΛA] _ => f u) heP_eq
    rw [hPeq, hPeq]
    have hdeg_db : ∀ β α, M z_c β α ≠ 0 → db (jXt β) = db (jXt α) := by
      intro β α hne
      rw [hdegreeXt β, hdegreeXt α]
      exact hM_deg z_c β α hne
    obtain ⟨σ_z, hσ_z⟩ := isBulkFreeSubstitution_linear_exists ops jXt hjXt (M z_c) hdeg_db
    have hsub_eq := hEquiv z_c σ_z hσ_z (fun σ' hσ' => isBulkFreeSubstitution_unique ops hσ' hσ_z)
    have hΨA_z := hΨA_equiv σ_z (M z_c) (MX z_c) (MZ z_c) τc ςc hsub_eq
    let σ_Λ := descend σ_z hσ_z.1.2.1
    have habsorb : σ₀.comp σ_z = σ₀ :=
      bulkFreeSubstitution_comp_absorb ops jXt hjXt SXt (M z_c) (hM_fix z_c)
        u hu σ₀ σ_z hσ₀ hσ_z
    obtain ⟨hcomm_Λ, hρ_fix⟩ :=
      ringQuot_restrictBulk_fix z σ₀ σ_z hσ₀.1.2.1 hσ_z.1.2.1 habsorb
    have hΨ₀_z := hodgeWeightRestrictionChild1 cV bW ev₀ σ_z σ_Λ hcomm_Λ
      (Mlin z_c) (Glin z_c) ΨA Ψ₀ hΨ₀' hΨA_z
    exact hChild2 ℂ Λ ΛA V W _ _
      cV bW σ_Λ restrictBulk.rangeRestrict hρ_fix (Mlin z_c) (Glin z_c) Ψ₀ P hP hΨ₀_z y
  obtain ⟨eV, heV⟩ := hodgeWeightRestriction_weightTwoBaseChange
    (fun z_c : Circle => (z_c : ℂ) ^ (2 : ℤ)) Mlin Glin VXt VW hVXt_eig hVW_eig eP hinter
  have hlin (x : ΛA ⊗[ℂ] V) : eP x = P x :=
    congrArg (fun f : _ →ₗ[ΛA] _ => f x) heP_eq
  have hres (x : VXt.baseChange ΛA) : (eV x : ΛA ⊗[ℂ] W) = P x.1 :=
    (heV x).trans (hlin x.1)
  refine ⟨fun x hx => ?_, fun x _ y _ h => ?_, fun y hy => ?_⟩
  · exact (hres ⟨x, hx⟩) ▸ (eV ⟨x, hx⟩).property
  · exact eP.injective ((hlin x).trans (h.trans (hlin y).symm))
  · let v : VW.baseChange ΛA := ⟨y, hy⟩
    exact ⟨(eV.symm v).1, (eV.symm v).2,
      (hres (eV.symm v)).symm.trans (congrArg Subtype.val (eV.apply_symm_apply v))⟩


section

attribute [local irreducible] quantumPoincareBasis smoothCenterBlowupVariety
attribute [local irreducible] hodgeClassSpaces smoothProjectiveBettiHodgeStructure
attribute [local irreducible] hodgeGroupComplexPointActionHom Offline.hodgeGroupComplexCirclePointHom
attribute [local irreducible] complexPointULiftToBetti
attribute [local irreducible] smoothProjectiveHodgeGroupMatrices blowupDecompositionComponents
attribute [local irreducible] IsDecompositionIntertwining IsSubstitutionEquivariant

set_option cleanup.letToHave false in
/-- Application of the general specialization step to the blowup setting with
an abstract coefficient algebra `T`: `Psi` is an isomorphism, `sigma_0` is the
bulk-free projection to the `SXt` coordinates, and the specialized algebra is
`T/(z)` with coefficients restricted to the range of the descended `sigma_0`.
Circle matrices from the Hodge group actions supply the hypotheses of
`hodgeWeightRestriction_core` via `hodgeWeightRestriction_circleActionIntertwining`. -/
private theorem hodgeWeightRestriction_applyCircle
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) k)))
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) k)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun k =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) k)))
    (SXt : Finset (Fin (LXt + 1)))
    (hSXt : IsHodgeAdaptedBasis (smoothCenterBlowupVariety X I r hr hcodim) φXt SXt)
    (T : Type) [Ring T] [Algebra ℂ T] (τA : TopologicalSpace T)
    (C : Type) [AddCommMonoid C] (db : {k : ℕ // 0 < k} → ℕ)
    (z a : T) (Q : C → T) (b : {k : ℕ // 0 < k} → T)
    (ops : @LaurentConeBulkOperators T _ _ τA C _ db z a Q b)
    (jXt : Fin (LXt + 1) → {k : ℕ // 0 < k}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (τc : Fin (LX + 1) → T) (ςc : Fin (r - 1) → Fin (LZ + 1) → T)
    (Ψ : Hℂ[smoothCenterBlowupVariety X I r hr hcodim] ⊗[ℂ] T ≃ₗ[ℂ]
      (Hℂ[X] ⊗[ℂ] T) × (Fin (r - 1) → Hℂ[Z] ⊗[ℂ] T))
    (hΨ : ∀ (f : T) (y : Hℂ[smoothCenterBlowupVariety X I r hr hcodim] ⊗[ℂ] T),
      Ψ (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) y) =
        (LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) (Ψ y).1,
          fun j => LinearMap.lTensor _ (LinearMap.mulLeft ℂ f) ((Ψ y).2 j)))
    (u : {k : ℕ // 0 < k} → T)
    (hu : ∀ α, u (jXt α) = if α ∈ SXt then b (jXt α) else 0)
    (σ₀ : T →ₐ[ℂ] T)
    (hσ₀ : @IsBulkFreeSubstitution T _ _ τA C _ db z a Q b ops σ₀ u)
    (hH : ∀ M ∈ @smoothProjectiveHodgeGroupMatrices
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) k : Type))
      _ _ (componentwiseBettiHodgeFacts (smoothCenterBlowupVariety X I r hr hcodim).over).1
      (smoothProjectiveBettiHodgeStructure (smoothCenterBlowupVariety X I r hr hcodim).over)
      (Fin (LXt + 1)) inferInstance inferInstance φXt,
      ∃ (MX : Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ) (MZ : Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ),
        IsDecompositionIntertwining φXt φX φZ
          (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).1
          (blowupDecompositionComponents X Z I eZ r hr hcodim n hn hnZ hrn).2 M MX MZ ∧
        ∀ σ : T →ₐ[ℂ] T,
          @IsBulkFreeSubstitution T _ _ τA C _ db z a Q b ops σ (bulkLinearSubstitution b jXt M) →
          (∀ σ' : T →ₐ[ℂ] T,
            @IsBulkFreeSubstitution T _ _ τA C _ db z a Q b ops σ' (bulkLinearSubstitution b jXt M) →
            σ' = σ) →
          IsSubstitutionEquivariant (quantumPoincareBasis (smoothCenterBlowupVariety X I r hr hcodim) φXt).1
            (quantumPoincareBasis X φX).1 (quantumPoincareBasis Z φZ).1 σ M MX MZ τc ςc Ψ) :
    let Xt := smoothCenterBlowupVariety X I r hr hcodim
    let VXt : Submodule ℂ Hℂ[Xt] :=
      ((hodgeClassSpaces Xt).1.2).map (complexPointULiftToBetti Xt.over).toLinearMap
    let VX : Submodule ℂ Hℂ[X] :=
      ((hodgeClassSpaces X).1.2).map (complexPointULiftToBetti X.over).toLinearMap
    let VZ : Submodule ℂ Hℂ[Z] :=
      ((hodgeClassSpaces Z).1.2).map (complexPointULiftToBetti Z.over).toLinearMap
    let VW := VX.prod (Submodule.pi Set.univ fun _ : Fin (r - 1) => VZ)
    IsWeightTwoSpecializationBijective z σ₀ hσ₀.1.2.1
      (quantumPoincareBasis Xt φXt).1 (quantumPoincareBasis X φX).1
      (quantumPoincareBasis Z φZ).1 Ψ VXt VW := by
  intro Xt VXt VX VZ VW
  let bV := (quantumPoincareBasis Xt φXt).1
  let HXt := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Xt.over)) k : Type)
  let : FiniteDimensional ℚ HXt := (componentwiseBettiHodgeFacts Xt.over).1
  let DXt := smoothProjectiveBettiHodgeStructure Xt.over
  let DX := smoothProjectiveBettiHodgeStructure X.over
  let DZ := smoothProjectiveBettiHodgeStructure Z.over
  let matXt : Circle → Matrix (Fin (LXt + 1)) (Fin (LXt + 1)) ℂ := fun z_c =>
    LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φXt) (Algebra.TensorProduct.basis ℂ φXt)
      (hodgeGroupComplexPointActionHom HXt DXt
        (Offline.hodgeGroupComplexCirclePointHom HXt DXt z_c)).toLinearMap
  let matX : Circle → Matrix (Fin (LX + 1)) (Fin (LX + 1)) ℂ := fun z_c =>
    LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φX) (Algebra.TensorProduct.basis ℂ φX)
      (DX.complexWeightAction z_c).toLinearMap
  let matZ : Circle → Matrix (Fin (LZ + 1)) (Fin (LZ + 1)) ℂ := fun z_c =>
    LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φZ) (Algebra.TensorProduct.basis ℂ φZ)
      (DZ.complexWeightAction z_c).toLinearMap
  have hCirc := hodgeWeightRestriction_circleActionIntertwining X Z I eZ r hr hcodim n hn hnZ hrn
    LX φX LXt φXt eXt hφXt LZ φZ SXt hSXt
  exact @hodgeWeightRestriction_core T Hℂ[Xt] Hℂ[X] Hℂ[Z] _ _ τA
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    C _ db z a Q b ops
    (r - 1) LX LXt LZ jXt hjXt eXt hdegreeXt
    bV (quantumPoincareBasis X φX).1 (quantumPoincareBasis Z φZ).1
    τc ςc Ψ hΨ SXt u hu σ₀ hσ₀
    matXt matX matZ hCirc.2.1 hCirc.2.2.1
    (fun z_c σ hσ huniq => by
      obtain ⟨matX', matZ', hint, hequiv⟩ := hH (matXt z_c) (hCirc.1 z_c)
      have hpair := hCirc.2.2.2.1 z_c matX' matZ' hint
      have hX : matX' = matX z_c := hpair.1
      have hZ : matZ' = matZ z_c := hpair.2
      rw [← hX, ← hZ]
      exact hequiv σ hσ huniq)
    VXt VW hCirc.2.2.2.2.1 hCirc.2.2.2.2.2
    (hodgeWeightRestrictionChild2 Xt).2.2.2.2.2

end

section

attribute [local irreducible] fourierInitialConstants masterCenterNormalData blowupTargetCompletion
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] hodgeClassSpaces smoothProjectiveBettiHodgeStructure
attribute [local irreducible] hodgeGroupComplexPointActionHom Offline.hodgeGroupComplexCirclePointHom
attribute [local irreducible] complexPointULiftToBetti iritaniZConnection
attribute [local irreducible] smoothProjectiveHodgeGroupMatrices blowupDecompositionComponents
attribute [local irreducible] IsDecompositionIntertwining IsSubstitutionEquivariant

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

set_option cleanup.letToHave false in
/-- In the blowup decomposition setting of `iritani_decomposition` and
`decomposition_hodge_equivariance`, let `D` be `Hod_X̃(ℂ)`-equivariant decomposition data
(`IritaniHodgeEquivariance`) over the common coefficient algebra `𝔸 = blowupCoefficientRings`,
and let `SXt` pick out a homogeneous rational Hodge basis of `A_X̃` (`IsHodgeAdaptedBasis`).
The quotient `Λ = 𝔸/(z)` specializes the connection variable to zero. A formal series of the
form `c₀ + z * y` thus has the same image as its constant term `c₀`. The bulk-free substitution
`σ₀` restricts the cohomology parameter to the Hodge coordinates. It fixes `z` and therefore
descends to `Λ`, where its image is the restricted algebra `Λ_A`. If `Ψ₀` is obtained from `Ψ = D.2.2.1` by
extracting the `z^0` coefficient entrywise and `P` is obtained from `Ψ₀` by restricting the
parameter along `σ₀`, then `P` maps `V_X̃ ⊗_ℂ Λ_A` bijectively onto
`(V_X ⊕ V_Z^{⊕(r - 1)}) ⊗_ℂ Λ_A`, where each `V_Y = ⊕_{p - q = 2} H^{p,q}(Y)` is taken from
`hodgeClassSpaces`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction"]
theorem hodgeWeightRestriction
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db))))
      grading 𝒜 F)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (_hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg hstruct)
    (hH : IritaniHodgeEquivariance X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ
      τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (SXt : Finset (Fin (LXt + 1))) (hSXt : IsHodgeAdaptedBasis X̃ φXt SXt)
    (σ₀ : 𝔸 →ₐ[ℂ] 𝔸)
    (hσ₀ : @IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if k ∈ SXt.image jXt then b k else 0)) :
    let VXt : Submodule ℂ Hℂ[X̃] :=
      ((hodgeClassSpaces X̃).1.2).map (complexPointULiftToBetti X̃.over).toLinearMap
    let VX : Submodule ℂ Hℂ[X] :=
      ((hodgeClassSpaces X).1.2).map (complexPointULiftToBetti X.over).toLinearMap
    let VZ : Submodule ℂ Hℂ[Z] :=
      ((hodgeClassSpaces Z).1.2).map (complexPointULiftToBetti Z.over).toLinearMap
    let VW := VX.prod (Submodule.pi Set.univ fun _ : Fin (r - 1) => VZ)
    IsWeightTwoSpecializationBijective z σ₀ hσ₀.1.2.1
      (quantumPoincareBasis X̃ φXt).1 (quantumPoincareBasis X φX).1
      (quantumPoincareBasis Z φZ).1 D.2.2.1 VXt VW :=
    @hodgeWeightRestriction_applyCircle X Z I _ _ eZ r hr hcodim n hn hnZ hrn
      LX φX LXt φXt eXt hφXt LZ φZ SXt hSXt
      𝔸 (inferInstance : Ring 𝔸) (inferInstance : Algebra ℂ 𝔸) τA
      ((equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1) inferInstance
      db z a Q b ops jXt hjXt.injective hdegreeXt
      D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1 D.2.2.2
      (fun k => if k ∈ SXt.image jXt then b k else 0)
      (fun α => by simp [hjXt.injective.eq_iff])
      σ₀ hσ₀ hH

set_option cleanup.letToHave false in
/-- Variant of `hodgeWeightRestriction` for injective coordinate maps `jX`, `jXt`, `jZ`
and the discard-outside bulk substitution `fun k => if ∃ α ∉ SXt, jXt α = k then 0 else b k`
supplied by `IsHodgeRestrictedDecomposition`. -/
theorem hodgeWeightRestriction_of_discardOutside
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db))))
      grading 𝒜 F)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (_hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (n : ℕ) (hn : SmoothOfRelativeDimension n X.over.hom)
    (hnZ : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)) (hrn : r ≤ n)
    (D : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ hg hstruct)
    (hH : IritaniHodgeEquivariance X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ
      τA z a Q b ops n hn hnZ hrn hg hstruct D)
    (SXt : Finset (Fin (LXt + 1))) (hSXt : IsHodgeAdaptedBasis X̃ φXt SXt)
    (σ₀ : 𝔸 →ₐ[ℂ] 𝔸)
    (hσ₀ : @IsBulkFreeSubstitution 𝔸 _ _ τA _ _ db z a Q b ops σ₀
      (fun k => if ∃ α ∉ SXt, jXt α = k then 0 else b k)) :
    let VXt : Submodule ℂ Hℂ[X̃] :=
      ((hodgeClassSpaces X̃).1.2).map (complexPointULiftToBetti X̃.over).toLinearMap
    let VX : Submodule ℂ Hℂ[X] :=
      ((hodgeClassSpaces X).1.2).map (complexPointULiftToBetti X.over).toLinearMap
    let VZ : Submodule ℂ Hℂ[Z] :=
      ((hodgeClassSpaces Z).1.2).map (complexPointULiftToBetti Z.over).toLinearMap
    let VW := VX.prod (Submodule.pi Set.univ fun _ : Fin (r - 1) => VZ)
    IsWeightTwoSpecializationBijective z σ₀ hσ₀.1.2.1
      (quantumPoincareBasis X̃ φXt).1 (quantumPoincareBasis X φX).1
      (quantumPoincareBasis Z φZ).1 D.2.2.1 VXt VW :=
    @hodgeWeightRestriction_applyCircle X Z I _ _ eZ r hr hcodim n hn hnZ hrn
      LX φX LXt φXt eXt hφXt LZ φZ SXt hSXt
      𝔸 (inferInstance : Ring 𝔸) (inferInstance : Algebra ℂ 𝔸) τA
      ((equivariantCurveLattice ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2.1.1) inferInstance
      db z a Q b ops jXt hjXt hdegreeXt
      D.1.1.1 (fun j => (D.2.1 j).1.1) D.2.2.1 D.2.2.2
      (fun k => if ∃ α ∉ SXt, jXt α = k then 0 else b k)
      (fun α => by
        by_cases hα : α ∈ SXt
        · have hnot : ¬ ∃ β ∉ SXt, jXt β = jXt α := by
            rintro ⟨β, hβ, heq⟩
            exact hβ (hjXt heq ▸ hα)
          rw [ite_eq_right hnot, ite_eq_left hα]
        · have hex : ∃ β ∉ SXt, jXt β = jXt α := ⟨α, hα, rfl⟩
          rw [ite_eq_left hex, ite_eq_right hα])
      σ₀ hσ₀ hH

end

end HodgeAtoms
