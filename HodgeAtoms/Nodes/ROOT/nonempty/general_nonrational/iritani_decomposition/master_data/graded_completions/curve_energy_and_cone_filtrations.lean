module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations.homogeneous_module_completion
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.MonoidAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.NativeFilteredGradedModuleCompletion

namespace HodgeAtoms.CurveEnergyAndConeFiltrations

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- Over a field `K`, with coefficients in a commutative ring `R`, these are the curve-energy
and cone-weight filtrations, integer gradings, and degreewise homogeneous module completions for
the `M_W`, `C_X`, and `C_{X̃}` monoid sectors of the degeneration blowup
`W = Bl_{Z × {0}}(X × ℙ¹_K)`. Here `X` and its smooth closed center are integral and projective
as specified by the arguments.

The `M_W` sector uses the ample curve energy `e_ω` on `W`; the `C_X` and `C_{X̃}` sectors use
additive real-valued functionals that are strictly positive on every nonzero element of their
respective additive monoids. For each real `t`, `F_t` is the `R`-submodule spanned by monomials
of weight at least `t`. Multiplication sends `F_s * F_t` into `F_{s + t}`. Each resulting
`ℤ`-graded module is completed as the direct sum over `w : ℤ` of the inverse limits
`lim_n K_w / (F_n ∩ K_w)` via `NativeFilteredGradedModuleCompletion.completion`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations"]
noncomputable def curveEnergyAndConeFiltrations
    {K : Type} [Field K] (R : Type) [CommRing R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (ω : AmpleRealDivisorClass C[X,I].blowUp) :
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let NW := oneCycleGroup (C[X,I].blowUp) ⧸
      (⨅ L : InvertibleSheaf (C[X,I].blowUp), (oneCyclePairing w L).ker)
    let MW : AddSubmonoid NW := effectiveNumericalCurveClasses w
    let lat := equivariantCurveLattice (K := K) R X I r hr hcodim model g
    let CX : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.1
    let CXtilde : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.2
    ∀ (φX : (NX × (Fin 3 → ℤ)) →+ ℝ),
      (∀ x ∈ CX, x ≠ 0 → 0 < φX x) →
      ∀ (φXtilde : (NX × (Fin 3 → ℤ)) →+ ℝ),
        (∀ x ∈ CXtilde, x ≠ 0 → 0 < φXtilde x) →
        (ℝ → Submodule R (AddMonoidAlgebra R MW)) ×
        (ℝ → Submodule R (AddMonoidAlgebra R CX)) ×
        (ℝ → Submodule R (AddMonoidAlgebra R CXtilde)) ×
        (ℤ → Submodule R (AddMonoidAlgebra R MW)) ×
        (ℤ → Submodule R (AddMonoidAlgebra R CX)) ×
        (ℤ → Submodule R (AddMonoidAlgebra R CXtilde)) ×
        ModuleCat R × ModuleCat R × ModuleCat R := by
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX NW MW lat CX CXtilde φX _hφX φXtilde _hφXtilde
  let coord : NW →+ NX × (Fin 3 → ℤ) := lat.1.2.1
  let deg : (NX × (Fin 3 → ℤ)) →+ ℤ := lat.1.2.2.2
  let QW : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.1
  let eω : MW →+ ℝ := (ampleCurveEnergy w ω).comp MW.subtype
  let FW : ℝ → Submodule R (AddMonoidAlgebra R MW) :=
    fun t => AddMonoidAlgebra.supported R R {m : MW | t ≤ eω m}
  let FX : ℝ → Submodule R (AddMonoidAlgebra R CX) :=
    fun t => AddMonoidAlgebra.supported R R {m : CX | t ≤ φX m.1}
  let FXtilde : ℝ → Submodule R (AddMonoidAlgebra R CXtilde) :=
    fun t => AddMonoidAlgebra.supported R R {m : CXtilde | t ≤ φXtilde m.1}
  let GW : ℤ → Submodule R (AddMonoidAlgebra R MW) :=
    fun k => AddMonoidAlgebra.supported R R {m : MW | deg (coord m.1) = k}
  let GX : ℤ → Submodule R (AddMonoidAlgebra R CX) :=
    fun k => AddMonoidAlgebra.supported R R {m : CX | deg m.1 = k}
  let GXtilde : ℤ → Submodule R (AddMonoidAlgebra R CXtilde) :=
    fun k => AddMonoidAlgebra.supported R R {m : CXtilde | deg m.1 = k}
  have hQW : QW = MW.map coord := rfl
  have hFW_anti : Antitone (fun n : ℕ => FW (n : ℝ)) := by
    intro m n hmn
    exact AddMonoidAlgebra.supported_mono fun x hx => le_trans ((Nat.cast_le (α := ℝ)).mpr hmn) hx
  have hFX_anti : Antitone (fun n : ℕ => FX (n : ℝ)) := by
    intro m n hmn
    exact AddMonoidAlgebra.supported_mono fun x hx => le_trans ((Nat.cast_le (α := ℝ)).mpr hmn) hx
  have hFXtilde_anti : Antitone (fun n : ℕ => FXtilde (n : ℝ)) := by
    intro m n hmn
    exact AddMonoidAlgebra.supported_mono fun x hx => le_trans ((Nat.cast_le (α := ℝ)).mpr hmn) hx
  have hspan : ∀ {M : Type} (s : Set M),
      AddMonoidAlgebra.supported R R s =
        Submodule.span R ((fun m : M => AddMonoidAlgebra.single m (1 : R)) '' s) := by
    intro M s
    apply le_antisymm
    · intro f hf
      have hf_supp : (f.coeff.support : Set M) ⊆ s := AddMonoidAlgebra.mem_supported.mp hf
      have hf_eq : f = ∑ m ∈ f.coeff.support, f.coeff m • AddMonoidAlgebra.single m (1 : R) := by
        apply AddMonoidAlgebra.coeff_injective
        rw [AddMonoidAlgebra.coeff_sum]
        conv_lhs => rw [← Finsupp.sum_single f.coeff, Finsupp.sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ext a
        simp [AddMonoidAlgebra.coeff_single]
      rw [hf_eq]
      exact Submodule.sum_mem _ fun m hm =>
        Submodule.smul_mem _ (f.coeff m) (Submodule.subset_span ⟨m, hf_supp hm, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨m, hm, rfl⟩
      change AddMonoidAlgebra.single m (1 : R) ∈ AddMonoidAlgebra.supported R R s
      rw [AddMonoidAlgebra.mem_supported]
      intro a ha
      rw [Finset.mem_coe, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single] at ha
      by_cases hma : m = a
      · exact hma ▸ hm
      · simp [hma] at ha
  have hmul : ∀ {M : Type} [AddMonoid M] (weight : M →+ ℝ) (s t : ℝ),
      AddMonoidAlgebra.supported R R {m : M | s ≤ weight m} *
        AddMonoidAlgebra.supported R R {m : M | t ≤ weight m} ≤
      AddMonoidAlgebra.supported R R {m : M | s + t ≤ weight m} := by
    intro M _ weight s t
    rw [Submodule.mul_le]
    intro a ha b hb
    rw [hspan] at ha hb ⊢
    refine Submodule.span_induction₂
      (p := fun x y _ _ => x * y ∈
        Submodule.span R ((fun m : M => AddMonoidAlgebra.single m (1 : R)) ''
          {m : M | s + t ≤ weight m})) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro _ _ ⟨m₁, hm₁, rfl⟩ ⟨m₂, hm₂, rfl⟩
      rw [AddMonoidAlgebra.single_mul_single, one_mul]
      refine Submodule.subset_span ⟨m₁ + m₂, ?_, rfl⟩
      change s + t ≤ weight (m₁ + m₂)
      rw [map_add]
      exact add_le_add hm₁ hm₂
    · intro y _; rw [zero_mul]; exact Submodule.zero_mem _
    · intro x _; rw [mul_zero]; exact Submodule.zero_mem _
    · intro x₁ x₂ y _ _ _ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
    · intro x y₁ y₂ _ _ _ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c x y _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h
    · intro c x y _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  have _hFW_mul : ∀ s t : ℝ, FW s * FW t ≤ FW (s + t) := hmul eω
  have _hFX_mul : ∀ s t : ℝ, FX s * FX t ≤ FX (s + t) := hmul (φX.comp CX.subtype)
  have _hFXtilde_mul : ∀ s t : ℝ, FXtilde s * FXtilde t ≤ FXtilde (s + t) :=
    hmul (φXtilde.comp CXtilde.subtype)
  exact (FW, FX, FXtilde, GW, GX, GXtilde,
    completion GW (fun n : ℕ => FW (n : ℝ)) hFW_anti,
    completion GX (fun n : ℕ => FX (n : ℝ)) hFX_anti,
    completion GXtilde (fun n : ℕ => FXtilde (n : ℝ)) hFXtilde_anti)

end HodgeAtoms.CurveEnergyAndConeFiltrations
