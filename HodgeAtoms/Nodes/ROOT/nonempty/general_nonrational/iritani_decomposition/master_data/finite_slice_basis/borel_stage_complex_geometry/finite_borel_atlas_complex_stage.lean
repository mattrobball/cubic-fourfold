module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.Geometry.Manifold.IsManifold.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.borelUnit
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Sheaf.Basic
import TauCeti.Topology.Algebra.ProperAction.Basic

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The complex manifold and normalized local charts on a fixed finite Borel stage. -/
@[blueprint "finite_borel_atlas_complex_stage"]
theorem finiteBorelAtlasComplexStage
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (d : ℕ) [ChartedSpace (Fin d → ℂ) Y] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    (hhol : ContMDiffOn (𝓘(ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
      (fun p : ℂ × Y => borelUnit p.1 • p.2) {p | p.1 ≠ 0}) (s : ℕ) :
    ∃ (charts : ChartedSpace (Fin (d + s) → ℂ) (borelApproximation Y s)),
      letI := charts
      IsManifold 𝓘(ℂ, Fin (d + s) → ℂ) ω (borelApproximation Y s) ∧
        ∀ i : Fin (s + 1),
          IsLocalDiffeomorph (N := borelApproximation Y s)
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            𝓘(ℂ, Fin (d + s) → ℂ) ω
            (fun p : (Fin s → ℂ) × Y =>
              let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
              (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
                ⟨v, by
                  intro hv
                  have h := congrFun hv i
                  simp [v] at h⟩ p.2 : borelApproximation Y s)) := by
  classical
  let actE : MulAction ℂˣ ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := SubMulAction.mulAction _
  letI := actE
  letI : SMul ℂˣ ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := actE.toSMul
  letI : HSMul ℂˣ ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := instHSMul
  letI : MulAction ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) := Prod.mulAction
  letI : SMul ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) := Prod.instSMul
  letI : HSMul ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y)
      (↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) := instHSMul
  -- The class map, an open quotient map.
  set π : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y → (borelApproximation Y s) :=
    fun p => TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 with hπ_def
  have hπ : IsOpenQuotientMap π :=
    isOpenQuotientMap_balancedProductMk (G := ℂˣ)
      (E := ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))) (A := Y)
  have hval : ∀ (g : ℂˣ) (x : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))) (j : Fin (s + 1)),
      (g • x).1 j = (g : ℂ) * x.1 j := fun g x j => by
    rw [show (g • x).1 = g • x.1 from rfl, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  -- The total normalized coordinate function on representatives. Its second component is
  -- junk off the chart domain `{p | p.1.1 i ≠ 0}`, but it is invariant under the diagonal
  -- `ℂˣ`-action everywhere.
  set Fn : Fin (s + 1) → OpenPartialHomeomorph Y (Fin d → ℂ) →
      ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y → (Fin s → ℂ) × (Fin d → ℂ) :=
    fun i c p =>
      ((fun j => p.1.1 (i.succAbove j) / p.1.1 i),
        if h : p.1.1 i = 0 then (0 : Fin d → ℂ)
        else c (borelUnit (p.1.1 i)⁻¹ • p.2)) with hFn_def
  -- The open saturated chart domain.
  set W : Fin (s + 1) → OpenPartialHomeomorph Y (Fin d → ℂ) →
      Set (↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) :=
    fun i c => {p | p.1.1 i ≠ 0 ∧ borelUnit (p.1.1 i)⁻¹ • p.2 ∈ c.source} with hW_def
  have hFn_smul : ∀ (i : Fin (s + 1)) (c : OpenPartialHomeomorph Y (Fin d → ℂ))
      (v : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))) (y : Y) (g : ℂˣ),
      Fn i c (g • v, g • y) = Fn i c (v, y) := by
    intro i c v y g
    have hg0 : (g : ℂ) ≠ 0 := Units.ne_zero g
    have hgz : ∀ j : Fin (s + 1), (g • v).1 j = (g : ℂ) * v.1 j := fun j => hval g v j
    by_cases hz : v.1 i = 0
    · have hratio : (fun j => (g • v).1 (i.succAbove j) / (g • v).1 i) = fun _ => (0 : ℂ) := by
        funext j
        rw [hgz (i.succAbove j), hgz i, hz, mul_zero, div_zero]
      have hratio' : (fun j => v.1 (i.succAbove j) / v.1 i) = fun _ => (0 : ℂ) := by
        funext j
        rw [hz, div_zero]
      have hsecond : (if h : (g • v).1 i = 0 then (0 : Fin d → ℂ)
          else c (borelUnit ((g • v).1 i)⁻¹ • (g • y))) = 0 := by
        rw [hgz i, hz, mul_zero]
        exact dif_pos rfl
      have hsecond' : (if h : v.1 i = 0 then (0 : Fin d → ℂ)
          else c (borelUnit (v.1 i)⁻¹ • y)) = 0 := dif_pos hz
      rw [hFn_def]
      beta_reduce
      rw [hratio, hratio', hsecond, hsecond']
    · have hratio : (fun j => (g • v).1 (i.succAbove j) / (g • v).1 i) =
          fun j => v.1 (i.succAbove j) / v.1 i := by
        funext j
        rw [hgz (i.succAbove j), hgz i, mul_div_mul_left _ _ hg0]
      have hsecond : (if h : (g • v).1 i = 0 then (0 : Fin d → ℂ)
          else c (borelUnit ((g • v).1 i)⁻¹ • (g • y))) =
          if h : v.1 i = 0 then 0 else c (borelUnit (v.1 i)⁻¹ • y) := by
        rw [hgz i, dite_eq_right (mul_ne_zero hg0 hz), dite_eq_right hz]
        -- the scalar cancels against the action
        have hbu : borelUnit ((g : ℂ) * v.1 i)⁻¹ = g⁻¹ * borelUnit (v.1 i)⁻¹ := by
          apply Units.ext
          rw [Units.val_mul, Units.val_inv_eq_inv_val g,
            borelUnit_val (inv_ne_zero (mul_ne_zero hg0 hz)), borelUnit_val (inv_ne_zero hz),
            mul_inv_rev, mul_comm]
        rw [hbu, mul_smul, smul_comm (borelUnit (v.1 i)⁻¹) g y, ← mul_smul,
          inv_mul_cancel, one_smul]
      rw [hFn_def]
      beta_reduce
      rw [hratio, hsecond]
  have hFn_lift : ∀ (i : Fin (s + 1)) (c : OpenPartialHomeomorph Y (Fin d → ℂ))
      (p q : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y),
      (MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y)).r p q →
        Fn i c p = Fn i c q := by
    intro i c p q hpq
    rcases p with ⟨v, y⟩; rcases q with ⟨w, z⟩
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp hpq
    have hg1 : g • w = v := congrArg Prod.fst hg
    have hg2 : g • z = y := congrArg Prod.snd hg
    rw [← hg1, ← hg2]
    exact hFn_smul i c w z g
  -- Continuity of the action-normalization map on the "first-coordinate nonzero" set.
  have hbU : ∀ (i : Fin (s + 1)),
      ContinuousOn (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y =>
        (borelUnit (p.1.1 i)⁻¹ : ℂˣ) • p.2) {p | p.1.1 i ≠ 0} := by
    intro i
    have h1 : ContinuousOn (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y => p.1.1 i)
        {p | p.1.1 i ≠ 0} :=
      ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst)).continuousOn
    have h2 : ContinuousOn
        (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y => (p.1.1 i)⁻¹)
        {p | p.1.1 i ≠ 0} :=
      h1.inv₀ fun p hp => hp
    exact (continuousOn_borelUnit.comp h2 fun p hp => inv_ne_zero hp).smul
      continuous_snd.continuousOn
  have hW_open : ∀ (i : Fin (s + 1)) (c : OpenPartialHomeomorph Y (Fin d → ℂ)),
      IsOpen (W i c) := by
    intro i c
    have hU : IsOpen {p : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y | p.1.1 i ≠ 0} :=
      isOpen_ne_fun ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_fst))
        continuous_const
    exact (hbU i).isOpen_inter_preimage hU c.open_source
  have hWsat : ∀ (i : Fin (s + 1)) (c : OpenPartialHomeomorph Y (Fin d → ℂ)),
      π ⁻¹' (π '' W i c) = W i c := by
    intro i c
    ext p
    constructor
    · rintro ⟨q, hqW, hqeq⟩
      obtain ⟨g, hgq, hgp⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hqeq
      have hq_i : q.1.1 i = (g : ℂ) * p.1.1 i := by
        rw [← hgq]
        exact hval g p.1 i
      have hi : p.1.1 i ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hq_i
        exact hqW.1 hq_i
      have hs : borelUnit (p.1.1 i)⁻¹ • p.2 ∈ c.source := by
        have hkey : borelUnit ((g : ℂ) * p.1.1 i)⁻¹ • g • p.2 = borelUnit (p.1.1 i)⁻¹ • p.2 := by
          have hbu : borelUnit ((g : ℂ) * p.1.1 i)⁻¹ = g⁻¹ * borelUnit (p.1.1 i)⁻¹ := by
            apply Units.ext
            rw [Units.val_mul, Units.val_inv_eq_inv_val g,
              borelUnit_val (inv_ne_zero (mul_ne_zero (Units.ne_zero g) hi)),
              borelUnit_val (inv_ne_zero hi), mul_inv_rev, mul_comm]
          rw [hbu, mul_smul, smul_comm (borelUnit (p.1.1 i)⁻¹) g p.2, ← mul_smul,
            inv_mul_cancel, one_smul]
        have hqW2 := hqW.2
        rw [hq_i, ← hgp] at hqW2
        rwa [hkey] at hqW2
      exact ⟨hi, hs⟩
    · intro hp
      exact ⟨p, hp, rfl⟩
  have hFn_cont : ∀ (i : Fin (s + 1)) (c : OpenPartialHomeomorph Y (Fin d → ℂ)),
      ContinuousOn (Fn i c) (W i c) := by
    intro i c
    apply ContinuousOn.prodMk
    · apply continuousOn_pi.mpr fun j => ?_
      apply ContinuousOn.div
      · exact ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst)).continuousOn
      · exact ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst)).continuousOn
      · intro p hp; exact hp.1
    · apply ContinuousOn.congr _ (fun p hp => by rw [dite_eq_right hp.1])
      exact (c.continuousOn).comp ((hbU i).mono (fun p hp => hp.1)) (fun p hp => hp.2)
  -- The normalized representative vector is nonzero.
  have hvec : ∀ (i : Fin (s + 1)) (q : Fin s → ℂ),
      (i.insertNth (α := fun _ => ℂ) (1 : ℂ) q : Fin (s + 1) → ℂ) ≠ 0 := by
    intro i q h
    have h1 := congrFun h i
    simp only [Fin.insertNth_apply_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  -- The quotient-lifted normalized coordinates.
  set Φ : Fin (s + 1) → OpenPartialHomeomorph Y (Fin d → ℂ) → (borelApproximation Y s) →
      (Fin s → ℂ) × (Fin d → ℂ) :=
    fun i c => Quotient.lift (Fn i c) (hFn_lift i c) with hΦ_def
  have hΦapp : ∀ (i : Fin (s + 1)) (c : OpenPartialHomeomorph Y (Fin d → ℂ)) (p),
      Φ i c (π p) = Fn i c p := fun i c p => rfl
  -- `borelUnit 1 = 1`.
  have hbu1 : borelUnit (1 : ℂ) = 1 :=
    Units.ext (by rw [Units.val_one]; exact borelUnit_val one_ne_zero)
  -- The global reindexing equivalence between `P = ℂ^s × ℂ^d` and `M = ℂ^(d+s)`.
  let eR : (Fin s ⊕ Fin d) ≃ Fin (d + s) :=
    finSumFinEquiv.trans (finCongr (Nat.add_comm s d))
  let A : ((Fin s → ℂ) × (Fin d → ℂ)) ≃L[ℂ] (Fin (d + s) → ℂ) :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℂ (Fin s) (Fin d) (fun _ => ℂ)).symm.trans
      (ContinuousLinearEquiv.piCongrLeft ℂ (fun _ => ℂ) eR)
  let aHomeo : ((Fin s → ℂ) × (Fin d → ℂ)) ≃ₜ (Fin (d + s) → ℂ) := A.toHomeomorph
  -- The intermediate chart into `P`.
  let chartE : Fin (s + 1) → OpenPartialHomeomorph Y (Fin d → ℂ) →
      OpenPartialHomeomorph (borelApproximation Y s) ((Fin s → ℂ) × (Fin d → ℂ)) := fun i c =>
    { toFun := Φ i c
      invFun := fun q =>
        TauCeti.BalancedProduct.mk ℂˣ
          ⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1, hvec i q.1⟩ (c.symm q.2)
      source := π '' W i c
      target := Set.univ ×ˢ c.target
      map_source' := by
        rintro b ⟨p, hpW, rfl⟩
        refine ⟨Set.mem_univ _, ?_⟩
        rw [hΦapp]
        show (if h : p.1.1 i = 0 then (0 : Fin d → ℂ)
            else c (borelUnit (p.1.1 i)⁻¹ • p.2)) ∈ c.target
        rw [dite_eq_right hpW.1]
        exact c.map_source' hpW.2
      map_target' := by
        rintro q ⟨hqU, hqc⟩
        refine ⟨(⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1, hvec i q.1⟩, c.symm q.2), ?_, rfl⟩
        refine ⟨?_, ?_⟩
        · show (i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) i ≠ 0
          rw [Fin.insertNth_apply_same]
          exact one_ne_zero
        · show borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) i)⁻¹ • c.symm q.2 ∈ c.source
          rw [Fin.insertNth_apply_same, inv_one, hbu1, one_smul]
          exact c.map_target' hqc
      left_inv' := by
        rintro b ⟨p, hpW, rfl⟩
        rw [hΦapp]
        show TauCeti.BalancedProduct.mk ℂˣ
          ⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) (fun j => p.1.1 (i.succAbove j) / p.1.1 i),
            hvec i _⟩
          (c.symm (if h : p.1.1 i = 0 then (0 : Fin d → ℂ)
            else c (borelUnit (p.1.1 i)⁻¹ • p.2))) = π p
        rw [dite_eq_right hpW.1, c.left_inv hpW.2]
        refine TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨borelUnit (p.1.1 i)⁻¹, ?_, rfl⟩
        apply Subtype.ext
        funext j
        have hgv : ((borelUnit (p.1.1 i)⁻¹ : ℂˣ) : ℂ) = (p.1.1 i)⁻¹ :=
          borelUnit_val (inv_ne_zero hpW.1)
        rw [hval, hgv]
        by_cases hj : j = i
        · subst hj
          simp only [Fin.insertNth_apply_same, inv_mul_cancel₀ hpW.1]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
          simp only [Fin.insertNth_apply_succAbove, div_eq_inv_mul,
            mul_comm (p.1.1 i)⁻¹ _]
      right_inv' := by
        rintro q ⟨hqU, hqc⟩
        show Φ i c (π (⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1, hvec i q.1⟩, c.symm q.2)) = q
        rw [hΦapp]
        have hins : (fun j => (i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) (i.succAbove j) /
            (i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) i) = q.1 := by
          funext j
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one]
        show ((fun j => (i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) (i.succAbove j) / (i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) i,
            if h : (i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) i = 0 then (0 : Fin d → ℂ)
            else c (borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) i)⁻¹ • c.symm q.2)) = q)
        rw [dite_eq_right (by rw [Fin.insertNth_apply_same]; exact one_ne_zero), hins,
          Fin.insertNth_apply_same, inv_one, hbu1, one_smul, c.right_inv hqc]
      continuousOn_toFun := by
        have himg : IsOpen (π '' W i c) := hπ.isOpenMap _ (hW_open i c)
        rw [Topology.IsQuotientMap.continuousOn_isOpen_iff hπ.isQuotientMap himg, hWsat i c]
        have heq : Set.EqOn (Φ i c ∘ π) (Fn i c) (W i c) := fun p _ => rfl
        exact (hFn_cont i c).congr heq
      continuousOn_invFun := by
        have hpair : ContinuousOn (fun q : (Fin s → ℂ) × (Fin d → ℂ) =>
            ((⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1, hvec i q.1⟩ :
              ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))), c.symm q.2))
            (Set.univ ×ˢ c.target) := by
          apply ContinuousOn.prodMk
          · have hf : Continuous (fun q : (Fin s → ℂ) × (Fin d → ℂ) =>
                i.insertNth (α := fun _ => ℂ) (1 : ℂ) q.1) := by
              apply continuous_pi
              intro j
              by_cases hj : j = i
              · subst hj
                simp only [Fin.insertNth_apply_same]
                exact continuous_const
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
                simp only [Fin.insertNth_apply_succAbove]
                exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s => ℂ) k).comp
                  (ContinuousLinearMap.fst ℂ (Fin s → ℂ) (Fin d → ℂ))).continuous
            exact (hf.subtype_mk fun q => hvec i q.1).continuousOn
          · exact (c.symm.continuousOn).comp continuous_snd.continuousOn (fun q hq => hq.2)
        exact hπ.continuous.continuousOn.comp hpair (fun q _ => Set.mem_univ _)
      open_source := hπ.isOpenMap _ (hW_open i c)
      open_target := isOpen_univ.prod c.open_target }
  -- The M-modelled chart (direct structure literal, not a trans).
  let chartM : Fin (s + 1) → Y → OpenPartialHomeomorph (borelApproximation Y s) (Fin (d + s) → ℂ) := fun i y₀ =>
    { toFun := fun b => A ((chartE i (chartAt (Fin d → ℂ) y₀)) b)
      invFun := fun m => (chartE i (chartAt (Fin d → ℂ) y₀)).invFun (A.symm m)
      source := π '' W i (chartAt (Fin d → ℂ) y₀)
      target := A '' (Set.univ ×ˢ (chartAt (Fin d → ℂ) y₀).target)
      map_source' := by
        rintro b ⟨p, hpW, rfl⟩
        exact ⟨Φ i (chartAt (Fin d → ℂ) y₀) (π p),
          ⟨Set.mem_univ _, by
            rw [hΦapp, hFn_def]
            beta_reduce
            show (if h : p.1.1 i = 0 then (0 : Fin d → ℂ)
              else (chartAt (Fin d → ℂ) y₀) (borelUnit (p.1.1 i)⁻¹ • p.2)) ∈
                (chartAt (Fin d → ℂ) y₀).target
            rw [dite_eq_right hpW.1]
            exact (chartAt (Fin d → ℂ) y₀).map_source' hpW.2⟩, rfl⟩
      map_target' := by
        rintro m ⟨u, hu, rfl⟩
        have : A.symm (A u) = u := A.symm_apply_apply u
        rw [this]
        exact (chartE i (chartAt (Fin d → ℂ) y₀)).map_target' hu
      left_inv' := by
        rintro b ⟨p, hpW, rfl⟩
        show (chartE i (chartAt (Fin d → ℂ) y₀)).invFun
          (A.symm (A ((chartE i (chartAt (Fin d → ℂ) y₀)) (π p)))) = π p
        rw [A.symm_apply_apply]
        exact (chartE i (chartAt (Fin d → ℂ) y₀)).left_inv' ⟨p, hpW, rfl⟩
      right_inv' := by
        rintro m ⟨u, hu, rfl⟩
        have hu' : u ∈ (chartE i (chartAt (Fin d → ℂ) y₀)).target := hu
        show A ((chartE i (chartAt (Fin d → ℂ) y₀))
          ((chartE i (chartAt (Fin d → ℂ) y₀)).invFun (A.symm (A u)))) = A u
        rw [A.symm_apply_apply]
        exact congrArg A ((chartE i (chartAt (Fin d → ℂ) y₀)).right_inv' hu')
      continuousOn_toFun := by
        have hΦc : ContinuousOn (chartE i (chartAt (Fin d → ℂ) y₀))
            (π '' W i (chartAt (Fin d → ℂ) y₀)) :=
          (chartE i (chartAt (Fin d → ℂ) y₀)).continuousOn_toFun
        exact A.continuous.continuousOn.comp hΦc (fun _ _ => Set.mem_univ _)
      continuousOn_invFun := by
        have hpair : ContinuousOn (chartE i (chartAt (Fin d → ℂ) y₀)).invFun
            (Set.univ ×ˢ (chartAt (Fin d → ℂ) y₀).target) :=
          (chartE i (chartAt (Fin d → ℂ) y₀)).continuousOn_invFun
        apply hpair.comp _ ?_
        · exact A.symm.continuous.continuousOn.mono (Set.subset_univ _)
        · rintro m ⟨u, hu, rfl⟩
          show A.symm (A u) ∈ Set.univ ×ˢ (chartAt (Fin d → ℂ) y₀).target
          rw [A.symm_apply_apply]
          exact hu
      open_source := hπ.isOpenMap _ (hW_open i _)
      open_target := aHomeo.isOpenMap _
        (isOpen_univ.prod (chartAt (Fin d → ℂ) y₀).open_target) }
  -- Every class has a chart chart passing through it.
  have hcov : ∀ b : (borelApproximation Y s), ∃ i y₀, b ∈ (chartM i y₀).source := by
    intro b
    obtain ⟨p, hp⟩ := hπ.surjective b
    obtain ⟨v, y⟩ := p
    have hv0 : v.1 ≠ 0 := v.2
    have ⟨i, hi⟩ : ∃ i, v.1 i ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv0 (funext h)
    set c := chartAt (Fin d → ℂ) (borelUnit (v.1 i)⁻¹ • y) with hc_def
    refine ⟨i, borelUnit (v.1 i)⁻¹ • y, ⟨(v, y), ⟨hi, ?_⟩, hp⟩⟩
    show borelUnit (v.1 i)⁻¹ • y ∈ c.source
    exact mem_chart_source _ _
  let charts : ChartedSpace (Fin (d + s) → ℂ) (borelApproximation Y s) :=
    { atlas := Set.range fun p : Fin (s + 1) × Y => chartM p.1 p.2
      chartAt := fun b =>
        chartM (Classical.choose (hcov b)) (Classical.choose (Classical.choose_spec (hcov b)))
      mem_chart_source := fun b => Classical.choose_spec (Classical.choose_spec (hcov b))
      chart_mem_atlas := fun b =>
        ⟨⟨Classical.choose (hcov b), Classical.choose (Classical.choose_spec (hcov b))⟩, rfl⟩ }
  letI := charts
  -- The atlas is compatible with analytic transition maps.
  have hMan : IsManifold 𝓘(ℂ, Fin (d + s) → ℂ) ω (borelApproximation Y s) := by
    refine isManifold_of_contDiffOn _ ω (borelApproximation Y s) ?_
    rintro e e' ⟨⟨i, y₀⟩, rfl⟩ ⟨⟨i', y₀'⟩, rfl⟩
    set c := chartAt (Fin d → ℂ) y₀ with hc_def
    set c' := chartAt (Fin d → ℂ) y₀' with hc'_def
    -- Membership of a represented class in a chart domain.
    have hmem : ∀ (v : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))) (y : Y),
        TauCeti.BalancedProduct.mk ℂˣ v y ∈ π '' W i' c' ↔
          v.1 i' ≠ 0 ∧ borelUnit (v.1 i')⁻¹ • y ∈ c'.source := by
      intro v y
      constructor
      · rintro ⟨p, hpW, hmk⟩
        obtain ⟨g, hgp, hgv⟩ := TauCeti.BalancedProduct.mk_eq_mk_iff.mp hmk
        have hp1 : p.1.1 i' = (g : ℂ) * v.1 i' := by
          have h := congrFun (congrArg Subtype.val hgp) i'
          rw [hval g v i'] at h
          exact h.symm
        have hv : v.1 i' ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hp1
          exact hpW.1 hp1
        refine ⟨hv, ?_⟩
        have hkey : borelUnit ((g : ℂ) * v.1 i')⁻¹ • g • y = borelUnit (v.1 i')⁻¹ • y := by
          have hbu : borelUnit ((g : ℂ) * v.1 i')⁻¹ = g⁻¹ * borelUnit (v.1 i')⁻¹ := by
            apply Units.ext
            rw [Units.val_mul, Units.val_inv_eq_inv_val g,
              borelUnit_val (inv_ne_zero (mul_ne_zero (Units.ne_zero g) hv)),
              borelUnit_val (inv_ne_zero hv), mul_inv_rev, mul_comm]
          rw [hbu, mul_smul, smul_comm (borelUnit (v.1 i')⁻¹) g y, ← mul_smul,
            inv_mul_cancel, one_smul]
        have hpW2 := hpW.2
        rw [hp1, ← hgv] at hpW2
        rwa [hkey] at hpW2
      · rintro ⟨hv, hy⟩
        set g := borelUnit (v.1 i')⁻¹ with hg_def
        have hg0 : (g : ℂ) ≠ 0 := Units.ne_zero g
        have hp1 : (g • v).1 i' = (g : ℂ) * v.1 i' := hval g v i'
        refine ⟨(g • v, g • y), ⟨?_, ?_⟩, ?_⟩
        · rw [hp1]
          exact mul_ne_zero hg0 hv
        · have hkey : borelUnit ((g : ℂ) * v.1 i')⁻¹ • g • y = borelUnit (v.1 i')⁻¹ • y := by
            have hbu : borelUnit ((g : ℂ) * v.1 i')⁻¹ = g⁻¹ * borelUnit (v.1 i')⁻¹ := by
              apply Units.ext
              rw [Units.val_mul, Units.val_inv_eq_inv_val g,
                borelUnit_val (inv_ne_zero (mul_ne_zero hg0 hv)),
                borelUnit_val (inv_ne_zero hv), mul_inv_rev, mul_comm]
            rw [hbu, mul_smul, smul_comm (borelUnit (v.1 i')⁻¹) g y, ← mul_smul,
              inv_mul_cancel, one_smul]
          rw [hp1, hkey]
          exact hy
        · exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr ⟨g, rfl, rfl⟩
    set S : Set ((Fin s → ℂ) × (Fin d → ℂ)) :=
      {u | u.2 ∈ c.target ∧ (i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i' ≠ 0 ∧
        borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i')⁻¹ • c.symm u.2 ∈ c'.source} with hS_def
    -- Coordinates are analytic on the chart domain.
    have hcoord : ∀ k : Fin (s + 1), ContDiffOn ℂ ω
        (fun u : (Fin s → ℂ) × (Fin d → ℂ) => (i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) k) S := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [Fin.insertNth_apply_same]
        exact contDiffOn_const
      · obtain ⟨k₀, rfl⟩ := Fin.exists_succAbove_eq hk
        simp only [Fin.insertNth_apply_succAbove]
        exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin s => ℂ) k₀).comp
          (ContinuousLinearMap.fst ℂ (Fin s → ℂ) (Fin d → ℂ))).contDiff.contDiffOn
    have hnum : ContDiffOn ℂ ω (fun u : (Fin s → ℂ) × (Fin d → ℂ) => fun j =>
        (i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) (i'.succAbove j) / (i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i') S :=
      contDiffOn_pi' fun j => ContDiffOn.div (hcoord _) (hcoord _) (fun u hu => hu.2.1)
    have hact : ContMDiffOn 𝓘(ℂ, (Fin s → ℂ) × (Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
        (fun u : (Fin s → ℂ) × (Fin d → ℂ) =>
          (borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i')⁻¹ : ℂˣ) • c.symm u.2) S := by
      have hf : ContMDiffOn 𝓘(ℂ, (Fin s → ℂ) × (Fin d → ℂ)) 𝓘(ℂ) ω
          (fun u : (Fin s → ℂ) × (Fin d → ℂ) => ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i') ⁻¹) S :=
        (ContDiffOn.inv (hcoord i') (fun u hu => hu.2.1)).contMDiffOn
      have hg : ContMDiffOn 𝓘(ℂ, (Fin s → ℂ) × (Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
          (fun u : (Fin s → ℂ) × (Fin d → ℂ) => c.symm u.2) S :=
        (contMDiffOn_chart_symm (x := y₀) (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)).comp
          contDiffOn_snd.contMDiffOn (fun u hu => hu.1)
      have hν := hf.prodMk hg
      have hmap : ContMDiffOn 𝓘(ℂ, (Fin s → ℂ) × (Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
          ((fun p : ℂ × Y => borelUnit p.1 • p.2) ∘
            fun u => (((i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i') ⁻¹, c.symm u.2)) S :=
        hhol.comp hν (fun u hu => inv_ne_zero hu.2.1)
      exact hmap
    -- Smoothness of the second (chart-valued) component, via the `Y`-holomorphy hypothesis.
    have hchart : ContMDiffOn 𝓘(ℂ, (Fin s → ℂ) × (Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω
        (fun u : (Fin s → ℂ) × (Fin d → ℂ) =>
          c' (borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i')⁻¹ • c.symm u.2)) S := by
      exact (contMDiffOn_chart (x := y₀') (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω)).comp hact
        (fun u hu => hu.2.2)
    have hsecond : ContDiffOn ℂ ω (fun u : (Fin s → ℂ) × (Fin d → ℂ) =>
        if h : (i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i' = 0 then (0 : Fin d → ℂ)
        else c' (borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i')⁻¹ • c.symm u.2)) S :=
      (contMDiffOn_iff_contDiffOn.mp hchart).congr fun u hu => dite_eq_right hu.2.1
    have hFn : ContDiffOn ℂ ω (fun u : (Fin s → ℂ) × (Fin d → ℂ) =>
        Fn i' c' ⟨⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1, hvec i u.1⟩, c.symm u.2⟩) S := by
      show ContDiffOn ℂ ω (fun u =>
        ((fun j => (i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) (i'.succAbove j) / (i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i'),
          if h : (i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i' = 0 then (0 : Fin d → ℂ)
          else c' (borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1) i')⁻¹ • c.symm u.2))) S
      exact hnum.prodMk hsecond
    have hcomp : ContDiffOn ℂ ω
        ((fun u : (Fin s → ℂ) × (Fin d → ℂ) =>
          A (Fn i' c' ⟨⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1, hvec i u.1⟩, c.symm u.2⟩)) ∘ A.symm) (A '' S) := by
      have hA : ContDiffOn ℂ ω
          (fun u : (Fin s → ℂ) × (Fin d → ℂ) =>
            A (Fn i' c' ⟨⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1, hvec i u.1⟩, c.symm u.2⟩)) S :=
        A.contDiff.contDiffOn.comp hFn (fun _ _ => Set.mem_univ _)
      exact hA.comp A.symm.contDiff.contDiffOn (by
        rintro m ⟨u, hu, rfl⟩
        rw [A.symm_apply_apply]
        exact hu)
    convert hcomp using 1
    · funext m
      rfl
    · have hchartM_symm : ∀ (i : Fin (s + 1)) (y₀ : Y) (m : Fin (d + s) → ℂ),
          ⇑(chartM i y₀).symm m = (chartE i (chartAt (Fin d → ℂ) y₀)).invFun (A.symm m) :=
        fun _ _ _ => rfl
      have hsymm : ∀ (u : (Fin s → ℂ) × (Fin d → ℂ)),
          ⇑(chartM i y₀).symm (⇑A u) =
            π ⟨⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1, hvec i u.1⟩, c.symm u.2⟩ := by
        intro u
        rw [hchartM_symm, A.symm_apply_apply]
      ext m
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ,
        Set.mem_preimage, id_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨hmA, hmem⟩
        obtain ⟨u, hu_in, hAu⟩ := hmA
        rw [Set.mem_preimage] at hmem
        obtain ⟨v, hvW, hvEq⟩ := hmem
        have hpi : π ⟨⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1, hvec i u.1⟩, c.symm u.2⟩ =
            π v := by
          rw [hvEq, ← hAu]
          exact (hsymm u).symm
        have ha : (⟨⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1, hvec i u.1⟩, c.symm u.2⟩ :
            ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) ∈ W i' (chartAt (Fin d → ℂ) y₀') := by
          rw [← hWsat i' (chartAt (Fin d → ℂ) y₀')]
          exact ⟨v, hvW, hpi.symm⟩
        obtain ⟨hv, hy⟩ := ha
        exact ⟨u, ⟨hu_in.2, hv, hy⟩, hAu⟩
      · rintro ⟨u, ⟨hu2, hv, hy⟩, hAu⟩
        subst hAu
        refine ⟨⟨u, ⟨Set.mem_univ _, hu2⟩, rfl⟩, ?_⟩
        rw [Set.mem_preimage, hsymm]
        exact ⟨⟨⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) u.1, hvec i u.1⟩, c.symm u.2⟩,
          ⟨hv, hy⟩, rfl⟩
  have hΦ : ∀ i : Fin (s + 1),
      IsLocalDiffeomorph (N := (borelApproximation Y s))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + s) → ℂ) ω
        (fun p : (Fin s → ℂ) × Y =>
          let v : Fin (s + 1) → ℂ := i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
            ⟨v, by intro hv; have h := congrFun hv i; simp [v] at h⟩ p.2 :
              (borelApproximation Y s))) := by
    intro i ⟨q₀, y₀⟩
    set c := chartAt (Fin d → ℂ) y₀ with hc_def
    haveI hManI := hMan
    have hAsymm : ∀ p : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y,
        A.symm (chartM i y₀ (π p)) = Fn i c p := by
      intro p
      show A.symm (A ((chartE i (chartAt (Fin d → ℂ) y₀)) (π p))) = Fn i c p
      rw [A.symm_apply_apply]
      exact hΦapp i (chartAt (Fin d → ℂ) y₀) p
    -- The chart chartM is a member of the atlas, hence a manifold chart.
    have hmem_atlas : chartM i y₀ ∈ charts.atlas := ⟨⟨i, y₀⟩, rfl⟩
    have he : ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (d + s) → ℂ) ω
        (chartM i y₀) (chartM i y₀).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hmem_atlas)
    have hesymm : ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (d + s) → ℂ) ω
        (chartM i y₀).invFun (chartM i y₀).target :=
      contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hmem_atlas)
    -- Smoothness helpers for the inverse map.
    have hCH : ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, (Fin s → ℂ) × (Fin d → ℂ)) ω
        (A.symm ∘ chartM i y₀) (chartM i y₀).source :=
      (A.symm.contDiff.contDiffOn.contMDiffOn :
          ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, (Fin s → ℂ) × (Fin d → ℂ)) ω
            A.symm Set.univ).comp he (fun _ _ => Set.mem_univ _)
    have hq : ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin s → ℂ) ω
        (fun b => (A.symm (chartM i y₀ b)).1) (chartM i y₀).source :=
      (contDiffOn_fst (s := Set.univ)).contMDiffOn.comp hCH (fun _ _ => Set.mem_univ _)
    have hSnd : ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (fun b => (A.symm (chartM i y₀ b)).2) (chartM i y₀).source :=
      (contDiffOn_snd (s := Set.univ)).contMDiffOn.comp hCH (fun _ _ => Set.mem_univ _)
    have hsc : ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
        (fun b => c.symm (A.symm (chartM i y₀ b)).2) (chartM i y₀).source := by
      apply (contMDiffOn_chart_symm (x := y₀)).comp hSnd ?_
      rintro b ⟨p, hpW, rfl⟩
      have hb : A.symm (chartM i y₀ (π p)) = Fn i c p := hAsymm p
      show (A.symm (chartM i y₀ (π p))).2 ∈ c.target
      rw [hb]
      show (if h : p.1.1 i = 0 then (0 : Fin d → ℂ)
        else c (borelUnit (p.1.1 i)⁻¹ • p.2)) ∈ c.target
      rw [dite_eq_right hpW.1]
      exact c.map_source' hpW.2
    -- The partial diffeomorphism at the point ⟨q₀, y₀⟩.
    let h₂ : (Fin s → ℂ) × Y → (Fin s → ℂ) × (Fin d → ℂ) := fun p => (p.1, c p.2)
    have h2 : ContMDiffOn (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω h₂ (Set.univ ×ˢ c.source) := by
      have hfst : ContMDiffOn (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, Fin s → ℂ)) ω
          (Prod.fst : (Fin s → ℂ) × Y → Fin s → ℂ) (Set.univ ×ˢ c.source) :=
        contMDiffOn_fst
      have hc2 : ContMDiffOn (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, Fin d → ℂ)) ω
          (c ∘ (Prod.snd : (Fin s → ℂ) × Y → Y)) (Set.univ ×ˢ c.source) :=
        (contMDiffOn_chart (x := y₀)).comp
          (contMDiffOn_snd (s := Set.univ ×ˢ c.source)) (fun p hp => hp.2)
      exact hfst.prodMk hc2
    have h2M : ContMDiffOn (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin (d + s) → ℂ) ω
        (A ∘ h₂) (Set.univ ×ˢ c.source) := by
      have hA : ContMDiffOn (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          𝓘(ℂ, Fin (d + s) → ℂ) ω A Set.univ := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact A.contDiff.contDiffOn.contMDiffOn
      exact hA.comp h2 (fun p hp => Set.mem_univ _)
    -- The composite chart-inverse restricted to the source.
    have hsymmA : ContMDiffOn (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + s) → ℂ) ω ((chartM i y₀).invFun ∘ A ∘ h₂)
          (Set.univ ×ˢ c.source) := by
      have htarget : (Set.univ ×ˢ c.source) ⊆
          (A ∘ h₂) ⁻¹' (chartM i y₀).target := by
        rintro p hp
        show A (p.1, c p.2) ∈ A '' (Set.univ ×ˢ c.target)
        exact ⟨(p.1, c p.2), ⟨Set.mem_univ _, c.map_source' hp.2⟩, rfl⟩
      exact hesymm.comp h2M htarget
    have heq_fun : Set.EqOn (fun p : (Fin s → ℂ) × Y =>
          let v : Fin (s + 1) → ℂ := i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1
          (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
            ⟨v, by intro hv; have h := congrFun hv i; simp [v] at h⟩ p.2 :
              (borelApproximation Y s)))
        ((chartM i y₀).invFun ∘ A ∘ h₂) (Set.univ ×ˢ c.source) := by
      intro p hp
      have hp2 : p.2 ∈ c.source := hp.2
      show TauCeti.BalancedProduct.mk ℂˣ (E := {x : Fin (s + 1) → ℂ // x ≠ 0})
          ⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1, _⟩ p.2 =
        (chartM i y₀).invFun (A (p.1, c p.2))
      show TauCeti.BalancedProduct.mk ℂˣ (E := {x : Fin (s + 1) → ℂ // x ≠ 0})
          ⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1, _⟩ p.2 =
        (chartE i (chartAt (Fin d → ℂ) y₀)).invFun (A.symm (A (p.1, c p.2)))
      rw [A.symm_apply_apply]
      show TauCeti.BalancedProduct.mk ℂˣ (E := {x : Fin (s + 1) → ℂ // x ≠ 0})
          ⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1, _⟩ p.2 =
        TauCeti.BalancedProduct.mk ℂˣ ⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1, hvec i p.1⟩ (c.symm (c p.2))
      rw [c.left_inv hp2]
    have hf_smooth : ContMDiffOn (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin (d + s) → ℂ)) (M' := (borelApproximation Y s)) ω
        (fun p : (Fin s → ℂ) × Y =>
          (let v : Fin (s + 1) → ℂ := i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1
          TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
            ⟨v, by intro hv; have h := congrFun hv i; simp [v] at h⟩ p.2 : (borelApproximation Y s)))
        (Set.univ ×ˢ c.source) :=
      hsymmA.congr fun p hp => heq_fun hp
    -- Smoothness of the inverse map.
    have hinv : ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ)
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) ω
        (fun b => ((A.symm (chartM i y₀ b)).1, c.symm (A.symm (chartM i y₀ b)).2))
        (π '' W i c) := by
      rw [show (π '' W i c) = (chartM i y₀).source from rfl]
      have hy : ContMDiffOn 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
          (fun b => c.symm (A.symm (chartM i y₀ b)).2) (chartM i y₀).source := hsc
      exact hq.prodMk hy
    let Φ₀toFun : (Fin s → ℂ) × Y → (borelApproximation Y s) := fun p =>
      let v : Fin (s + 1) → ℂ := i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1
      (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
        ⟨v, by intro hv; have h := congrFun hv i; simp [v] at h⟩ p.2 :
          (borelApproximation Y s))
    let Φ₀ : PartialDiffeomorph (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        𝓘(ℂ, Fin (d + s) → ℂ) ((Fin s → ℂ) × Y) (borelApproximation Y s) ω :=
      { toFun := Φ₀toFun
        invFun := fun b => ((A.symm (chartM i y₀ b)).1, c.symm (A.symm (chartM i y₀ b)).2)
        source := Set.univ ×ˢ c.source
        target := π '' W i c
        map_source' := by
          rintro p hp
          refine ⟨(⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1, hvec i p.1⟩, p.2), ⟨?_, ?_⟩, rfl⟩
          · show (i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1) i ≠ 0
            rw [Fin.insertNth_apply_same]
            exact one_ne_zero
          · show borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1) i)⁻¹ • p.2 ∈ c.source
            rw [Fin.insertNth_apply_same, inv_one, hbu1, one_smul]
            exact hp.2
        map_target' := by
          rintro b hb
          obtain ⟨p, hpW, rfl⟩ := hb
          refine ⟨Set.mem_univ _, ?_⟩
          show c.symm (A.symm (chartM i y₀ (π p))).2 ∈ c.source
          rw [hAsymm]
          show c.symm ((fun j => p.1.1 (i.succAbove j) / p.1.1 i,
            if h : p.1.1 i = 0 then (0 : Fin d → ℂ)
            else c (borelUnit (p.1.1 i)⁻¹ • p.2)).2) ∈ c.source
          rw [show (if h : p.1.1 i = 0 then (0 : Fin d → ℂ)
              else c (borelUnit (p.1.1 i)⁻¹ • p.2)) = c (borelUnit (p.1.1 i)⁻¹ • p.2)
            from dite_eq_right hpW.1]
          rw [c.left_inv hpW.2]
          exact hpW.2
        left_inv' := by
          rintro p hp
          have hp2 : p.2 ∈ c.source := hp.2
          have hFq : Fn i c (⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1, hvec i p.1⟩, p.2) = (p.1, c p.2) := by
            show ((fun j => (i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1) (i.succAbove j) / (i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1) i),
              if h : (i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1) i = 0 then (0 : Fin d → ℂ)
              else c (borelUnit ((i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1) i)⁻¹ • p.2)) = (p.1, c p.2)
            rw [dite_eq_right (by rw [Fin.insertNth_apply_same]; exact one_ne_zero),
              Fin.insertNth_apply_same, inv_one, hbu1, one_smul]
            apply Prod.ext
            · funext j
              show i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1 (i.succAbove j) /
                (1 : ℂ) = p.1 j
              rw [Fin.insertNth_apply_succAbove, div_one]
            · rfl
          have hb : chartM i y₀ (Φ₀toFun p) = A (p.1, c p.2) := by
            show A ((chartE i (chartAt (Fin d → ℂ) y₀)) (Φ₀toFun p)) = A (p.1, c p.2)
            have heq : (chartE i (chartAt (Fin d → ℂ) y₀)) (Φ₀toFun p) =
                (p.1, c p.2) := by
              show Fn i (chartAt (Fin d → ℂ) y₀)
                (⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) p.1, hvec i p.1⟩, p.2) = (p.1, c p.2)
              rw [hFq]
            rw [heq]
          show ((A.symm (chartM i y₀ (Φ₀toFun p))).1,
            c.symm (A.symm (chartM i y₀ (Φ₀toFun p))).2) = p
          rw [hb, A.symm_apply_apply]
          show (p.1, c.symm (c p.2)) = p
          rw [c.left_inv hp2]
        right_inv' := by
          rintro b hb
          obtain ⟨p, hpW, rfl⟩ := hb
          have hsymmB : A.symm (chartM i y₀ (π p)) = Fn i c p := hAsymm p
          set g := borelUnit (p.1.1 i)⁻¹ with hg_def
          have hgp : ∀ j, (g • p.1.1) j = (p.1.1 i)⁻¹ * p.1.1 j := fun j => by
            rw [Pi.smul_apply, Units.smul_def, smul_eq_mul,
              borelUnit_val (inv_ne_zero hpW.1)]
          have hv' : i.insertNth (α := fun _ => ℂ) (1 : ℂ)
              (fun j => p.1.1 (i.succAbove j) / p.1.1 i) = g • p.1.1 := by
            funext j
            by_cases hj : j = i
            · subst hj
              rw [Fin.insertNth_apply_same, hgp, inv_mul_cancel₀ hpW.1]
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
              rw [Fin.insertNth_apply_succAbove, hgp, div_eq_inv_mul]
          have h1 : (A.symm (chartM i y₀ (π p))).1 =
              fun j => p.1.1 (i.succAbove j) / p.1.1 i := by
            rw [hsymmB]
          have h2 : c.symm (A.symm (chartM i y₀ (π p))).2 = g • p.2 := by
            rw [hsymmB]
            show c.symm ((if h : p.1.1 i = 0 then (0 : Fin d → ℂ)
                else c (borelUnit (p.1.1 i)⁻¹ • p.2))) = g • p.2
            rw [dite_eq_right hpW.1, c.left_inv hpW.2]
          show TauCeti.BalancedProduct.mk ℂˣ (E := {x : Fin (s + 1) → ℂ // x ≠ 0})
              ⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) (A.symm (chartM i y₀ (π p))).1, _⟩
              (c.symm (A.symm (chartM i y₀ (π p))).2) = π p
          rw [h1, h2]
          have hvecg : (⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ) (fun j => p.1.1 (i.succAbove j) / p.1.1 i),
              hvec i _⟩ : ↥(Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))) = g • p.1 :=
            Subtype.ext hv'
          have hmk : TauCeti.BalancedProduct.mk ℂˣ ⟨i.insertNth (α := fun _ => ℂ) (1 : ℂ)
              (fun j => p.1.1 (i.succAbove j) / p.1.1 i), hvec i _⟩ (g • p.2) =
              TauCeti.BalancedProduct.mk ℂˣ p.1 p.2 := by
            rw [hvecg]
            have h1' := TauCeti.BalancedProduct.mk_smul_left g p.1 (g • p.2)
            rwa [inv_smul_smul] at h1'
          exact hmk
        open_source := isOpen_univ.prod c.open_source
        open_target := hπ.isOpenMap _ (hW_open i c)
        contMDiffOn_toFun := hf_smooth
        contMDiffOn_invFun := hinv }
    have hmem : (q₀, y₀) ∈ Φ₀.source := ⟨Set.mem_univ _, mem_chart_source _ _⟩
    exact PartialDiffeomorph.isLocalDiffeomorphAt _ _ _ Φ₀ hmem
  exact ⟨charts, hMan, hΦ⟩
