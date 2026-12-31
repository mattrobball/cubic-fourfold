module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.def.iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.def.iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import HodgeAtoms.Nodes.def.iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.energy_extension
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open Filter Topology
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Positive-shift vector identity in the curve lattice. -/
theorem baseVectorExpansionPositive (G : Type) [AddCommGroup G] (k : ℤ) (e : G × (Fin 3 → ℤ)) :
    ((0, ![k, -k, 0]) + e : G × (Fin 3 → ℤ)) + k • (0, ![-1, 0, 1]) =
      e + k • (0, ![0, -1, 1]) := by
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_add, Prod.smul_fst]
  · funext i
    fin_cases i <;>
      simp [Prod.snd_add, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul,
        Matrix.vecHead, Matrix.vecTail] <;>
      omega

/-- Negative-shift vector identity in the curve lattice. -/
theorem baseVectorExpansionNegative (G : Type) [AddCommGroup G] (k : ℤ)
    (c : G × (Fin 3 → ℤ)) :
    c + k • (0, ![-1, 0, 1]) = c + (-k) • (0, ![1, 0, -1]) := by
  congr 1
  refine Prod.ext ?_ ?_
  · simp [Prod.smul_fst]
  · funext i
    fin_cases i <;>
      simp [Pi.smul_apply, zsmul_eq_mul, Matrix.vecHead, Matrix.vecTail]

/-- The lattice finiteness behind the chamber support: under the pole-support
decomposition for positive shifts, any interior dual-cone energy functional has
only finitely many contributing pairs below a bound. -/
theorem baseChamberFiniteness
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    let D := effectiveNumericalCurveClasses W.structureMap
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let CX : AddSubmonoid Λ := lat.2.1.2.1
    let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
    let exponent (d : D) (k : ℤ) : Λ := coord d + k • (0, ![-1, 0, 1])
    ∀ (contributes : D → ℤ → Prop),
      (∀ d k, contributes d k → 0 < k → ∃ e : lat.2.1.1,
        coord d = (0, ![k, -k, 0]) + e.val) →
      ∀ (ℓ : Λ →+ ℝ), (∀ l ∈ CX, l ≠ 0 → 0 < ℓ l) →
        ℓ ∈ @interior _
          (TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance)
          {e | ∀ c : CX, 0 ≤ e c.val} → ∀ E : ℝ,
        {q : D × ℤ | ℓ (exponent q.1 q.2) ≤ E ∧ contributes q.1 q.2}.Finite := by
  dsimp only
  intro contributes hpole ℓ hpos hint E
  classical
  letI : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
  let D := effectiveNumericalCurveClasses W.structureMap
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  letI : TopologicalSpace (Λ →+ ℝ) :=
    TopologicalSpace.induced (fun e : Λ →+ ℝ => (e : Λ → ℝ)) inferInstance
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW : AddSubmonoid Λ := lat.2.1.1
  let CX : AddSubmonoid Λ := lat.2.1.2.1
  let coord (d : D) : Λ := lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val)
  let exponent (d : D) (k : ℤ) : Λ := coord d + k • (0, ![-1, 0, 1])
  -- Choose an ample class and its additive energy extension.
  let ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp :=
    Classical.choice (masterBlowup_exists_ample X.over I).2
  obtain ⟨Ehom, hEagree, hEnonneg, hEfin, hEexceptional⟩ :=
    masterEffectiveEnergy_exists_extension X.over I r hr codimension _ g ω
  have hcone : CX = QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
      AddSubmonoid.closure {(0, ![0, -1, 1])} :=
    (equivariantCurveLattice_cones (K := ℂ) (R := ℂ) (X := X.over) (I := I) (r := r)
      (hr := hr) (hcodim := codimension)
      (model := ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (g := g)).1
  let v : Λ := (0, ![1, 0, -1])
  let w : Λ := (0, ![0, -1, 1])
  have hmemQW_CX : ∀ q ∈ QW, q ∈ CX := by
    intro q hq
    rw [hcone]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hq)
  have hvCX : v ∈ CX := by
    rw [hcone]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_right
      (AddSubmonoid.mem_closure_of_mem (Set.mem_singleton v)))
  have hwCX : w ∈ CX := by
    rw [hcone]
    exact AddSubmonoid.mem_sup_right
      (AddSubmonoid.mem_closure_of_mem (Set.mem_singleton w))
  have hv_ne : v ≠ 0 := by
    intro h0
    have h := congrFun (congrArg Prod.snd h0) 0
    simp [v] at h
  have hw_ne : w ≠ 0 := by
    intro h0
    have h := congrFun (congrArg Prod.snd h0) 1
    simp [w] at h
  have hvpos : 0 < ℓ v := hpos v hvCX hv_ne
  have hwpos : 0 < ℓ w := hpos w hwCX hw_ne
  let c0 : ℝ := min (ℓ v) (ℓ w)
  have hc0pos : 0 < c0 := lt_min hvpos hwpos
  have hle_v : c0 ≤ ℓ v := min_le_left _ _
  have hle_w : c0 ≤ ℓ w := min_le_right _ _
  have hnonneg_CX : ∀ q ∈ CX, 0 ≤ ℓ q := by
    intro q hq
    by_cases hq0 : q = 0
    · simpa [hq0]
    · exact (hpos q hq hq0).le
  have hcoord_QW : ∀ d : D, coord d ∈ QW := by
    intro d
    have hcoord_eq := (equivariantCurveLattice_coordinates (K := ℂ) (R := ℂ)
      (X := X.over) (I := I) (r := r) (hr := hr) (hcodim := codimension)
      (model := ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) (g := g)).2
    have hmem := masterBlowupCurveEquiv_mem_effective X.over I d.property
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val) ∈ lat.2.1.1
    rw [hcoord_eq]
    exact AddSubmonoid.mem_map.mpr ⟨masterBlowupCurveEquiv X.over I d.val, hmem, rfl⟩
  have hcoord_nonneg : ∀ d : D, 0 ≤ ℓ (coord d) := fun d =>
    hnonneg_CX (coord d) (hmemQW_CX _ (hcoord_QW d))
  have hcoord_inj : Function.Injective coord := by
    intro d1 d2 h
    apply Subtype.ext
    apply (masterBlowupCurveEquiv X.over I).injective
    apply HodgeAtoms.BlowupCoefficientRings.blowupCurveCoordinate_injective ℂ X.over I r hr
      codimension _ g
    exact h
  -- From interiority choose a small t > 0 with `ℓ - t E` nonnegative on CX.
  let S : Set (Λ →+ ℝ) := {e | ∀ c : CX, 0 ≤ e c.val}
  have hℓU : ℓ ∈ interior S := hint
  have hUopen : @IsOpen (Λ →+ ℝ) _
      (interior S) := isOpen_interior
  obtain ⟨O, hOopen, hUeq⟩ :=
    (isOpen_induced_iff (f := fun e : Λ →+ ℝ => (e : Λ → ℝ))).mp hUopen
  have hℓO : (ℓ : Λ → ℝ) ∈ O := by
    have hℓin : ℓ ∈ (fun e : Λ →+ ℝ => (e : Λ → ℝ)) ⁻¹' O := by
      rw [hUeq]
      exact hℓU
    exact hℓin
  obtain ⟨Is, u, hOu, hsubO⟩ := isOpen_pi_iff.mp hOopen (ℓ : Λ → ℝ) hℓO
  have hball : ∀ a ∈ Is, ∃ eps > 0, Metric.ball ((ℓ : Λ → ℝ) a) eps ⊆ u a := by
    intro a ha
    have hmem : u a ∈ 𝓝 ((ℓ : Λ → ℝ) a) :=
      isOpen_iff_mem_nhds.mp (hOu a ha).1 ((ℓ : Λ → ℝ) a) (hOu a ha).2
    exact Metric.mem_nhds_iff.mp hmem
  let epsf : Λ → ℝ := fun a => if ha : a ∈ Is then (hball a ha).choose else 1
  have hepspos : ∀ a ∈ Is, 0 < epsf a := by
    intro a ha
    simp only [epsf, dif_pos ha]
    exact (hball a ha).choose_spec.1
  have hepsball : ∀ a ∈ Is, Metric.ball ((ℓ : Λ → ℝ) a) (epsf a) ⊆ u a := by
    intro a ha
    simp only [epsf, dif_pos ha]
    exact (hball a ha).choose_spec.2
  let δ : ℝ := 1 / ((∑ a ∈ Is, (epsf a)⁻¹) + 1)
  have hδpos : 0 < δ := by
    apply one_div_pos.mpr
    have hsum : 0 ≤ ∑ a ∈ Is, (epsf a)⁻¹ :=
      Finset.sum_nonneg fun a ha => inv_nonneg.mpr (hepspos a ha).le
    linarith
  have hδle : ∀ a ∈ Is, δ ≤ epsf a := by
    intro a ha
    have hsumge : (epsf a)⁻¹ ≤ ∑ b ∈ Is, (epsf b)⁻¹ :=
      Finset.single_le_sum (f := fun b => (epsf b)⁻¹)
        (fun b hb => inv_nonneg.mpr (hepspos b hb).le) ha
    have hsumpos : 0 < ∑ b ∈ Is, (epsf b)⁻¹ :=
      lt_of_lt_of_le (inv_pos.mpr (hepspos a ha)) hsumge
    have hdenpos : 0 < (∑ b ∈ Is, (epsf b)⁻¹) + 1 := by linarith
    show 1 / ((∑ b ∈ Is, (epsf b)⁻¹) + 1) ≤ epsf a
    rw [div_le_iff₀ hdenpos]
    have hinvpos : 0 < epsf a := hepspos a ha
    have hmul : 1 ≤ (∑ b ∈ Is, (epsf b)⁻¹) * epsf a := by
      calc (1 : ℝ) = (epsf a)⁻¹ * epsf a := by field_simp [hinvpos.ne']
        _ ≤ (∑ b ∈ Is, (epsf b)⁻¹) * epsf a :=
          mul_le_mul_of_nonneg_right hsumge hinvpos.le
    have hmul' : 1 ≤ epsf a * (∑ b ∈ Is, (epsf b)⁻¹) := by
      rw [mul_comm]
      exact hmul
    rw [mul_add, mul_one]
    linarith
  let M : ℝ := (∑ a ∈ Is, |Ehom a|) + 1
  have hMpos : 0 < M := by
    have hsum : 0 ≤ ∑ a ∈ Is, |Ehom a| :=
      Finset.sum_nonneg fun a _ => abs_nonneg _
    linarith
  let t : ℝ := δ / M
  have htpos : 0 < t := div_pos hδpos hMpos
  let F : ℝ → (Λ →+ ℝ) := fun s =>
    { toFun := fun x => ℓ x - s * Ehom x
      map_zero' := by simp
      map_add' := by
        intro x y
        simp [mul_add]
        ring }
  have hFtO : (F t : Λ → ℝ) ∈ O := by
    apply hsubO
    intro a ha
    apply hepsball a ha
    rw [Metric.mem_ball, Real.dist_eq]
    have hEa_le : |Ehom a| ≤ ∑ b ∈ Is, |Ehom b| :=
      Finset.single_le_sum (f := fun b => |Ehom b|)
        (fun b _ => abs_nonneg _) ha
    have hEa_lt : |Ehom a| < M := by
      dsimp [M]
      have hsum : 0 ≤ ∑ b ∈ Is, |Ehom b| :=
        Finset.sum_nonneg fun b _ => abs_nonneg _
      linarith
    have hdiff : (F t : Λ → ℝ) a - (ℓ : Λ → ℝ) a = -(t * Ehom a) := by
      simp [F, t]
    rw [hdiff, abs_neg, abs_mul, abs_of_pos htpos]
    have htE : t * |Ehom a| < δ := by
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hMpos]
      nlinarith
    exact lt_of_lt_of_le htE (hδle a ha)
  have hFtU : F t ∈ interior S := by
    have hmem : F t ∈ (fun e : Λ →+ ℝ => (e : Λ → ℝ)) ⁻¹' O := hFtO
    rwa [← hUeq]
  have hFtS : F t ∈ S := interior_subset hFtU
  have hdom : ∀ q ∈ CX, 0 ≤ ℓ q - t * Ehom q := by
    intro q hq
    have := hFtS ⟨q, hq⟩
    simpa [F] using this
  -- Finite sublevel sets of `ℓ` on `QW`, from the additive energy `Ehom`.
  have hfiniteQ : ∀ B : ℝ, {e : lat.2.1.1 | ℓ e.val ≤ B}.Finite := by
    intro B
    refine Set.Finite.of_injOn (f := fun e : lat.2.1.1 => e.val)
      (t := {q : Λ | q ∈ lat.2.1.1 ∧ Ehom q < B / t + 1})
      ?_ Subtype.val_injective.injOn (hEfin (B / t + 1))
    intro e he
    refine ⟨?_, ?_⟩
    · exact e.property
    · have hqCX : e.val ∈ CX := hmemQW_CX _ e.property
      have hnonneg := hdom e.val hqCX
      have hE : Ehom e.val ≤ ℓ e.val / t := by
        rw [le_div_iff₀ htpos]
        nlinarith
      have hBle : ℓ e.val / t ≤ B / t :=
        div_le_div_of_nonneg_right he htpos.le
      nlinarith
  -- Bound the shift `k`.
  obtain ⟨N, hN⟩ := exists_nat_gt (E / c0)
  have hcoord_exp_le : ∀ d k, ℓ (exponent d k) ≤ E → contributes d k → 0 ≤ k →
      (k : ℝ) * c0 ≤ E := by
    intro d k hle hc hk
    by_cases hposk : 0 < k
    · obtain ⟨e, he⟩ := hpole d k hc hposk
      have hexp_eq : exponent d k = e.val + k • w := by
        dsimp [exponent, w, coord]
        rw [he]
        exact baseVectorExpansionPositive (N₁[X.over]) k e.val
      have hℓe : 0 ≤ ℓ e.val :=
        hnonneg_CX e.val (hmemQW_CX _ e.property)
      have hcalc : ℓ (exponent d k) = ℓ e.val + (k : ℝ) * ℓ w := by
        rw [hexp_eq, map_add]
        congr 1
        have hz : ∀ (z : ℤ) (x : Λ), ℓ (z • x) = (z : ℝ) * ℓ x := by
          intro z x
          simpa [zsmul_eq_mul] using map_zsmul ℓ z x
        rw [hz k w]
      have hkR0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hposk.le
      have hkw : (k : ℝ) * c0 ≤ (k : ℝ) * ℓ w :=
        mul_le_mul_of_nonneg_left hle_w hkR0
      nlinarith
    · have hk0 : k = 0 := le_antisymm (le_of_not_gt hposk) hk
      subst hk0
      have hexp0 : exponent d 0 = coord d := by dsimp [exponent]; simp
      have hnonneg : 0 ≤ ℓ (coord d) := hcoord_nonneg d
      have hE : 0 ≤ E := by
        have h' : ℓ (coord d) ≤ E := by simpa [hexp0] using hle
        linarith
      simpa using hE
  have hcoord_neg_le : ∀ d k, ℓ (exponent d k) ≤ E → contributes d k → k ≤ 0 →
      ((-k : ℤ) : ℝ) * c0 ≤ E := by
    intro d k hle hc hk
    by_cases hneg : k < 0
    · have hexp_eq : exponent d k = coord d + (-k) • v := by
        dsimp [exponent, v]
        exact baseVectorExpansionNegative (N₁[X.over]) k (coord d)
      have hℓc : 0 ≤ ℓ (coord d) := hcoord_nonneg d
      have hcalc : ℓ (exponent d k) = ℓ (coord d) + ((-k : ℤ) : ℝ) * ℓ v := by
        rw [hexp_eq, map_add]
        congr 1
        have hz : ∀ (z : ℤ) (x : Λ), ℓ (z • x) = (z : ℝ) * ℓ x := by
          intro z x
          simpa [zsmul_eq_mul] using map_zsmul ℓ z x
        rw [hz (-k) v]
      have hknonneg : (0 : ℝ) ≤ ((-k : ℤ) : ℝ) := by
        have : (0 : ℤ) ≤ -k := by omega
        exact_mod_cast this
      have hkv : ((-k : ℤ) : ℝ) * c0 ≤ ((-k : ℤ) : ℝ) * ℓ v :=
        mul_le_mul_of_nonneg_left hle_v hknonneg
      nlinarith
    · have hk0 : k = 0 := le_antisymm hk (le_of_not_gt hneg)
      subst hk0
      have hexp0 : exponent d 0 = coord d := by dsimp [exponent]; simp
      have hnonneg : 0 ≤ ℓ (coord d) := hcoord_nonneg d
      have hE : 0 ≤ E := by
        have h' : ℓ (coord d) ≤ E := by simpa [hexp0] using hle
        linarith
      simpa using hE
  -- Finiteness for each fixed shift `k`, among contributing pairs below `E`.
  have hfin_d : ∀ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      {d : D | contributes d k ∧ ℓ (exponent d k) ≤ E}.Finite := by
    intro k hk
    by_cases hposk : 0 < k
    · let shift : Λ := (0, ![k, -k, 0])
      have hsub : {d : D | contributes d k ∧ ℓ (exponent d k) ≤ E} ⊆
          {d : D | coord d - shift ∈ (Subtype.val ''
            {e : lat.2.1.1 | ℓ e.val ≤ E})} := by
        intro d hd
        have hd' : contributes d k := hd.1
        have hle : ℓ (exponent d k) ≤ E := hd.2
        obtain ⟨e, he⟩ := hpole d k hd' hposk
        change coord d - shift ∈ Subtype.val '' {e : lat.2.1.1 | ℓ e.val ≤ E}
        refine ⟨e, ?_, ?_⟩
        · have hexp_eq : exponent d k = e.val + k • w := by
            dsimp [exponent, w, coord]
            rw [he]
            exact baseVectorExpansionPositive (N₁[X.over]) k e.val
          have hcalc : ℓ (exponent d k) = ℓ e.val + (k : ℝ) * ℓ w := by
            rw [hexp_eq, map_add]
            congr 1
            have hz : ∀ (z : ℤ) (x : Λ), ℓ (z • x) = (z : ℝ) * ℓ x := by
              intro z x
              simpa [zsmul_eq_mul] using map_zsmul ℓ z x
            rw [hz k w]
          have hkR0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hposk.le
          have hkw_nonneg : 0 ≤ (k : ℝ) * ℓ w := mul_nonneg hkR0 hwpos.le
          show ℓ e.val ≤ E
          nlinarith
        · have he' : coord d = shift + e.val := by
            simpa [coord, shift] using he
          rw [he']
          exact (add_sub_cancel_left shift e.val).symm
      have hinj : Set.InjOn (fun d : D => coord d - shift)
          {d : D | contributes d k ∧ ℓ (exponent d k) ≤ E} := by
        intro d1 _ d2 _ h
        apply hcoord_inj
        exact sub_left_inj.mp h
      refine Set.Finite.of_injOn (f := fun d : D => coord d - shift)
        (t := Subtype.val '' {e : lat.2.1.1 | ℓ e.val ≤ E}) ?_ hinj
        ((hfiniteQ E).image (fun e : lat.2.1.1 => e.val))
      intro d hd
      exact hsub hd
    · have hk0 : k ≤ 0 := le_of_not_gt hposk
      have hsub : {d : D | contributes d k ∧ ℓ (exponent d k) ≤ E} ⊆
          {d : D | coord d ∈ Subtype.val '' {e : lat.2.1.1 | ℓ e.val ≤ E}} := by
        intro d hd
        have hd' : contributes d k := hd.1
        have hle : ℓ (exponent d k) ≤ E := hd.2
        refine ⟨⟨coord d, hcoord_QW d⟩, ?_, rfl⟩
        have hexp_eq : exponent d k = coord d + (-k) • v := by
          dsimp [exponent, v]
          exact baseVectorExpansionNegative (N₁[X.over]) k (coord d)
        have hcalc : ℓ (exponent d k) = ℓ (coord d) + ((-k : ℤ) : ℝ) * ℓ v := by
          rw [hexp_eq, map_add]
          congr 1
          have hz : ∀ (z : ℤ) (x : Λ), ℓ (z • x) = (z : ℝ) * ℓ x := by
            intro z x
            simpa [zsmul_eq_mul] using map_zsmul ℓ z x
          rw [hz (-k) v]
        have hnonneg : 0 ≤ ((-k : ℤ) : ℝ) * ℓ v := by
          apply mul_nonneg
          · have : (0 : ℤ) ≤ -k := by omega
            exact_mod_cast this
          · exact hvpos.le
        show ℓ (coord d) ≤ E
        nlinarith
      refine Set.Finite.of_injOn (f := fun d : D => coord d)
        (t := Subtype.val '' {e : lat.2.1.1 | ℓ e.val ≤ E}) ?_ hcoord_inj.injOn
        ((hfiniteQ E).image (fun e : lat.2.1.1 => e.val))
      intro d hd
      exact hsub hd
  -- Cover by the finite shifts and the finite degree sets.
  let Kset : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsubset : {q : D × ℤ | ℓ (exponent q.1 q.2) ≤ E ∧ contributes q.1 q.2} ⊆
      ⋃ k ∈ Kset, {q : D × ℤ | q.2 = k ∧ contributes q.1 k ∧
        ℓ (exponent q.1 k) ≤ E} := by
    rintro ⟨d, k⟩ ⟨hle, hc⟩
    have hkmem : k ∈ Kset := by
      rw [Finset.mem_Icc]
      constructor
      · -- lower bound
        by_cases hkneg : k < 0
        · have hbound := hcoord_neg_le d k hle hc hkneg.le
          have hkR : ((-k : ℤ) : ℝ) ≤ E / c0 := by
            rw [le_div_iff₀ hc0pos]
            nlinarith
          have hkN : ((-k : ℤ) : ℝ) < N := lt_of_le_of_lt hkR hN
          have h : (-k : ℤ) ≤ (N : ℤ) := by exact_mod_cast le_of_lt hkN
          linarith
        · have hknonneg : (0 : ℤ) ≤ k := le_of_not_gt hkneg
          have hN0 : (-(N : ℤ)) ≤ 0 := by simp
          exact le_trans hN0 hknonneg
      · -- upper bound
        by_cases hkpos : 0 < k
        · have hbound := hcoord_exp_le d k hle hc hkpos.le
          have hkR : (k : ℝ) ≤ E / c0 := by
            rw [le_div_iff₀ hc0pos]
            nlinarith
          have hkN : (k : ℝ) < N := lt_of_le_of_lt hkR hN
          have h : k ≤ (N : ℤ) := by exact_mod_cast le_of_lt hkN
          exact h
        · have hknonpos : k ≤ 0 := le_of_not_gt hkpos
          have hN0 : (0 : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.zero_le N
          exact le_trans hknonpos hN0
    refine Set.mem_biUnion hkmem ?_
    exact ⟨rfl, hc, hle⟩
  have hfin_union : (⋃ k ∈ Kset, {q : D × ℤ | q.2 = k ∧ contributes q.1 k ∧
      ℓ (exponent q.1 k) ≤ E}).Finite := by
    refine (Kset.finite_toSet).biUnion ?_
    intro k hk
    have hfd := hfin_d k (Finset.mem_coe.mp hk)
    have himg : ((fun d : D => (d, k)) '' {d : D | contributes d k ∧
        ℓ (exponent d k) ≤ E}).Finite :=
      hfd.image (fun d : D => (d, k))
    refine himg.subset ?_
    rintro ⟨d, k'⟩ ⟨rfl, hc, hle⟩
    exact ⟨d, ⟨hc, hle⟩, rfl⟩
  exact hfin_union.subset hsubset

end HodgeAtoms
