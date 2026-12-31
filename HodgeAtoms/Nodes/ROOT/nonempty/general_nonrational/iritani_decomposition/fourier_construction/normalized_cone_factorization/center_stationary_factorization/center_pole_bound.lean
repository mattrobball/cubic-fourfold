module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_center_fourier_factorization
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.center_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.finiteness
public import Mathlib.Data.Set.Finite.List
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- The branchwise pole bound for a center stationary factorization datum.  The
bound is built from the degree lower bounds of the chart factors and from the
finitely many center classes mapping to one lattice exponent; the maximum over
finite decompositions in the effective monoid makes it superadditive. -/
theorem exists_centerStationaryPoleBound
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (D : IritaniActualCenterFourierFactorization X I r hr codimension g frame) :
    ∀ j : Fin (r - 1),
      ∃ bound : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → ℕ,
        bound 0 0 = 0 ∧
        (∀ l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
          ∀ l' ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1,
          ∀ m m', bound l m + bound l' m' ≤ bound (l + l') (m + m')) ∧
        (∀ l m k, k < -(bound l m : ℤ) →
          ((D.factors j).primary (l, k) m -
            (if (l, k) = (0, 0) ∧ m = 0 then
              masterCenterBranchShift X I r hr codimension j else 0)) = 0 ∧
          (D.factors j).regular (l, k) m = 0) ∧
        (∀ d, -(bound ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 0 : ℤ) ≤
          ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2) ∧
        (∀ k : ℤ, k ≤ 0 →
          ((D.factors j).primary (0, k) 0 -
            (if (0, k) = (0, 0) ∧ (0 : (Fin N ×ₗ ℕ) →₀ ℕ) = 0 then
              masterCenterBranchShift X I r hr codimension j else 0)) = 0 ∧
          (D.factors j).regular (0, k) 0 = if k = 0 then 1 else 0) := by
  classical
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let J := Fin N ×ₗ ℕ
  let M := J →₀ ℕ
  let G := Λ × M
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let data := masterCenterNormalData X I r hr codimension
  let Z := data.1
  let DZ := effectiveNumericalCurveClasses Z.structureMap
  let ex := masterFourierNovikovExponents X I r hr codimension g
  let model : Σ G : Grp (Over S), ModObj G.X Pline :=
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩
  let ω : AmpleRealDivisorClass C[X.over,I].blowUp :=
    Classical.choice (masterBlowup_exists_ample X.over I).2
  let Ew : QW →+ ℝ :=
    masterEffectiveEnergy X.over I r hr codimension g
      (masterOrdinaryCurveCoord_surjective X.over I r hr codimension model g) ω
  have hE := masterEffectiveEnergy_pos_and_finite X.over I r hr codimension model g ω
  have hEpos : ∀ β : QW, β ≠ 0 → 0 < Ew β := hE.1
  have hEfin : ∀ B : ℝ, {β : QW | Ew β < B}.Finite := hE.2
  let A : AddSubmonoid G :=
    { carrier := {x : G | x.1 ∈ QW}
      zero_mem' := QW.zero_mem
      add_mem' := by
        intro x y hx hy
        exact QW.add_mem hx hy }
  let bulkWeight (a : J) : ℤ :=
    2 - (frame.degree (ofLex a).1 : ℤ) - 2 * ((ofLex a).2 : ℤ)
  let bulkdeg (m : M) : ℤ := m.sum (fun a e => (e : ℤ) * bulkWeight a)
  let latdeg (l : Λ) : ℤ := lat.1.2.2.2 l
  let Efun : G → ℝ := fun x =>
    (if h : x.1 ∈ QW then Ew ⟨x.1, h⟩ else 0) + ((x.2.degree : ℕ) : ℝ)
  have hEfun_zero : Efun 0 = 0 := by
    dsimp only [Efun]
    have h0 : ((0 : G).1) ∈ QW := by
      change (0 : Λ) ∈ QW
      exact QW.zero_mem
    rw [dif_pos h0]
    have hsub : (⟨(0 : G).1, h0⟩ : QW) = 0 := by
      apply Subtype.ext
      rfl
    rw [hsub, map_zero]
    simp
  have hEfun_add : ∀ {x y : G}, x ∈ A → y ∈ A → Efun (x + y) = Efun x + Efun y := by
    intro x y hx hy
    have hx' : x.1 ∈ QW := hx
    have hy' : y.1 ∈ QW := hy
    have hxy' : (x + y).1 ∈ QW := QW.add_mem hx' hy'
    simp only [Efun]
    rw [dif_pos hxy', dif_pos hx', dif_pos hy']
    have hsub : (⟨(x + y).1, hxy'⟩ : QW) =
        (⟨x.1, hx'⟩ : QW) + ⟨y.1, hy'⟩ := by
      rfl
    rw [hsub, map_add]
    have hdeg : ((x + y).2).degree = x.2.degree + y.2.degree := by
      exact map_add Finsupp.degree x.2 y.2
    rw [hdeg]
    push_cast
    ring
  have hEfun_pos : ∀ y ∈ A, y ≠ 0 → 0 < Efun y := by
    intro y hy hy0
    have hl : y.1 ∈ QW := hy
    by_cases hl0 : y.1 = 0
    · have hm0 : y.2 ≠ 0 := by
        intro hm0
        apply hy0
        exact Prod.ext hl0 hm0
      have hdegpos : (0 : ℝ) < ((y.2.degree : ℕ) : ℝ) := by
        have hpos : 0 < y.2.degree := by
          by_contra hle
          have hz : y.2.degree = 0 := Nat.eq_zero_of_not_pos hle
          exact hm0 ((Finsupp.degree_eq_zero_iff y.2).mp hz)
        exact_mod_cast hpos
      have hdpos : (if h : y.1 ∈ QW then Ew ⟨y.1, h⟩ else 0) = Ew ⟨y.1, hl⟩ := by
        rw [dif_pos hl]
      simp only [Efun]
      rw [hdpos]
      have hsub0 : (⟨y.1, hl⟩ : QW) = 0 := by
        apply Subtype.ext
        exact hl0
      rw [hsub0, map_zero]
      linarith
    · have hpos : 0 < Ew ⟨y.1, hl⟩ := hEpos ⟨y.1, hl⟩ (by
        intro h
        exact hl0 (congrArg Subtype.val h))
      have hdeg : 0 ≤ ((y.2.degree : ℕ) : ℝ) := by positivity
      have hdpos : (if h : y.1 ∈ QW then Ew ⟨y.1, h⟩ else 0) = Ew ⟨y.1, hl⟩ := by
        rw [dif_pos hl]
      simp only [Efun]
      rw [hdpos]
      linarith
  have hfib : ∀ l : Λ, {d : DZ | (ex.2.2 d).1 = l}.Finite := by
    intro l
    by_cases h : ∃ d : DZ, (ex.2.2 d).1 = l
    · obtain ⟨d0, hd0⟩ := h
      let incl : Z.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
      have hclosed : IsClosedImmersion incl := by
        dsimp only [incl]; infer_instance
      have hbase : incl ≫ X.structureMap = Z.structureMap := by
        rw [Category.assoc]
        exact Over.w data.2.1.hom
      let β : effectiveNumericalCurveClasses X.structureMap :=
        numericalInclusionPushforward incl hbase d0
      refine (finitePushforwardFibers incl hbase β).subset ?_
      intro d hd
      have hd1 := (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d).symm.trans hd
      have hd01 := (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d0).symm.trans hd0
      have hfst := congrArg (fun x : Λ => x.1) (hd1.trans hd01.symm)
      exact Subtype.ext hfst
    · exact Set.finite_empty.subset fun d hd => h ⟨d, hd⟩
  let rhoNeed : Λ → ℕ := fun l =>
    if h : ∃ d : DZ, (ex.2.2 d).1 = l then
      (hfib l).toFinset.sup (fun d => Int.toNat (-(ex.2.2 d).2))
    else 0
  let B0 : G → ℕ := fun x =>
    if x = 0 then 0 else
      Int.toNat (2 - latdeg x.1 - bulkdeg x.2) +
      Int.toNat (-(latdeg x.1 + bulkdeg x.2)) + 2 + rhoNeed x.1
  have hB0_zero : B0 0 = 0 := by simp [B0]
  have hB0_deg : ∀ l m, (l, m) ≠ (0, 0) →
      (-2 * (B0 (l, m) : ℤ) ≤ latdeg l + bulkdeg m - 2) ∧
      (-2 * (B0 (l, m) : ℤ) ≤ latdeg l + bulkdeg m) := by
    intro l m hne
    have hne0 : (l, m) ≠ 0 := by simpa using hne
    have hB0eq : B0 (l, m) =
        Int.toNat (2 - latdeg l - bulkdeg m) +
        Int.toNat (-(latdeg l + bulkdeg m)) + 2 + rhoNeed l := by
      simp only [B0]
      rw [ite_eq_right hne0]
    have h1 : (B0 (l, m) : ℤ) ≥ (Int.toNat (2 - latdeg l - bulkdeg m) : ℤ) := by
      rw [hB0eq]
      push_cast
      omega
    have h2 : (B0 (l, m) : ℤ) ≥ (Int.toNat (-(latdeg l + bulkdeg m)) : ℤ) := by
      rw [hB0eq]
      push_cast
      omega
    have hto (a : ℤ) : (Int.toNat a : ℤ) ≥ a := by
      rw [Int.toNat_eq_max]
      exact le_max_left a 0
    constructor <;> omega
  have hfinA : ∀ x ∈ A, {y : G | y ∈ A ∧ ∃ y' ∈ A, y + y' = x}.Finite := by
    intro x hx
    have hl : x.1 ∈ QW := hx
    have hEl_fin : {β : QW | Ew β < Ew ⟨x.1, hl⟩ + 1}.Finite := hEfin _
    have hm_fin : {m' : M | m' ≤ x.2}.Finite := fourierFinsupp_le_finite x.2
    refine (hEl_fin.prod hm_fin).image
      (fun p : QW × M => ((p.1 : Λ), p.2)) |>.subset ?_
    intro y hy
    obtain ⟨hyA, y', hy'A, hyy'⟩ := hy
    have hl' : y.1 ∈ QW := hyA
    have hl'' : y'.1 ∈ QW := hy'A
    have hsum1 : y.1 + y'.1 = x.1 := congrArg Prod.fst hyy'
    have hsum2 : y.2 + y'.2 = x.2 := congrArg Prod.snd hyy'
    let β : QW := ⟨y.1, hl'⟩
    have hβlt : Ew β < Ew ⟨x.1, hl⟩ + 1 := by
      have hnonneg : 0 ≤ Ew ⟨y'.1, hl''⟩ := by
        by_cases h0 : (⟨y'.1, hl''⟩ : QW) = 0
        · rw [h0, map_zero]
        · exact (hEpos ⟨y'.1, hl''⟩ h0).le
      have hadd : Ew β + Ew ⟨y'.1, hl''⟩ = Ew ⟨x.1, hl⟩ := by
        have hsub : β + ⟨y'.1, hl''⟩ = ⟨x.1, hl⟩ := by
          apply Subtype.ext
          exact hsum1
        rw [← hsub, map_add]
      linarith
    have hmle : y.2 ≤ x.2 := by
      rw [← hsum2]
      change ∀ a, y.2 a ≤ (y.2 + y'.2) a
      intro a
      rw [Finsupp.add_apply]
      omega
    refine ⟨(β, y.2), ⟨hβlt, hmle⟩, ?_⟩
    rfl
  -- Finiteness of decomposition lists, proved from the positive real energy.
  have hdecompFinite : ∀ x ∈ A,
      {fs : List G | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
    intro x hx
    by_cases hx0 : x = 0
    · refine Set.finite_singleton ([] : List G) |>.subset ?_
      intro fs hfs
      obtain ⟨hvalid, hsum⟩ := hfs
      cases fs with
      | nil => rfl
      | cons y tl =>
        have hy : y ∈ A ∧ y ≠ 0 := hvalid y List.mem_cons_self
        have hvalid_tl : ∀ z ∈ tl, z ∈ A ∧ z ≠ 0 := fun z hz =>
          hvalid z (List.mem_cons_of_mem _ hz)
        have hsum_mem : (y :: tl).sum ∈ A := by
          have hsumlist : ∀ l : List G, (∀ z ∈ l, z ∈ A) → l.sum ∈ A := by
            intro l hl'
            induction l with
            | nil => exact A.zero_mem
            | cons z zs ih =>
              rw [List.sum_cons]
              exact A.add_mem (hl' z List.mem_cons_self)
                (ih fun w hw => hl' w (List.mem_cons_of_mem _ hw))
          exact hsumlist _ fun z hz => (hvalid z hz).1
        have hsumE : Efun (y :: tl).sum = Efun y + Efun tl.sum := by
          rw [List.sum_cons, hEfun_add hy.1 (by
            have hsumlist : ∀ l : List G, (∀ z ∈ l, z ∈ A) → l.sum ∈ A := by
              intro l hl'
              induction l with
              | nil => exact A.zero_mem
              | cons z zs ih =>
                rw [List.sum_cons]
                exact A.add_mem (hl' z List.mem_cons_self)
                  (ih fun w hw => hl' w (List.mem_cons_of_mem _ hw))
            exact hsumlist tl fun z hz => (hvalid z (List.mem_cons_of_mem _ hz)).1)]
        have hposy : 0 < Efun y := hEfun_pos y hy.1 hy.2
        have hnonneg : 0 ≤ Efun tl.sum := by
          have hsumlist : ∀ l : List G, (∀ z ∈ l, z ∈ A) → l.sum ∈ A := by
            intro l hl'
            induction l with
            | nil => exact A.zero_mem
            | cons z zs ih =>
              rw [List.sum_cons]
              exact A.add_mem (hl' z List.mem_cons_self)
                (ih fun w hw => hl' w (List.mem_cons_of_mem _ hw))
          have hmem := hsumlist tl fun z hz => (hvalid z (List.mem_cons_of_mem _ hz)).1
          by_cases h0 : tl.sum = 0
          · simp [h0, hEfun_zero]
          · exact (hEfun_pos tl.sum hmem h0).le
        have hEeq : Efun x = Efun (y::tl).sum := by rw [hsum]
        rw [hx0, hEfun_zero] at hEeq
        linarith
    · have hxpos : 0 < Efun x := hEfun_pos x hx hx0
      let Pset := {y : G | y ∈ A ∧ y ≠ 0 ∧ ∃ y' ∈ A, y + y' = x}
      have hPfin : Pset.Finite := by
        refine (hfinA x hx).subset ?_
        intro y hy
        obtain ⟨hyA, hy0, y', hy'A, hyy'⟩ := hy
        exact ⟨hyA, ⟨y', hy'A, hyy'⟩⟩
      have hPne : Pset.Nonempty := by
        refine ⟨x, ?_, hx0, 0, A.zero_mem, ?_⟩
        · exact hx
        · exact add_zero x
      obtain ⟨y0, hy0P, hmin⟩ :=
        Set.exists_min_image Pset Efun hPfin hPne
      obtain ⟨hy0A, hy00, -⟩ := hy0P
      have hεpos : 0 < Efun y0 := hEfun_pos y0 hy0A hy00
      obtain ⟨K, hK⟩ := exists_nat_gt (Efun x / Efun y0)
      have hsumA : ∀ l : List G, (∀ z ∈ l, z ∈ A) → l.sum ∈ A := by
        intro l hl'
        induction l with
        | nil => exact A.zero_mem
        | cons z zs ih =>
          rw [List.sum_cons]
          exact A.add_mem (hl' z List.mem_cons_self)
            (ih fun w hw => hl' w (List.mem_cons_of_mem _ hw))
      have hsumE : ∀ l : List G, (∀ z ∈ l, z ∈ A) →
          Efun l.sum = (l.map Efun).sum := by
        intro l hl'
        induction l with
        | nil => simp [hEfun_zero]
        | cons z zs ih =>
          rw [List.sum_cons, List.map_cons, List.sum_cons,
            hEfun_add (hl' z List.mem_cons_self)
              (hsumA zs fun w hw => hl' w (List.mem_cons_of_mem _ hw)),
            ih fun w hw => hl' w (List.mem_cons_of_mem _ hw)]
      have hlen : ∀ fs : List G,
          (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) → fs.sum = x → fs.length ≤ K := by
        intro fs hvalid hsum
        have hall : ∀ y ∈ fs, Efun y0 ≤ Efun y := by
          intro y hy
          have hmem : y ∈ Pset := by
            refine ⟨(hvalid y hy).1, (hvalid y hy).2, ?_⟩
            obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy
            refine ⟨(l1 ++ l2).sum, hsumA _ fun z hz => ?_, ?_⟩
            · rcases List.mem_append.mp hz with hz | hz
              · exact (hvalid z (List.mem_append_left _ hz)).1
              · exact (hvalid z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))).1
            · rw [← hsum]
              rw [List.sum_append, List.sum_append, List.sum_cons, add_left_comm]
          exact hmin y hmem
        have hsumE' : Efun x = (fs.map Efun).sum := by
          rw [← hsum]
          exact hsumE fs fun z hz => (hvalid z hz).1
        have hsum_le : fs.length * Efun y0 ≤ (fs.map Efun).sum := by
          have hlist : ∀ (l : List G), (∀ y ∈ l, Efun y0 ≤ Efun y) →
              l.length * Efun y0 ≤ (l.map Efun).sum := by
            intro l hl
            induction l with
            | nil => simp
            | cons z zs ih =>
              rw [List.length_cons, List.map_cons, List.sum_cons]
              have h1 : Efun y0 ≤ Efun z := hl z List.mem_cons_self
              have h2 := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
              have : ((zs.length + 1 : ℕ) : ℝ) * Efun y0 =
                  Efun y0 + (zs.length : ℝ) * Efun y0 := by push_cast; ring
              rw [this]
              linarith
          exact hlist fs hall
        have hKlt : (fs.length : ℝ) * Efun y0 < (K : ℝ) * Efun y0 := by
          have hxlt : Efun x < (K : ℝ) * Efun y0 := by
            simpa only [mul_comm (Efun y0) (K : ℝ)] using (div_lt_iff₀ hεpos).mp hK
          rw [hsumE'] at hxlt
          exact lt_of_le_of_lt hsum_le hxlt
        have hlen_lt : fs.length < K := by
          by_contra hnot
          have hge : (K : ℝ) ≤ fs.length := by exact_mod_cast le_of_not_gt hnot
          have : (K : ℝ) * Efun y0 ≤ (fs.length : ℝ) * Efun y0 :=
            mul_le_mul_of_nonneg_right hge hεpos.le
          linarith
        omega
      let Fprev := (hfinA x hx).toFinset
      have h1 := List.finite_length_le (α := ↥Fprev) K
      have hmap := h1.image (List.map (Subtype.val : ↥Fprev → G))
      refine hmap.subset ?_
      rintro fs ⟨hvalid, rfl⟩
      have hmem : ∀ y ∈ fs, y ∈ Fprev := by
        intro y hy
        refine (Set.Finite.mem_toFinset _).mpr ⟨(hvalid y hy).1, ?_⟩
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy
        refine ⟨(l1 ++ l2).sum, hsumA _ fun z hz => ?_, ?_⟩
        · rcases List.mem_append.mp hz with hz | hz
          · exact (hvalid z (List.mem_append_left _ hz)).1
          · exact (hvalid z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))).1
        · rw [List.sum_append, List.sum_append, List.sum_cons, add_left_comm]
      refine ⟨fs.attach.map fun y => ⟨y.1, hmem y.1 y.2⟩, ?_, ?_⟩
      · show (fs.attach.map _).length ≤ K
        rw [List.length_map, List.length_attach]
        exact hlen fs hvalid rfl
      · rw [List.map_map]
        exact List.attach_map_subtype_val fs
  -- Maximum of B0 over the finite decompositions of x in A.
  let splitFinset (x : G) (hx : x ∈ A) : Finset (List G) :=
    (hdecompFinite x hx).toFinset
  let B : G → ℕ := fun x =>
    if hx : x ∈ A then
      (splitFinset x hx).sup (fun fs => (fs.map B0).sum)
    else 0
  have hsplit_nonempty : ∀ x (hx : x ∈ A), (splitFinset x hx).Nonempty := by
    intro x hx
    by_cases hx0 : x = 0
    · refine ⟨[], ?_⟩
      refine (Set.Finite.mem_toFinset _).mpr ?_
      simp [hx0]
    · refine ⟨[x], ?_⟩
      refine (Set.Finite.mem_toFinset _).mpr ?_
      constructor
      · intro y hy
        rw [List.mem_singleton] at hy
        subst hy
        exact ⟨hx, hx0⟩
      · simp
  have hB_eq : ∀ x (hx : x ∈ A),
      B x = (splitFinset x hx).sup (fun fs => (fs.map B0).sum) := by
    intro x hx
    simp [B, hx]
  have hB_bounds : ∀ x (hx : x ∈ A),
      B0 x ≤ B x ∧
      ∀ fs ∈ splitFinset x hx, (fs.map B0).sum ≤ B x := by
    intro x hx
    constructor
    · by_cases hx0 : x = 0
      · rw [hx0, hB0_zero]
        exact Nat.zero_le _
      · have hmem : [x] ∈ splitFinset x hx := by
          refine (Set.Finite.mem_toFinset _).mpr ?_
          constructor
          · intro y hy
            rw [List.mem_singleton] at hy
            subst hy
            exact ⟨hx, hx0⟩
          · simp
        have := Finset.le_sup (f := fun fs : List G => (fs.map B0).sum) hmem
        simpa [hB_eq x hx] using this
    · intro fs hfs
      have := Finset.le_sup (f := fun fs : List G => (fs.map B0).sum) hfs
      simpa [hB_eq x hx] using this
  have hB_Z : ∀ l m, (l, m) ∈ A → B (l, m) ≥ B0 (l, m) := fun l m hx =>
    (hB_bounds (l, m) hx).1
  have hB_super : ∀ x ∈ A, ∀ y ∈ A, B (x + y) ≥ B x + B y := by
    intro x hx y hy
    have hxy : x + y ∈ A := A.add_mem hx hy
    obtain ⟨fsx, hfsx, hfsx_eq⟩ :=
      Finset.exists_mem_eq_sup (splitFinset x hx) (hsplit_nonempty x hx)
        (fun fs => (fs.map B0).sum)
    obtain ⟨fsy, hfsy, hfsy_eq⟩ :=
      Finset.exists_mem_eq_sup (splitFinset y hy) (hsplit_nonempty y hy)
        (fun fs => (fs.map B0).sum)
    have hfsx_valid : (∀ z ∈ fsx, z ∈ A ∧ z ≠ 0) ∧ fsx.sum = x :=
      (Set.Finite.mem_toFinset _).mp hfsx
    have hfsy_valid : (∀ z ∈ fsy, z ∈ A ∧ z ≠ 0) ∧ fsy.sum = y :=
      (Set.Finite.mem_toFinset _).mp hfsy
    have hcat_valid : (∀ z ∈ fsx ++ fsy, z ∈ A ∧ z ≠ 0) ∧
        (fsx ++ fsy).sum = x + y := by
      constructor
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hfsx_valid.1 z hz
        · exact hfsy_valid.1 z hz
      · rw [List.sum_append, hfsx_valid.2, hfsy_valid.2]
    have hcat_mem : fsx ++ fsy ∈ splitFinset (x + y) hxy :=
      (Set.Finite.mem_toFinset _).mpr hcat_valid
    have hle := (hB_bounds (x + y) hxy).2 (fsx ++ fsy) hcat_mem
    have hsum : ((fsx ++ fsy).map B0).sum = (fsx.map B0).sum + (fsy.map B0).sum := by
      rw [List.map_append, List.sum_append]
    rw [hB_eq x hx, hB_eq y hy, hfsx_eq, hfsy_eq]
    omega
  let bound : Λ → M → ℕ := fun l m => B (l, m)
  have hbound00 : bound 0 0 = 0 := by
    change B ((0 : Λ), (0 : M)) = 0
    have h0A : ((0 : Λ), (0 : M)) ∈ A := by
      change (0 : Λ) ∈ QW
      exact QW.zero_mem
    have hBeq : B ((0 : Λ), (0 : M)) =
        (splitFinset ((0 : Λ), (0 : M)) h0A).sup (fun fs => (fs.map B0).sum) :=
      hB_eq _ h0A
    have hzero_eq : B ((0 : Λ), (0 : M)) = 0 := by
      rw [hBeq]
      apply le_antisymm
      · apply Finset.sup_le
        intro fs hfs
        have hvalid := ((Set.Finite.mem_toFinset _).mp hfs).1
        have hsum0 := ((Set.Finite.mem_toFinset _).mp hfs).2
        cases fs with
        | nil => simp
        | cons y tl =>
          have hy : y ∈ A ∧ y ≠ 0 := hvalid y List.mem_cons_self
          have hsumlist : ∀ l : List G, (∀ z ∈ l, z ∈ A) → l.sum ∈ A := by
            intro l hl'
            induction l with
            | nil => exact A.zero_mem
            | cons z zs ih =>
              rw [List.sum_cons]
              exact A.add_mem (hl' z List.mem_cons_self)
                (ih fun w hw => hl' w (List.mem_cons_of_mem _ hw))
          have hrestA : tl.sum ∈ A := hsumlist tl fun z hz =>
            (hvalid z (List.mem_cons_of_mem _ hz)).1
          have hpos : 0 < Efun y := hEfun_pos y hy.1 hy.2
          have hnonneg : 0 ≤ Efun tl.sum := by
            by_cases h0 : tl.sum = 0
            · simp [h0, hEfun_zero]
            · exact (hEfun_pos tl.sum hrestA h0).le
          have hEeq : Efun (y :: tl).sum = Efun y + Efun tl.sum :=
            hEfun_add hy.1 hrestA
          have hsumzero : (y :: tl).sum = 0 := hsum0
          have hzero : Efun ((y::tl).sum) = 0 := by rw [hsumzero, hEfun_zero]
          linarith
      · exact Nat.zero_le _
    exact hzero_eq
  refine fun j => ⟨bound, hbound00, ?_, ?_, ?_, ?_⟩
  · -- superadditivity on the effective monoid
    intro l hl l' hl' m m'
    have hx : (l, m) ∈ A := hl
    have hy : (l', m') ∈ A := hl'
    have hs := hB_super (l, m) hx (l', m') hy
    change B ((l + l'), (m + m')) ≥ B (l, m) + B (l', m') at hs
    exact hs
  · -- decay below the bound
    intro l m k hk
    by_cases hlQW : l ∈ QW
    · have hx : (l, m) ∈ A := hlQW
      by_cases hx0 : (l, m) = 0
      · have hl0 : l = 0 := congrArg Prod.fst hx0
        have hm0 : m = 0 := congrArg Prod.snd hx0
        subst hl0
        subst hm0
        have hk0 : k < 0 := by
          have hb : bound (0 : Λ) 0 = 0 := hbound00
          rw [hb] at hk
          simpa using hk
        have hle : k ≤ 0 := le_of_lt hk0
        have hne : k ≠ 0 := by omega
        have hif : (if ((0 : Λ), k) = ((0 : Λ), (0 : ℤ)) ∧
            (0 : M) = 0 then masterCenterBranchShift X I r hr codimension j else 0) =
            if k = 0 then masterCenterBranchShift X I r hr codimension j else 0 := by
          by_cases hk0' : k = 0
          · simp [hk0']
          · simp [hk0']
        refine ⟨?_, ?_⟩
        · have hp := D.primary_initial j k hle
          rw [hif, hp, ite_eq_right hne, sub_self]
        · have hr := D.regular_initial j k hle
          rw [hr, ite_eq_right hne]
      · have hlowP := (hB0_deg l m hx0).1
        have hlowR := (hB0_deg l m hx0).2
        have hBge : (B (l, m) : ℤ) ≥ (B0 (l, m) : ℤ) := by
          exact_mod_cast (hB_bounds (l, m) hx).1
        have hk2P : 2 * k < latdeg l + bulkdeg m - 2 := by
          change k < -(B (l, m) : ℤ) at hk
          omega
        have hk2R : 2 * k < latdeg l + bulkdeg m := by omega
        have hcond : ¬ (((l, k) = ((0 : Λ), (0 : ℤ))) ∧ m = 0) := by
          intro hc
          apply hx0
          have hl0 : l = 0 := congrArg (fun z : Λ × ℤ => z.1) hc.1
          have hlm : (l, m) = ((0 : Λ), (0 : M)) := Prod.ext hl0 hc.2
          simpa using hlm
        refine ⟨?_, ?_⟩
        · have hzeroP : (D.factors j).primary (l, k) m = 0 := by
            apply DirectSum.ext
            intro n
            by_contra hn
            have hdeg := (D.factors j).primary_degree (l, k) m n hn
            have hdeg' : (n : ℤ) + (latdeg l - 2 * k) + bulkdeg m = 2 := by
              simpa only [latdeg, bulkdeg, bulkWeight] using hdeg
            have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
            omega
          rw [ite_eq_right hcond, sub_zero, hzeroP]
        · have hzeroR : (D.factors j).regular (l, k) m = 0 := by
            apply Polynomial.ext
            intro z
            apply DirectSum.ext
            intro n
            by_contra hn
            have hdeg := (D.factors j).regular_degree (l, k) m z n hn
            have hdeg' : (n : ℤ) + 2 * (z : ℤ) + (latdeg l - 2 * k) + bulkdeg m = 0 := by
              simpa only [latdeg, bulkdeg, bulkWeight] using hdeg
            have hn0 : (0 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.zero_le n
            have hz0 : (0 : ℤ) ≤ (z : ℤ) := by exact_mod_cast Nat.zero_le z
            omega
          exact hzeroR
    · have hsupp := (D.factors j).support (l, k) m
      have hc : ((l, k) : Λ × ℤ) ∉ ((lat.2.1.1 : Set Λ) ×ˢ (Set.univ : Set ℤ)) := by
        intro hd
        exact hlQW hd.1
      obtain ⟨hp0, hr0⟩ := hsupp (Or.inl hc)
      have hlne : l ≠ 0 := by
        intro hl
        apply hlQW
        rw [hl]
        exact QW.zero_mem
      have hcond : ¬ (((l, k) = ((0 : Λ), (0 : ℤ))) ∧ m = 0) := by
        intro hc2
        exact hlne (congrArg Prod.fst hc2.1)
      refine ⟨?_, ?_⟩
      · rw [ite_eq_right hcond, sub_zero, hp0]
      · exact hr0
  · -- the determinant degree bound at carrier classes
    intro d
    have hlQW : (ex.2.2 d).1 ∈ QW :=
      (masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.2 d
    by_cases hl0 : (ex.2.2 d).1 = 0
    · have hzero := masterFourierNovikovExponents_center_eq_zero X I r hr codimension g
      have hd0 : d = 0 := hzero.2 d hl0
      subst d
      rw [hzero.1]
      have hb : bound (0 : Λ) 0 = 0 := hbound00
      simp [hb]
    · have hx : ((ex.2.2 d).1, (0 : M)) ∈ A := hlQW
      have hne : ((ex.2.2 d).1, (0 : M)) ≠ 0 := by
        intro h
        exact hl0 (congrArg Prod.fst h)
      have hBge : (B ((ex.2.2 d).1, (0 : M)) : ℤ) ≥
          (B0 ((ex.2.2 d).1, (0 : M)) : ℤ) := by
        exact_mod_cast (hB_bounds ((ex.2.2 d).1, (0 : M)) hx).1
      have hB0eq : B0 ((ex.2.2 d).1, (0 : M)) =
          Int.toNat (2 - latdeg (ex.2.2 d).1 - bulkdeg 0) +
          Int.toNat (-(latdeg (ex.2.2 d).1 + bulkdeg 0)) + 2 +
          rhoNeed (ex.2.2 d).1 := by
        simp [B0, hne]
      have hrho_need : rhoNeed (ex.2.2 d).1 =
          (hfib (ex.2.2 d).1).toFinset.sup
            (fun d' => Int.toNat (-(ex.2.2 d').2)) := by
        have hex : ∃ d' : DZ, (ex.2.2 d').1 = (ex.2.2 d).1 := ⟨d, rfl⟩
        simp only [rhoNeed, dif_pos hex]
      have hmem : d ∈ (hfib (ex.2.2 d).1).toFinset :=
        (Set.Finite.mem_toFinset _).mpr rfl
      have hsup : Int.toNat (-(ex.2.2 d).2) ≤
          (hfib (ex.2.2 d).1).toFinset.sup
            (fun d' => Int.toNat (-(ex.2.2 d').2)) :=
        Finset.le_sup (f := fun d' : DZ => Int.toNat (-(ex.2.2 d').2)) hmem
      have hto : (-(ex.2.2 d).2 : ℤ) ≤ (Int.toNat (-(ex.2.2 d).2) : ℤ) := by
        rw [Int.toNat_eq_max]
        exact le_max_left _ _
      have hsupZ : (Int.toNat (-(ex.2.2 d).2) : ℤ) ≤ (rhoNeed (ex.2.2 d).1 : ℤ) := by
        rw [hrho_need]
        exact_mod_cast hsup
      have hB0ge : (B0 ((ex.2.2 d).1, (0 : M)) : ℤ) ≥ (rhoNeed (ex.2.2 d).1 : ℤ) := by
        rw [hB0eq]
        push_cast
        omega
      change -(bound ((ex.2.2 d).1) 0 : ℤ) ≤ (ex.2.2 d).2
      have hbound_eq : (bound ((ex.2.2 d).1) 0 : ℤ) =
          (B ((ex.2.2 d).1, (0 : M)) : ℤ) := rfl
      rw [hbound_eq]
      omega
  · -- origin vanishing at nonpositive powers
    intro k hk
    refine ⟨?_, ?_⟩
    · have hp := D.primary_initial j k hk
      rw [hp]
      simp [Prod.mk.injEq]
    · exact D.regular_initial j k hk

end HodgeAtoms
