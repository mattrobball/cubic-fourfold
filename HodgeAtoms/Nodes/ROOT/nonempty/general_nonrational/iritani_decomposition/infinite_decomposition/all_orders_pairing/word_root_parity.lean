module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison
public import HodgeAtoms.Nodes.«def».iritani.laurent_fourier_comparison.api
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.basis.api
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.input_data.api
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.chamber_scalar.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_basis.action_add
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_equiv.basis_lifts
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
public import Mathlib.Data.Fin.VecNotation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.fourier_root_parity
public import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing
public import HodgeAtoms.Nodes.«def».iritani.z_poincare_pairing.api
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.master_blowup_curves

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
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


theorem zeroShiftWordParity (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (h : DegenerationHyperplaneClasses g) (N : ℕ) :
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : MulAction ℂˣ (ComplexPoint (W[X.over,I])) :=
    EquivariantLoop.masterTorusAction X I g
  letI : ContinuousSMul ℂˣ (ComplexPoint (W[X.over,I])) :=
    EquivariantLoop.masterTorusAction_continuousSMul X I g
  let F := ComplexPoint W[X.over,I]
  let A := Polynomial ℂ
  let H := BorelCohomologyRing F ℂ
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let J := Fin N ×ₗ ℕ
  let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let Ct := lat.2.1.2.2
  let wt := lat.1.2.2.2
  let Xt := smoothCenterBlowupVariety X I r hr codimension
  let Z := (masterCenterNormalData X I r hr codimension).1
  let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
  let laurent (l : Λ × ℤ) := l.1 ∈ QW
  let chamberDegree (l : Λ × ℤ) := wt l.1
  let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let sub := blowupSubstitutionCoordinates N₁[X.over] s
  let la (l : Λ × ℤ) : Λ × ℤ := (sub.1 l.1, sub.2 l.1)
  let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
  let HZ := OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ
  let Ht := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
  let E := Λ × ℤ
  let M := J →₀ ℕ
  let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let R0 := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
  let pos := D → M → ((Fin N × ℕ) →₀ A)
  let y : L := ⟨(0, ![0, 1, 0]), rfl⟩
  let Sgen : Λ := (0, ![0, 0, 1])
  let qgen : Λ := (0, ![0, 1, -1])
  let stride : ℤ := (s : ℤ) / ((r : ℤ) - 1)
  let ampPower : ℤ := ((r : ℤ) * (s : ℤ)) / (2 * ((r : ℤ) - 1))
  ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
    b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
    ∀ P : MasterFourierParameterSpace X I r hr codimension g (bulk degree),
    GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
    let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
    let embed (w : ℤ) : (G.1 w) →ₗ[ℂ]
        (TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)).lim :=
      TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
    ∀ maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree (bulk degree)) r,
      CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
      Odd r →
      ∀ (w : ℤ) (p : pos) (R : R0),
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
        ∀ (hv : masterShiftedFourierWord X I r hr codimension g ω 0 0 R ∈ G.1 w),
          (∀ (x : Λ × ℤ) (m : M), Odd x.2 →
            (maps.base w (embed w ⟨masterShiftedFourierWord X I r hr codimension g ω 0 0 R, hv⟩)).val x m = 0) ∧
          (∀ (j : Fin (r - 1)) (x : Λ × ℤ) (m : M), Even x.2 →
            (maps.center j w (embed w ⟨masterShiftedFourierWord X I r hr codimension g ω 0 0 R, hv⟩)).val x m = 0) := by
  intro F A H J bulk Λ lat QW Ct wt Xt Z chamber laurent chamberDegree lauDegree s sub la
    HX HZ Ht E M L D R0 pos y Sgen qgen stride ampPower
    b one degree hb hone P hP G embed maps hC hr_odd w p R hIn hv
  classical

  have hnotEvenR : ¬ Even (r : ℤ) := by
    rcases hr_odd with ⟨k, hk⟩
    rintro ⟨t', ht'⟩
    omega
  have hsZ : ((s : ℕ) : ℤ) = 2 * ((r : ℤ) - 1) := by
    dsimp only [s]
    rw [ramificationIndex_natCast, if_neg hnotEvenR]
  have hsEven : Even ((s : ℕ) : ℤ) := by
    rw [hsZ]
    exact ⟨(r : ℤ) - 1, by ring⟩
  have hstrideOdd : ∀ (kroot : ℤ), Odd (2 * kroot + (r : ℤ)) := by
    intro kroot
    rcases hr_odd with ⟨k, hk⟩
    exact ⟨kroot + (k : ℤ), by
      rw [show (r : ℤ) = 2 * (k : ℤ) + 1 by exact_mod_cast hk]; ring⟩
  have hr1ne : (r : ℤ) - 1 ≠ 0 := by
    have h2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    omega
  have hstrideVal : (s : ℤ) / ((r : ℤ) - 1) = 2 := by
    rw [hsZ]
    exact Int.mul_ediv_cancel 2 hr1ne
  have hampVal : ((r : ℤ) * (s : ℤ)) / (2 * ((r : ℤ) - 1)) = (r : ℤ) := by
    rw [hsZ]
    exact Int.mul_ediv_cancel (r : ℤ) (mul_ne_zero (by norm_num) hr1ne)
  have hdata := completedFourierProjections_input_data X I r hr codimension g ω h N b degree P maps hC
    w p R hIn
  obtain ⟨_, _, bx, bt, cz, vx, vt, uz, _, _, _, _, _, _, _, hRe⟩ := hdata
  obtain ⟨hvmem, hT0, hBbase, hZcenter⟩ := hRe 0 0
  let δ : Λ := (0 : ℕ) • Sgen + (0 : ℕ) • qgen
  let total : ℤ := w + wt δ
  have hδ0 : δ = 0 := by
    dsimp only [δ]
    rw [zero_nsmul, zero_nsmul, add_zero]
  have htotal : total = w := by
    dsimp only [total]
    rw [hδ0, map_zero, add_zero]
  have hy0 : ((0 : ℕ) • y : L) = 0 := zero_nsmul y
  have hi0 : ((0 : ℤ) - (0 : ℕ) : ℤ) = 0 := by norm_num
  let Ws := masterShiftedFourierWord X I r hr codimension g ω
      ((0 : ℕ) • y) ((0 : ℤ) - (0 : ℕ)) R
  let W0 := masterShiftedFourierWord X I r hr codimension g ω 0 0 R
  have hword_eq : Ws = W0 := by
    dsimp only [Ws, W0]
    rw [hy0, hi0]
  let tower (z : ℤ) := TauCeti.ModuleTower.quotients (R := ℂ)
    (M := G.1 z) (G.2.1 z) (G.2.2 z)
  have hsubval : ∀ {a b : ℤ} (h : a = b) (x : G.1 a),
      (h ▸ x : G.1 b).val = x.val := by
    intro a b h x
    cases h
    rfl
  have hembed_cast : ∀ {a b : ℤ} (h : a = b) (x : G.1 a),
      (h ▸ embed a x : (tower b).lim) = embed b (h ▸ x) := by
    intro a b h x
    cases h
    rfl
  have hbase_val_cast : ∀ {a b : ℤ} (h : a = b) (x : (tower a).lim),
      (maps.base b (h ▸ x)).val = (maps.base a x).val := by
    intro a b h x
    cases h
    rfl
  have hcenter_val_cast : ∀ {a b : ℤ} (h : a = b) (j : Fin (r - 1))
      (x : (tower a).lim),
      (maps.center j b (h ▸ x)).val = (maps.center j a x).val := by
    intro a b h j x
    cases h
    rfl
  let xvec : G.1 total := ⟨Ws, hvmem⟩
  have hvec_cast : (htotal ▸ xvec : G.1 w) = ⟨W0, hv⟩ := by
    apply Subtype.ext
    exact (hsubval htotal xvec).trans hword_eq
  have hB_eq : (maps.base w (embed w ⟨W0, hv⟩)).val =
      (maps.base total (embed total xvec)).val := by
    have h1 : (maps.base w (embed w ⟨W0, hv⟩)).val =
        (maps.base w (embed w (htotal ▸ xvec))).val :=
      congrArg (fun z : G.1 w => (maps.base w (embed w z)).val) hvec_cast.symm
    have h2 : (maps.base w (embed w (htotal ▸ xvec))).val =
        (maps.base w (htotal ▸ embed total xvec)).val :=
      congrArg (fun z : (tower w).lim => (maps.base w z).val)
        (hembed_cast htotal xvec).symm
    exact h1.trans (h2.trans (hbase_val_cast htotal (embed total xvec)))
  have hZ_eq : ∀ (j : Fin (r - 1)),
      (maps.center j w (embed w ⟨W0, hv⟩)).val =
      (maps.center j total (embed total xvec)).val := by
    intro j
    have h1 : (maps.center j w (embed w ⟨W0, hv⟩)).val =
        (maps.center j w (embed w (htotal ▸ xvec))).val :=
      congrArg (fun z : G.1 w => (maps.center j w (embed w z)).val) hvec_cast.symm
    have h2 : (maps.center j w (embed w (htotal ▸ xvec))).val =
        (maps.center j w (htotal ▸ embed total xvec)).val :=
      congrArg (fun z : (tower w).lim => (maps.center j w z).val)
        (hembed_cast htotal xvec).symm
    exact h1.trans (h2.trans (hcenter_val_cast htotal j (embed total xvec)))
  constructor
  · intro x m hxodd
    rw [hB_eq]
    refine fourierCoefficientReindex_zero_of_even_root (D := Λ) (A := Λ) (M := M)
      (N := Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
      _ _ _ ?_ hBbase x m hxodd
    intro d
    dsimp only
    have hsubd : sub.2 (d + δ) = ((s : ℕ) : ℤ) * (d + δ).2 2 := by
      rw [blowupSubstitution_snd_apply]
    rw [hsubd]
    rcases hsEven with ⟨a, ha⟩
    exact ⟨a * (d + δ).2 2, by rw [ha]; ring⟩
  · intro j x m hxeven
    rw [hZ_eq j]
    refine fourierCoefficientReindex_zero_of_odd_root (D := Λ × ℤ) (A := Λ)
      (M := M) (N := Polynomial (OrdinaryCohomologyRing (ComplexPoint Z.over) ℂ))
      _ _ _ ?_ (hZcenter j) x m hxeven
    intro d
    dsimp only
    rw [hstrideVal, hampVal]
    have hsubEven : Even (sub.2 δ) := by
      have hsubd : sub.2 δ = ((s : ℕ) : ℤ) * δ.2 2 := by
        rw [blowupSubstitution_snd_apply]
      rw [hsubd]
      rcases hsEven with ⟨a, ha⟩
      exact ⟨a * δ.2 2, by rw [ha]; ring⟩
    rcases hstrideOdd d.2 with ⟨q, hq⟩
    rcases hsubEven with ⟨e, he⟩
    exact ⟨q + e, by rw [hq, he]; ring⟩

end HodgeAtoms
