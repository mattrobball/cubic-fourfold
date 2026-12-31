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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.exponent_parity_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.exponent_parity_cast
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.word_root_parity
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

/-- Root-exponent parity of the completed center Fourier maps when `r` is odd:
every center image of a source limit point is supported in odd root exponents. -/
theorem centerRootParity (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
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
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  ∀ (b : Module.Basis (Fin N) (Polynomial ℂ)
        (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)) (one : Fin N) (degree : Fin N → ℕ),
    b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) →
    ∀ P : MasterFourierParameterSpace X I r hr codimension g ((fun (degree : Fin N → ℕ) (a : Fin N ×ₗ ℕ) => (2 : ℤ) - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) degree),
    GeometricFourierUnitFactorization X I r hr codimension g N b one degree P →
    ∀ maps : FourierProjectionMaps
        (masterFourierSourceFiltration X I r hr codimension g ω N b degree)
        (fourierTargetPositivePiece (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over)
          (N₁[X.over] × (Fin 3 → ℤ)) (Fin N ×ₗ ℕ) (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => l.1 ∈ ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2) ∧ l.2 = 0) (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2) l.1) ((fun (degree : Fin N → ℕ) (a : Fin N ×ₗ ℕ) => (2 : ℤ) - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) degree))
        (fourierTargetPositivePiece (ComplexPoint X.over)
          (N₁[X.over] × (Fin 3 → ℤ)) (Fin N ×ₗ ℕ) (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => l.1 ∈ ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)) (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2) l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)) ((fun (degree : Fin N → ℕ) (a : Fin N ×ₗ ℕ) => (2 : ℤ) - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) degree))
        (fourierTargetPositivePiece (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over)
          (N₁[X.over] × (Fin 3 → ℤ)) (Fin N ×ₗ ℕ) (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => l.1 ∈ ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1)) (fun l : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ => ((equivariantCurveLattice ℂ X.over I r hr codimension _ g).1.2.2.2) l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)) ((fun (degree : Fin N → ℕ) (a : Fin N ×ₗ ℕ) => (2 : ℤ) - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) degree)) r,
      CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
      Odd r →
      ∀ (j : Fin (r - 1)) (u : ℤ)
        (t : (TauCeti.ModuleTower.quotients (R := ℂ)
          (M := ((masterFourierSourceFiltration X I r hr codimension g ω N b degree)).1 u)
          (((masterFourierSourceFiltration X I r hr codimension g ω N b degree)).2.1 u)
          (((masterFourierSourceFiltration X I r hr codimension g ω N b degree)).2.2 u)).lim),
        ∀ (l : (N₁[X.over] × (Fin 3 → ℤ))) (k : ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ), (maps.center j u t).val (l, k) m ≠ 0 → Odd k := by
  intro b one degree hb hone P hP maps hC hr_odd j u t
  classical
  -- the statement's `letI` binders are not visible to typeclass search here, so
  -- re-introduce the instances this proof needs
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : MulAction ℂˣ (ComplexPoint (W[X.over,I])) :=
    EquivariantLoop.masterTorusAction X I g
  letI : ContinuousSMul ℂˣ (ComplexPoint (W[X.over,I])) :=
    EquivariantLoop.masterTorusAction_continuousSMul X I g
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ)
      (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  have fcs_cast_apply :
      ∀ {L' J' H' : Type} [AddCommMonoid L'] [LinearOrder J'] [Ring H'] [Algebra ℂ H']
        {theta : J' → ℤ} {c : L' → (J' →₀ ℕ) → Polynomial ℂ}
        {I' : Type} {Y : I' → Type} {a b : I'} (e : a = b)
        (f : ∀ w, Y w → L' → (J' →₀ ℕ) → Polynomial H')
        {v : L' → (J' →₀ ℕ) → Polynomial H'} {x : Y a},
        FourierChamberScalarAction theta c v (f a x) →
        FourierChamberScalarAction theta c v (f b (e ▸ x)) := by
    intro L' J' H' _ _ _ _ theta c I' Y a b e f v x hact
    rw [family_cast_apply f e x]
    exact hact
  obtain ⟨K, β, lifts, deg, hβhom, hkir⟩ :=
    masterFourierBlowupBasisLifts_exists_basis_lifts X I r hr codimension g h
  obtain ⟨bR, bv, hbR, hbMA⟩ :=
    completedFourierProjections_basis X I r hr codimension g ω h N b degree P maps hC
      K β lifts deg hβhom hkir
  obtain ⟨c, hc, hcuniq⟩ := hbMA u t
  obtain ⟨hcwt, value, hval, hTsum⟩ := hc
  choose cT cLa hrest using fun i =>
    completedFourierProjections_chamber_scalar X I r hr codimension g ω h N b degree P maps hC
      (u - deg i) (c i) (hcwt i)
  choose cvRaw hcvRest using fun i =>
    (hrest i).2.2 (deg i) (((fun w => TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.2 w)) (deg i)) (bv i))
  have hcvT := fun i => (hcvRest i).1
  have hcvC := fun (i) (j : Fin (r - 1)) => (hcvRest i).2.2 j
  have hidx : ∀ i, (u - deg i) + deg i = u := fun i => by omega
  have hcvT' := fun i =>
    fcs_cast_apply (hidx i)
      (fun w x => (maps.blowup w x).val)
      (hcvT i)
  have hcvC' := fun i =>
    fcs_cast_apply (hidx i)
      (fun w x => (maps.center j w x).val)
      (hcvC i j)
  have hval_eq : ∀ i, (maps.blowup u (hidx i ▸ cvRaw i)).val = value i := by
    intro i
    obtain ⟨scalar, hreiS, hactS⟩ := hval i
    have hceq : cT i = scalar :=
      fourierCoefficientReindex_unique (hrest i).1 hreiS
    rw [← hceq] at hactS
    exact fourierChamberScalarAction_unique (hcvT' i) hactS
  have hTval : (maps.blowup u t).val =
      ∑ i, (maps.blowup u (hidx i ▸ cvRaw i)).val := by
    rw [hTsum]
    exact Finset.sum_congr rfl fun i _ => (hval_eq i).symm
  have hsumval : (maps.blowup u (∑ i, (hidx i ▸ cvRaw i))).val =
      ∑ i, (maps.blowup u (hidx i ▸ cvRaw i)).val := by
    have h := congrArg Subtype.val
      (map_sum (maps.blowup u).toLinearMap (fun i => hidx i ▸ cvRaw i) Finset.univ)
    rw [Submodule.coe_sum] at h
    exact h
  have ht_eq : t = ∑ i, (hidx i ▸ cvRaw i) := by
    apply (maps.blowup u).injective
    apply Subtype.ext
    exact hTval.trans hsumval.symm
  -- parity of the ramification index
  have hnotEvenR : ¬ Even (r : ℤ) := by
    rcases hr_odd with ⟨k, hk⟩
    rintro ⟨t', ht'⟩
    omega
  have hsZ : (((ramificationIndex (r : ℤ) (by exact_mod_cast hr)) : ℕ) : ℤ) = 2 * ((r : ℤ) - 1) := by
    have h := ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
    rw [if_neg hnotEvenR] at h
    exact h
  have hsEven : Even (((ramificationIndex (r : ℤ) (by exact_mod_cast hr)) : ℕ) : ℤ) := by
    rw [hsZ]
    exact ⟨(r : ℤ) - 1, by ring⟩
  have hlaEven : ∀ (i : Fin K) (x : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ), Odd x.2 → cLa i x m = 0 := by
    intro i
    refine fourierCoefficientReindex_zero_of_even_root
      (fun l : (N₁[X.over] × (Fin 3 → ℤ)) => (((blowupSubstitutionCoordinates N₁[X.over] (ramificationIndex (r : ℤ) (by exact_mod_cast hr)))).1 l, ((blowupSubstitutionCoordinates N₁[X.over] (ramificationIndex (r : ℤ) (by exact_mod_cast hr)))).2 l)) (c i) (cLa i) ?_ (hrest i).2.1
    intro d
    have hsubd : ((blowupSubstitutionCoordinates N₁[X.over] (ramificationIndex (r : ℤ) (by exact_mod_cast hr)))).2 d = (((ramificationIndex (r : ℤ) (by exact_mod_cast hr)) : ℕ) : ℤ) * d.2 2 := by
      rw [blowupSubstitution_snd_apply]
    rw [hsubd]
    rcases hsEven with ⟨a, ha⟩
    exact ⟨a * d.2 2, by rw [ha]; ring⟩
  have hcenterWordEvenZero : ∀ (i : Fin K) (x : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
      Even x.2 →
        (maps.center j (deg i) (((fun w => TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.2 w)) (deg i)) (bv i))).val x m = 0 := by
    intro i x m hx
    obtain ⟨hpIn, hbv⟩ := hbR i
    have hv : masterShiftedFourierWord X I r hr codimension g ω 0 0 (bR i) ∈
        ((masterFourierSourceFiltration X I r hr codimension g ω N b degree)).1 (deg i) := by
      rw [← hbv]
      exact (bv i).2
    have hword := zeroShiftWordParity X I r hr codimension g ω h N
      b one degree hb hone P hP maps hC hr_odd (deg i)
      ((fun (i : Fin K) (d : effectiveNumericalCurveClasses (W[X.over,I]).hom)
          (m : (Fin N ×ₗ ℕ) →₀ ℕ) =>
          if d = 0 ∧ m = 0 then
            Finsupp.mapDomain (fun a : Fin N => (a, 0)) (b.repr (lifts i)) else 0) i)
      (bR i) hpIn hv
    have hbveq : (⟨masterShiftedFourierWord X I r hr codimension g ω 0 0 (bR i), hv⟩ :
        ((masterFourierSourceFiltration X I r hr codimension g ω N b degree)).1 (deg i)) = bv i := by
      apply Subtype.ext
      exact hbv.symm
    have hbase_eq :
        maps.center j (deg i) (((fun w => TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.2 w)) (deg i)) (bv i)) =
        maps.center j (deg i) (((fun w => TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.2 w)) (deg i))
          ⟨masterShiftedFourierWord X I r hr codimension g ω 0 0 (bR i), hv⟩) :=
      (congrArg
        (fun z => maps.center j (deg i) (((fun w => TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.2 w)) (deg i)) z)) hbveq).symm
    rw [hbase_eq]
    exact hword.2 j x m hx
  intro l k m hne
  have hsumB : (maps.center j u t).val (l, k) m =
      ∑ i, (maps.center j u (hidx i ▸ cvRaw i)).val (l, k) m := by
    rw [ht_eq]
    rw [map_sum]
    simp only [Submodule.coe_sum, Finset.sum_apply]
  have hne' : (∑ i : Fin K, (maps.center j u (hidx i ▸ cvRaw i)).val (l, k) m) ≠ 0 := by
    rw [← hsumB]
    exact hne
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin K)),
      ∀ (x : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (m' : (Fin N ×ₗ ℕ) →₀ ℕ),
        (fun (_x : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) (_m : (Fin N ×ₗ ℕ) →₀ ℕ) =>
          (maps.center j u (hidx i ▸ cvRaw i)).val _x _m) x m' ≠ 0 → Odd x.2 := by
    intro i _ x m' hx
    by_contra hOdd
    have hEven : Even x.2 := by
      rcases Int.even_or_odd x.2 with h' | h'
      · exact h'
      · exact absurd h' hOdd
    have hzero : (maps.center j u (hidx i ▸ cvRaw i)).val x m' = 0 :=
      fourierChamberScalarAction_zero_of_even_root
        ((fun (degree : Fin N → ℕ) (a : Fin N ×ₗ ℕ) => (2 : ℤ) - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)) degree)
        (cLa i)
        ((maps.center j (deg i) (((fun w => TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.1 w) ((masterFourierSourceFiltration X I r hr codimension g ω N b degree).2.2 w)) (deg i)) (bv i))).val)
        ((maps.center j u (hidx i ▸ cvRaw i)).val)
        (fun y mm hy => hlaEven i y mm hy)
        (fun y mm hy => hcenterWordEvenZero i y mm hy)
        (hcvC' i) x m' hEven
    exact hx hzero
  have hparity := finset_sum_support_parity (s := (Finset.univ : Finset (Fin K)))
    (f := fun i : Fin K => fun (x : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) => fun (m' : (Fin N ×ₗ ℕ) →₀ ℕ) =>
      (maps.center j u (hidx i ▸ cvRaw i)).val x m')
    (p := Odd) hterm
  have hne_sum : (∑ i ∈ (Finset.univ : Finset (Fin K)),
      fun (x : (N₁[X.over] × (Fin 3 → ℤ)) × ℤ) => fun (m' : (Fin N ×ₗ ℕ) →₀ ℕ) =>
        (maps.center j u (hidx i ▸ cvRaw i)).val x m') (l, k) m ≠ 0 := by
    simp only [Finset.sum_apply]
    exact hne'
  exact hparity (l, k) m hne_sum

end HodgeAtoms
