module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_rho
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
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

/-- A solution value on the blowup which vanishes outside the chamber and on repeated odd variables
is zero as soon as its coefficients are zero. -/
@[blueprint "master_fourier_blowup_value_eq_zero"]
theorem masterFourierBlowupValue_eq_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) (θ : (Fin N ×ₗ ℕ) → ℤ)
    (P : MasterFourierParameterSpace X I r hr codimension g θ)
    (u : (N₁[X.over] × (Fin 3 → ℤ)) → ((Fin N ×ₗ ℕ) →₀ ℕ) → Polynomial (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (hvan : ∀ l m, (l ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 ∨
      ∃ j, Odd (θ j) ∧ 1 < m j) → u l m = 0)
    (h : OrdinaryFourierSolutionValue (smoothCenterBlowupVariety X I r hr codimension) θ
      (masterFourierNovikovExponents X I r hr codimension g).2.1 (fun _ => 1) P.blowup.primary u
      (fun _ _ _ => 0)) : u = fun _ _ => 0 := by
  obtain ⟨ρ, hρexp, hρpos, -, hρfin⟩ := blowup_exists_rho X I r hr codimension g ω N
  obtain ⟨Mb, bb, deghb, hdeghb⟩ := exists_homogeneousBasis_ordinaryCohomologyRing
    (smoothCenterBlowupVariety X I r hr codimension)
  refine ordinaryFourierSolutionValue_eq_zero_of_order_maximal _ ρ θ _
    (blowupExponents_ne_zero X I r hr codimension g).2 hρexp (fun _ => 1) rfl
    Mb bb deghb hdeghb P.blowup.primary ?_ u (fun l m hj => hvan l m (Or.inr hj)) ?_ h
  · intro l m hτ
    by_cases hz : l = 0 ∧ m = 0
    · exact Or.inl hz
    · refine Or.inr (hρpos l m ?_ (not_and_or.mp hz))
      by_contra hl
      exact hτ (P.blowup.support l m (Or.inl hl)).1
  · intro l m hlm
    have hfin : {p : (N₁[X.over] × (Fin 3 → ℤ)) × ((Fin N ×ₗ ℕ) →₀ ℕ) |
        u p.1 p.2 ≠ 0 ∧ ρ p ≤ ρ (l, m)}.Finite := by
      refine (hρfin (ρ (l, m))).subset ?_
      rintro p ⟨hne, hle⟩
      exact ⟨by_contra fun hl => hne (hvan p.1 p.2 (Or.inl hl)), hle⟩
    obtain ⟨p, hp, hpmin⟩ := Set.exists_min_image _ ρ hfin ⟨(l, m), hlm, le_rfl⟩
    refine ⟨p.1, p.2, hp.1, fun l' m' h' => ?_⟩
    rcases le_total (ρ (l', m')) (ρ (l, m)) with hle | hle
    · exact hpmin (l', m') ⟨h', hle⟩
    · exact hp.2.trans hle

end HodgeAtoms
