module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.blowup_rho
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.lex_min
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.mem_cones
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_images.cone_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.restricted_ample_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import Mathlib.Algebra.Order.Monoid.Prod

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

/-- The base component of the Novikov exponent of the centre vanishes only at the zero class, and the
zero class has exponent zero. -/
@[blueprint "master_fourier_center_exponent_ne_zero"]
theorem masterFourierCenterExponent_ne_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    :
    (∀ d, d ≠ 0 → ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 ≠ 0) ∧
      (masterFourierNovikovExponents X I r hr codimension g).2.2 0 = 0 := by
  let data := masterCenterNormalData X I r hr codimension
  let incl : data.1.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
  haveI : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
  have commutes : incl ≫ X.structureMap = data.1.structureMap := by
    rw [Category.assoc]
    exact Over.w data.2.1.hom
  have hfst : ∀ d, ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 =
      ((numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ)) :=
    fun d => masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d
  refine ⟨fun d hd h0 => ?_, ?_⟩
  · obtain ⟨A, hA⟩ := @projectiveHasAmpleInvertibleSheaf ℂ _ X.scheme ⟨X.structureMap⟩
      (smoothProjectiveComplexVariety_isGrothendieckProjective X)
    obtain ⟨hA', hen⟩ := restrictedAmpleProjectionFormula incl commutes A hA
    have hpos := positiveEnergyOnEffectiveNumericalClasses data.1 _
      (smoothProjectiveComplexVariety_isGrothendieckProjective data.1) hA' d hd
    have hpush : numericalInclusionPushforward incl commutes d = 0 :=
      Subtype.ext (congrArg Prod.fst ((hfst d).symm.trans h0))
    rw [hen d, hpush, map_zero] at hpos
    exact lt_irrefl _ hpos
  · refine Prod.ext ((hfst 0).trans ?_)
      ((masterFourierNovikovExponents_center_snd X I r hr codimension g 0).trans (map_zero _))
    rw [map_zero]
    rfl

/-- A solution value on a branch of the centre which vanishes outside the curve classes and on
repeated odd variables, and whose second index is bounded below, is zero as soon as its coefficients
are zero. -/
@[blueprint "master_fourier_center_value_eq_zero"]
theorem masterFourierCenterValue_eq_zero (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) (θ : (Fin N ×ₗ ℕ) → ℤ)
    (P : MasterFourierParameterSpace X I r hr codimension g θ) (a : Fin (r - 1))
    (hP : ∀ k : ℤ, k ≤ 0 → (P.center a).primary (0, k) 0 = 0)
    (character : effectiveNumericalCurveClasses
      (masterCenterNormalData X I r hr codimension).1.structureMap → ℂ) (hchar : character 0 = 1)
    (u : ((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) → ((Fin N ×ₗ ℕ) →₀ ℕ) →
      Polynomial (OrdinaryCohomologyRing
        (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hvan : ∀ l m, (l.1 ∉ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 ∨
      ∃ j, Odd (θ j) ∧ 1 < m j) → u l m = 0)
    (hlow : ∀ l m, ∃ low : ℤ, ∀ k < low, u (l, k) m = 0)
    (h : OrdinaryFourierSolutionValue (masterCenterNormalData X I r hr codimension).1 θ
      (masterFourierNovikovExponents X I r hr codimension g).2.2 character
      (P.center a).primary u (fun _ _ _ => 0)) : u = fun _ _ => 0 := by
  obtain ⟨ρ, -, hρpos, hρnn, hρfin⟩ := blowup_exists_rho X I r hr codimension g ω N
  have hsub : ∀ l, l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2 := fun l hl => by
    rw [fourierInputCt_eq]
    exact AddSubmonoid.mem_sup_left (AddSubmonoid.mem_sup_left hl)
  obtain ⟨Mb, bb, deghb, hdeghb⟩ := exists_homogeneousBasis_ordinaryCohomologyRing
    (masterCenterNormalData X I r hr codimension).1
  -- order by the energy first, then by the second index
  let ρ' : (((N₁[X.over] × (Fin 3 → ℤ)) × ℤ) × ((Fin N ×ₗ ℕ) →₀ ℕ)) →+ (ℝ ×ₗ ℤ) :=
    { toFun := fun p => toLex (ρ (p.1.1, p.2), p.1.2)
      map_zero' := by
        change toLex (ρ 0, (0 : ℤ)) = 0
        rw [map_zero]
        rfl
      map_add' := fun p q => by
        change toLex (ρ ((p.1.1, p.2) + (q.1.1, q.2)), p.1.2 + q.1.2) = _
        rw [map_add]
        rfl }
  have hlt : ∀ (x : ℝ) (k : ℤ), 0 < x ∨ (x = 0 ∧ 0 < k) → (0 : ℝ ×ₗ ℤ) < toLex (x, k) := by
    intro x k hx
    refine Prod.Lex.toLex_lt_toLex.mpr ?_
    rcases hx with hx | ⟨hx, hk⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hx.symm, hk⟩
  have hex := masterFourierCenterExponent_ne_zero X I r hr codimension g
  refine ordinaryFourierSolutionValue_eq_zero_of_order_maximal _ ρ' θ _ hex.2
    (fun d hd => hlt _ _ (Or.inl (hρpos _ 0 (hsub _
      ((masterFourierNovikovExponents_mem_cones X I r hr codimension g).2.2 d))
      (Or.inl (hex.1 d hd))))) character hchar
    Mb bb deghb hdeghb (P.center a).primary ?_ u (fun l m hj => hvan l m (Or.inr hj)) ?_ h
  · rintro ⟨l, k⟩ m hτ
    refine Or.inr (hlt _ _ ?_)
    have hl : l ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 := by
      by_contra hl
      exact hτ ((P.center a).support (l, k) m (Or.inl fun h => hl h.1)).1
    by_cases hz : l = 0 ∧ m = 0
    · refine Or.inr ⟨?_, ?_⟩
      · change ρ (l, m) = 0
        rw [hz.1, hz.2]
        exact map_zero ρ
      · by_contra hk
        exact hτ (by rw [hz.1, hz.2]; exact hP k (not_lt.mp hk))
    · exact Or.inl (hρpos l m (hsub l hl) (not_and_or.mp hz))
  · intro l m hlm
    exact exists_lexMin_supportIndex (fun p => ρ p)
      {p | p.1 ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.2.2} hρfin u
      (fun l m hne => hsub _ (by_contra fun hl => hne (hvan l m (Or.inl hl)))) hlow l m hlm

end HodgeAtoms
