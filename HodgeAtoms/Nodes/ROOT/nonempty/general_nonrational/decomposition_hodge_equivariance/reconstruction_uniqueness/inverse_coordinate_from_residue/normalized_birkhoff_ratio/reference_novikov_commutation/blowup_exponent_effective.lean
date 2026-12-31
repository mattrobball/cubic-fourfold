module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.def.iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

/-- Two effective numerical curve classes on a smooth projective complex variety whose sum
in the numerical quotient group is zero are both zero. This is the pointedness of the
effective cone, applied through the ample energy of an ample divisor class. -/
theorem effectiveNumericalCurveClasses_pair_eq_zero (V : SmoothProjectiveComplexVariety)
    (ω : AmpleRealDivisorClass V.scheme)
    {x y : oneCycleGroup V.scheme ⧸
      (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme,
        (oneCyclePairing V.structureMap L).ker)}
    (hx : x ∈ effectiveNumericalCurveClasses V.structureMap)
    (hy : y ∈ effectiveNumericalCurveClasses V.structureMap) (h : x + y = 0) :
    x = 0 ∧ y = 0 := by
  have h' := effectiveNumericalCurveClasses_eq_zero_of_add_eq_zero V ω
    (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (Subtype.ext h)
  exact ⟨congrArg Subtype.val h'.1, congrArg Subtype.val h'.2⟩

/-- The first (base) component of the blowup Novikov exponent of an effective curve class
on the blowup is effective for the base variety. -/
theorem masterFourierNovikovExponents_blowup_fst_mem_effective
    (X : SmoothProjectiveComplexVariety) (I : X.over.left.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr hcodim).structureMap) :
    ((masterFourierNovikovExponents X I r hr hcodim g).2.1 d).1 ∈
      effectiveNumericalCurveClasses X.structureMap := by
  classical
  let : IsProper I.blowUpπ := by
    let _ := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let : IsProper (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  have h := masterFourierNovikovExponents_blowup_apply X I r hr hcodim g d
  rw [h]
  exact SourceMapInjective.properPushforward_mem_effective I.blowUpπ rfl d.property

end HodgeAtoms

namespace HodgeAtoms

/-- If a finite list of effective numerical curve classes sums to zero, each entry is
zero. Induction on the list from the pointedness of the effective cone. -/
theorem effectiveNumericalCurveClasses_list_sum_eq_zero (V : SmoothProjectiveComplexVariety)
    (ω : AmpleRealDivisorClass V.scheme)
    (l : List (effectiveNumericalCurveClasses V.structureMap))
    (h : (l.map Subtype.val).sum = 0) :
    ∀ x ∈ l, x = 0 := by
  revert h
  induction l with
  | nil => exact fun h x hx => absurd hx (by simp)
  | cons x xs ih =>
    intro h
    have hmem : (xs.map Subtype.val).sum
        ∈ effectiveNumericalCurveClasses V.structureMap :=
      AddSubmonoid.list_sum_mem _ (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        exact z.property)
    have hsum : x.val + (xs.map Subtype.val).sum = 0 := by
      simpa using h
    obtain ⟨hx0, hxs0⟩ := effectiveNumericalCurveClasses_pair_eq_zero V ω
      x.property hmem hsum
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact Subtype.ext hx0
    · exact ih hxs0 y hy'

end HodgeAtoms
