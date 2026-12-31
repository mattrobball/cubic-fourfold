module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.numerical_classes_torsion_free

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- An effective curve class of a closed subvariety whose push-forward vanishes is zero. -/
private theorem numericalInclusionPushforward_eq_zero
    {Z Y : SmoothProjectiveComplexVariety} (i : Z.scheme ⟶ Y.scheme) [IsClosedImmersion i]
    (hi : i ≫ Y.structureMap = Z.structureMap) (d : effectiveNumericalCurveClasses Z.structureMap)
    (h : numericalInclusionPushforward i hi d = 0) : d = 0 := by
  by_contra hd
  have := numericalCurveClasses_torsionFree Z
  have hinj : Function.Injective fun n : ℕ => n • d := by
    intro a b hab
    have h1 : a • d.val = b • d.val := congrArg Subtype.val hab
    have h2 : d.val ≠ 0 := fun h0 => hd (Subtype.ext h0)
    by_contra hne
    apply h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h3 : (b - a) • d.val = 0 := by rw [sub_nsmul _ hlt.le, h1, add_neg_cancel]
      exact ((AddCommute.all d.val 0).nsmul_right_inj (by omega : b - a ≠ 0)).mp
        (h3.trans (nsmul_zero _).symm)
    · have h3 : (a - b) • d.val = 0 := by rw [sub_nsmul _ hlt.le, h1, add_neg_cancel]
      exact ((AddCommute.all d.val 0).nsmul_right_inj (by omega : a - b ≠ 0)).mp
        (h3.trans (nsmul_zero _).symm)
  refine Set.infinite_of_injective_forall_mem hinj (fun n => ?_) (finitePushforwardFibers i hi 0)
  change numericalInclusionPushforward i hi (n • d) = 0
  rw [map_nsmul, h, nsmul_zero]

/-- The center Novikov exponent of the class zero is zero, and an effective curve class of the
center whose exponent has first coordinate zero is zero. -/
@[blueprint "master_fourier_novikov_exponents_center_eq_zero"]
theorem masterFourierNovikovExponents_center_eq_zero
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let ex := masterFourierNovikovExponents X I r hr codimension g
    ex.2.2 0 = 0 ∧ ∀ d, (ex.2.2 d).1 = 0 → d = 0 := by
  intro ex
  refine ⟨?_, fun d hd => ?_⟩
  · have h := masterFourierNovikovExponents_center_add X I r hr codimension g 0 0
    rw [add_zero] at h
    exact left_eq_add.mp h
  · have h := (masterFourierNovikovExponents_center_fst_apply X I r hr codimension g d).symm.trans hd
    have : IsClosedImmersion ((masterCenterNormalData X I r hr codimension).2.1.hom.left ≫
        I.subschemeι) := inferInstance
    exact numericalInclusionPushforward_eq_zero _ _ d (Subtype.ext (congrArg Prod.fst h))

end HodgeAtoms
