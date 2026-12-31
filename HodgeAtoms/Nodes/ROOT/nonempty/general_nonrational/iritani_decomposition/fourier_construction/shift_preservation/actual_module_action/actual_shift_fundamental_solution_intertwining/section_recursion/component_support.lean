module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "κ[" q "]" =>
  (MasterCurveCoordinate.finAddEquiv N₁[X.over]).symm
    (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q).val


/-- The equivariant classes of the master space whose localized restrictions to the fixed
components other than the one with the given label vanish. The labels `0`, `1`, `2` stand for `X`,
the centre and the blowup. -/
@[blueprint "master_component_support"]
def masterComponentSupport (j : Fin 3) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    AddSubgroup (BorelCohomologyRing F[X, I] ℂ) :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let ρ (a : BorelCohomologyRing F[X, I] ℂ) := masterBorelRestrictionHom X.over I g
    ((1 : A) ⊗ₜ[P] (Polynomial.C a : BorelLoopCohomologyRing F[X, I] ℂ))
  let c (a : BorelCohomologyRing F[X, I] ℂ) : BorelLoopCohomologyRing F[X, I] ℂ := Polynomial.C a
  have hzero : ρ 0 = 0 :=
    (congrArg (fun y : BorelLoopCohomologyRing F[X, I] ℂ =>
      masterBorelRestrictionHom X.over I g ((1 : A) ⊗ₜ[P] y)) (map_zero Polynomial.C)).trans
      ((congrArg (masterBorelRestrictionHom X.over I g) (TensorProduct.tmul_zero _ (1 : A))).trans
        (map_zero (masterBorelRestrictionHom X.over I g)))
  have hadd : ∀ a b, ρ (a + b) = ρ a + ρ b := fun a b =>
    (congrArg (fun y : BorelLoopCohomologyRing F[X, I] ℂ =>
      masterBorelRestrictionHom X.over I g ((1 : A) ⊗ₜ[P] y)) (map_add Polynomial.C a b)).trans
      ((congrArg (masterBorelRestrictionHom X.over I g)
        (TensorProduct.tmul_add (1 : A) (c a) (c b))).trans
        (map_add (masterBorelRestrictionHom X.over I g) _ _))
  have hneg : ∀ a, ρ (-a) = -ρ a := fun a =>
    eq_neg_of_add_eq_zero_left ((hadd (-a) a).symm.trans
      ((congrArg ρ (neg_add_cancel a)).trans hzero))
  { carrier := {a | (j ≠ 0 → (ρ a).1 = 0) ∧ (j ≠ 1 → (ρ a).2.1 = 0) ∧ (j ≠ 2 → (ρ a).2.2 = 0)}
    zero_mem' := ⟨fun _ => congrArg (fun x => x.1) hzero,
      fun _ => congrArg (fun x => x.2.1) hzero, fun _ => congrArg (fun x => x.2.2) hzero⟩
    add_mem' := fun {a b} ha hb =>
      ⟨fun h => (congrArg (fun x => x.1) (hadd a b)).trans
          ((congrArg₂ (· + ·) (ha.1 h) (hb.1 h)).trans (add_zero 0)),
        fun h => (congrArg (fun x => x.2.1) (hadd a b)).trans
          ((congrArg₂ (· + ·) (ha.2.1 h) (hb.2.1 h)).trans (add_zero 0)),
        fun h => (congrArg (fun x => x.2.2) (hadd a b)).trans
          ((congrArg₂ (· + ·) (ha.2.2 h) (hb.2.2 h)).trans (add_zero 0))⟩
    neg_mem' := fun {a} ha =>
      ⟨fun h => (congrArg (fun x => x.1) (hneg a)).trans ((congrArg Neg.neg (ha.1 h)).trans neg_zero),
        fun h => (congrArg (fun x => x.2.1) (hneg a)).trans
          ((congrArg Neg.neg (ha.2.1 h)).trans neg_zero),
        fun h => (congrArg (fun x => x.2.2) (hneg a)).trans
          ((congrArg Neg.neg (ha.2.2 h)).trans neg_zero)⟩ }

end HodgeAtoms
