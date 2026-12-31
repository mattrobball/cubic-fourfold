module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.DifferentialObject
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.Data.Finsupp.Pointwise
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import Mathlib.Topology.Category.LightProfinite.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Instances.ZMod
import TauCeti.AlgebraicGeometry.Curves.Family

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms.EquivariantLoop

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The target `W = Bl_{Z × {0}}(X × ℙ¹)` of the master data, over `Spec ℂ`. -/
abbrev masterTarget (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData) :
    Over Base := W[X.over,I]

/-- The target `W` is proper over `Spec ℂ`. -/
theorem masterTarget_isProper (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) : IsProper (masterTarget X I).hom := by
  have hpr1 : IsProper (fst X.over Pline).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) Base))
    infer_instance
  have hXP1 : IsProper (X.over ⊗ Pline).hom := by
    rw [← Over.w (fst X.over Pline)]
    infer_instance
  have hphi : IsProper (DeformationCenter[X.over,I]).blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian (X.over ⊗ Pline).hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  dsimp only [masterTarget]
  rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
  infer_instance

/-- The effective numerical curve monoid `M_W` of the master target. -/
def masterEffectiveMonoid (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) :
    letI : IsProper ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
      letI := masterTarget_isProper X I
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    AddSubmonoid (oneCycleGroup (DeformationCenter[X.over,I]).blowUp ⧸
      (⨅ L : InvertibleSheaf (DeformationCenter[X.over,I]).blowUp,
        (oneCyclePairing ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) L).ker)) :=
  letI : IsProper ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    letI := masterTarget_isProper X I
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  effectiveNumericalCurveClasses ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom)

/-- The energy of an effective numerical curve class of `W` for an ample real divisor class. -/
def masterCurveEnergy (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    (ω : AmpleRealDivisorClass (DeformationCenter[X.over,I]).blowUp) :
    masterEffectiveMonoid X I →+ ℝ :=
  letI : IsProper ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    letI := masterTarget_isProper X I
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  (ampleCurveEnergy ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) ω).comp
    (masterEffectiveMonoid X I).subtype

/-- The Novikov degree of an effective numerical curve class of `W`: the lattice degree of its
coordinates in the equivariant curve lattice of the master data. -/
@[no_expose] def masterCurveDegree (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    masterEffectiveMonoid X I →+ ℤ :=
  let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)
  (lat.1.2.2.2.comp lat.1.2.1).comp (masterEffectiveMonoid X I).subtype

/-- Every master-space Novikov curve degree is even. -/
theorem masterCurveDegree_even (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (β : masterEffectiveMonoid X I) : Even (masterCurveDegree X I r hr hcodim gKir β) := by
  let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)
  exact equivariantCurveLattice_degree_even ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard gKir)
    (lat.1.2.1 β)

/-- The action of `ℂˣ` on the complex points of `W` given by the lifted torus action. -/
abbrev masterTorusAction (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    MulAction ℂˣ (ComplexPoint (masterTarget X I)) :=
  letI : ModObj (Grp.X Ttor) (masterTarget X I) := gKir.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint (masterTarget X I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom

/-- The torus action on the complex points of `W` is continuous. -/
theorem masterTorusAction_continuousSMul (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := masterTorusAction X I gKir
    ContinuousSMul ℂˣ (ComplexPoint (masterTarget X I)) :=
  letI : ModObj (Grp.X Ttor) (masterTarget X I) := gKir.action
  complexPoint_continuousSMul (masterTarget X I)

end HodgeAtoms.EquivariantLoop
