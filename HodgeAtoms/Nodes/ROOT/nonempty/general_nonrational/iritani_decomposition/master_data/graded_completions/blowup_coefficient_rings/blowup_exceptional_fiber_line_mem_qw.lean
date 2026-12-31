module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_line_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_line_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.projective_line_closed_immersion_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension
import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Lie.Prod
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.ModelTheory.Basic
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Instances.ENat
import TauCeti.CategoryTheory.Discrete.Basic
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Separation.Sigma

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The coordinate `(0, ![0, 1, 0])` of an exceptional fiber line belongs to the effective
curve coordinate monoid `Q_W` over an algebraically closed field. The line contracts to a
point in `X`, misses the infinity slice, and has degree one against the exceptional ideal.
This is the coordinate of the Novikov variable `y` in Iritani, §3.3, Table 2 and Lemma 3.1. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_exceptional_fiber_line_mem_qw"]
theorem blowupExceptionalFiberLine_mem_qW
    {K : Type} [Field K] [IsAlgClosed K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model) :
    let QW := (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.1
    ((0, ![0, 1, 0]) ∈ QW) := by
  classical
  let QW := (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.1
  change (0, ![0, 1, 0]) ∈ QW
  let hn : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left :=
    Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
  letI : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left := hn
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  let pr1 := (fst X Pline[S[K]]).left
  let hpr1 : IsProper pr1 := by
    change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
    infer_instance
  let hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X Pline[S[K]])]
    infer_instance
  let hphi : IsProper C[X,I].blowUpπ := by
    let _ := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := C[X,I].blowUpπ ≫ XP1.hom
  let hw : IsProper w := inferInstance
  letI : IsProper w := hw
  obtain ⟨z, f, fD, hf, hfactor, hX, hzero, hD⟩ :=
    exceptionalFiberLineGeometry (K := K) X I r (le_trans one_le_two hr) hcodim model g
  let δ := numericalCurveClassOfMap w f
  have hcoord :
      (coordinatesAndCurveMonomials (K := K) R X I r hr hcodim model g).2.1 δ =
        (0, ![0, 1, 0]) :=
    exceptionalFiberLineCoordinates (K := K) R X I r hr hcodim model g z f hX hzero hD
  letI : AlgebraicGeometry.IsIntegral (Pline[S[K]]).left :=
    HodgeAtoms.TwistInvariance.projectiveSpace_fin_isIntegral K 1
  letI := ULift.algebra'
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let a := Spec.map (CommRingCat.ofHom (algebraMap (ULift.{0} ℤ) K))
  let b := Proj.projToSpec (Fin 2) (ULift.{0} ℤ)
  let baseIso : pullback a b ≅
      pullback (terminal.from (Spec (CommRingCat.of K)))
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) :=
    { hom := pullback.map a b _ _ (𝟙 _) (𝟙 _) (terminal.from _) (by subsingleton) (by subsingleton)
      inv := pullback.map _ _ a b (𝟙 _) (𝟙 _) (specULiftZIsTerminal.from _)
        (specULiftZIsTerminal.hom_ext _ _) (specULiftZIsTerminal.hom_ext _ _)
      hom_inv_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b]
      inv_hom_id := by apply pullback.hom_ext <;> simp [Category.assoc, a, b] }
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) K) :=
    MvPolynomial.gradedAlgebra
  let e : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ≅ (Pline[S[K]]).left :=
    Proj.projBaseChangeIso (Fin 2) (ULift.{0} ℤ) K ≪≫ baseIso
  have hdimProj : topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)) = 1 :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.smooth_projective_dimension K 1).2.2
  have hdimIso :
      topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)) =
        topologicalKrullDim (Pline[S[K]]).left := by
    have he : IsHomeomorph e.hom.base :=
      ⟨e.hom.continuous, e.hom.isOpenMap, e.hom.injective, e.hom.surjective⟩
    exact IsHomeomorph.topologicalKrullDim_eq _ he
  have hPlineDim : topologicalKrullDim (Pline[S[K]]).left = 1 := by
    rw [← hdimIso]
    exact hdimProj
  have heff : δ ∈ effectiveNumericalCurveClasses w :=
    projectiveLineClosedImmersionEffective w (Pline[S[K]]).left hPlineDim f hf
  change (0, ![0, 1, 0]) ∈
    (effectiveNumericalCurveClasses w).map
      (coordinatesAndCurveMonomials (K := K) R X I r hr hcodim model g).2.1
  exact AddSubmonoid.mem_map.mpr ⟨δ, heff, hcoord⟩

end HodgeAtoms.BlowupCoefficientRings
