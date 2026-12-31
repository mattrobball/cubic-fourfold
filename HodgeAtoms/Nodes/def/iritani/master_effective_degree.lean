module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv
import HodgeAtoms.Nodes.«def».iritani.master_effective_equiv.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.blowup_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.lattice_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.target_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.codimension
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.endpoint_cartier
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.exceptional_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.centre
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.infinity_degree
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_degree
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.product_projective_line_smooth_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring (actualNovikovGrading)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P1" => ProjectiveSpace (Fin 2) S

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap
local notation "NW[" X ", " I "]" => oneCycleGroup (masterBlowupCentre X.over I).blowUp ⧸
  (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf (masterBlowupCentre X.over I).blowUp,
    (oneCyclePairing ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) L).ker)

/-- The lattice curve degree of the image of an effective numerical curve class
of the master blowup under the master effective equivalence is its Novikov curve
degree on the master blowup. -/
theorem masterEffectiveEquiv_degree [hW : IsProper (masterBlowup X.over I).hom]
    (q : D[X, I]) :
    (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.2.2
        ((masterEffectiveEquiv X I r hr hcodim g q).val) =
      novikovCurveDegree (masterEquivariantTarget X I) q := by
  let δ := masterBlowupCurveEquiv X.over I q.val
  let P := X.over ⊗ Pline
  let C := masterBlowupCentre X.over I
  let n := TopologicalSpace.dim X.over.left
  haveI hn : SmoothOfRelativeDimension n X.over.hom := inferInstance
  haveI hBl : IsProper (C.blowUpπ ≫ P.hom) :=
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  obtain ⟨hint, hsm, hproj⟩ := productProjectiveLineSmoothProjective
    { scheme := X.scheme, structureMap := X.over.hom }
  haveI : IsIntegral P.left := hint
  haveI : Smooth P.hom := hsm
  haveI : IsProjective P.hom := hproj
  haveI hPp : IsProper P.hom := IsProjective.isProper
  haveI : IsProper (fst X.over Pline).left := by
    change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) S))
    infer_instance
  haveI : IsProper C.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian P.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  haveI hPd : SmoothOfRelativeDimension (n + 1) P.hom :=
    masterProduct_smoothOfRelativeDimension X n
  haveI hBld : SmoothOfRelativeDimension (n + 1) (C.blowUpπ ≫ P.hom) := by
    haveI : Smooth (C.subschemeι ≫ P.hom) :=
      (masterCentre_smoothOfRelativeDimension X I r n hr hcodim g).smooth
    exact smoothOfRelativeDimension_blowUpπ_comp_of_smooth P.hom (n + 1) C
  haveI hCd : SmoothOfRelativeDimension (n + 1 - (r + 1)) (C.subschemeι ≫ P.hom) := by
    rw [Nat.add_sub_add_right]
    exact masterCentre_smoothOfRelativeDimension X I r n hr hcodim g
  have hrn : r ≤ n := codimension_le_dimension X I r n hcodim
  have hδmem : δ ∈ effectiveNumericalCurveClasses (C.blowUpπ ≫ P.hom) :=
    masterBlowupCurveEquiv_mem_effective X.over I q.property
  have hEndCartier := scalingActionEndpoint_ker_isEffectiveCartier (B := S) (1 : Fin 2)
  obtain ⟨hGeom, hcompact, L, hLiso, hUnique, hdeg1, hKbot, eQ, heQ, heQ1, heff⟩ :=
    projectiveLineNumericalStatement
  -- The degree on the master blowup is the degree on the concrete blowup.
  have hnov : novikovCurveDegree (masterEquivariantTarget X I) q =
      @actualNovikovGrading ℂ _ (Over.mk (C.blowUpπ ≫ P.hom)) hBl (n + 1) hBld ⟨δ, hδmem⟩ :=
    novikovCurveDegree_masterTarget X I n hBl hBld q hδmem
  -- The coordinates of the class in the lattice.
  have hcoord := (DFunLike.congr_fun (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).1 δ).trans
      (coordinatesAndCurveMonomials_apply ℂ X.over I r hr hcodim
        ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g δ)
  rw [masterEffectiveEquiv_val, hcoord, equivariantCurveLattice_degree_apply X.over I r hr hcodim
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g n, hnov,
    actualNovikovGrading_blowUp P (n + 1) (r + 1) C (masterCentre_smoothConnected X I g)
      (by omega) (by omega) ⟨δ, hδmem⟩,
    masterProduct_tangent_degree X n L hLiso _, ← masterInfinityDegree_eq X I g hEndCartier L hLiso δ,
    ← masterExceptionalDegree_eq X I g.deformationCartier ⟨δ, hδmem⟩]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, AddMonoidHom.comp_apply]
  push_cast
  ring

end HodgeAtoms
