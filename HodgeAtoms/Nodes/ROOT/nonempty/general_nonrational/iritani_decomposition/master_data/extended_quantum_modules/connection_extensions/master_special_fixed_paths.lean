module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Topology.UnitInterval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.fixed_center_degree_two_specialization.center_path_connected
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import Other.AlgebraicGeometry.Hodge.CodimensionZeroComparison
import StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral
import Hironaka.Scheme.ProjectiveBundle.BlowUp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_morphism_comp
import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import Hironaka.Scheme.Resolution.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
set_option quotPrecheck false in
local notation "W[" X "," I "]" => masterBlowup X I
set_option quotPrecheck false in
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- Every point of the special component has the path-fixed property: any two
complex points of the blowup `Bl[X,I]`, mapped into the master blowup by
`g.special`, are joined by a path in `W(ℂ)` all of whose points are fixed by
the lifted scaling action. -/
@[blueprint "master_special_fixed_paths"]
theorem masterSpecialFixedPaths
    (X : Over Base) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
    [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : ModObj (Grp.X Ttor) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ x y : ComplexPoint Bl[X,I],
      ∃ gam : C(unitInterval, ComplexPoint W[X,I]),
        gam 0 = Point.continuousMap g.special x ∧
        gam 1 = Point.continuousMap g.special y ∧
        ∀ (s : unitInterval) (t : ℂˣ), t • gam s = gam s := by
  letI : ModObj (Grp.X Ttor) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro x y
  have hsupp : I.support ≠ ⊤ := by
    intro hsupp
    have hmem : genericPoint X.left ∈ Set.range I.subschemeι := by
      rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
      exact Set.mem_univ _
    obtain ⟨z, hz⟩ := hmem
    obtain ⟨m, hm1, hm2⟩ := hcodim z
    have h0 := AlgebraicGeometry.ComplexPoint.coheight_genericPoint_eq_zero X
    rw [← hz, ← hm2] at h0
    have hmr : m + r = 0 := by exact_mod_cast h0
    omega
  have hη : genericPoint X.left ∉ (I.support : Set X.left) := by
    intro hmem
    apply hsupp
    have hclos : closure ({genericPoint X.left} : Set X.left) ⊆ I.support :=
      I.support.isClosed.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)
    rw [genericPoint_closure] at hclos
    apply SetLike.coe_injective
    rw [TopologicalSpace.Closeds.coe_top]
    exact Set.eq_univ_of_forall (fun ξ => hclos (Set.mem_univ ξ))
  haveI : IsLocallyNoetherian X.left :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian X.hom
  haveI : IrreducibleSpace I.blowUp := by
    rcases hironakaIntegralSchemeBlowUpEmptyOrIrreducible X.left I with h | h
    · exfalso
      haveI := h
      haveI : IsIso ((I).blowUpπ ∣_ I.support.compl) :=
        Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
      exact IsEmpty.false ((I.blowUpπ ⁻¹ᵁ I.support.compl).ι
        ((asIso ((I).blowUpπ ∣_ I.support.compl)).inv ⟨genericPoint X.left, hη⟩))
    · exact h
  haveI : ConnectedSpace I.blowUp := inferInstance
  haveI : Smooth Bl[X,I].hom :=
    AlgebraicGeometry.smooth_blowUpπ_comp_of_smooth' X.hom I
  haveI : AlgebraicGeometry.IsGrothendieckProjective I.blowUpπ :=
    Scheme.IdealSheafData.isProjective_blowUpπ (I := I)
  haveI : IsProjective Bl[X,I].hom :=
    projectiveMorphism_comp (I).blowUpπ X.hom
      (hironakaGrothendieckProjectiveToHC
        (AlgebraicGeometry.AlgScheme.ofHom X.hom inferInstance inferInstance) (I).blowUpπ)
      inferInstance
  haveI : ConnectedSpace Bl[X,I].left := inferInstanceAs (ConnectedSpace I.blowUp)
  haveI : PathConnectedSpace (ComplexPoint Bl[X,I]) :=
    smoothConnectedProjectiveComplexPointsPathConnected _
  obtain ⟨gamX⟩ := PathConnectedSpace.joined x y
  have hfix := masterFixedInclusion_equivariant g (coprod.inr ≫ coprod.inl)
    (iF := g.special) (by simp)
  refine ⟨(Point.continuousMap g.special).comp gamX.toContinuousMap, ?_, ?_, ?_⟩
  · exact congrArg (⇑(Point.continuousMap g.special)) gamX.source
  · exact congrArg (⇑(Point.continuousMap g.special)) gamX.target
  · intro s t
    exact (hfix t (gamX.toContinuousMap s)).symm

end HodgeAtoms
