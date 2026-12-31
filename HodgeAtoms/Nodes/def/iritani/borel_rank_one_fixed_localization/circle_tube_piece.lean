module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Complex.Circle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.action_holomorphic
import Mathlib.Analysis.Complex.Convex
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_action_smooth
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_tube_glue
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.circle_tube_manifold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory AlgebraicGeometry.ComplexPoint
open Set Topology MulAction
open scoped MonObj Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- `Tube[K, N, S, O]`: an open `V` with `S ⊆ V ⊆ O`, invariant under `K`, and an equivariant
deformation retraction of `V` onto `S` which fixes `S`. -/
local notation "Tube[" K ", " N ", " A ", " O "]" =>
  ∃ (V : Set N) (h : unitInterval × N → N), IsOpen V ∧ V ⊆ O ∧ A ⊆ V ∧
    ContinuousOn h (univ ×ˢ V) ∧ (∀ t : K, ∀ y ∈ V, t • y ∈ V) ∧
    (∀ s, ∀ y ∈ V, h (s, y) ∈ V) ∧ (∀ y ∈ V, h (0, y) = y) ∧ (∀ y ∈ V, h (1, y) ∈ A) ∧
    (∀ s, ∀ y ∈ A, h (s, y) = y) ∧ ∀ t : K, ∀ s, ∀ y ∈ V, h (s, t • y) = t • h (s, y)

/-- The complex points in an open and closed subset form a closed set. -/
private theorem isClosed_overOpen_of_isClopen (Y : Over S) (U : Y.left.Opens)
    (hU : IsClopen (U : Set Y.left)) : IsClosed (Point.overOpen U : Set (ComplexPoint Y)) := by
  have h := Point.isOpen_overOpen (X := Y) (R := ℂ) ⟨(U : Set Y.left)ᶜ, hU.1.isOpen_compl⟩
  exact ⟨h⟩

/-- An open and closed subset of a scheme with an action of the rank-one torus is stable: the
units of the complex numbers are connected. -/
private theorem unit_smul_mem_overOpen (Y : Over S) [ModObj (Grp.X T) Y] (U : Y.left.Opens)
    (hU : IsClopen (U : Set Y.left)) :
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (u : ℂˣ) (y : ComplexPoint Y), y ∈ Point.overOpen U → u • y ∈ Point.overOpen U := by
  let _ : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  have : ContinuousSMul ℂˣ (ComplexPoint Y) := complexPoint_continuousSMul Y
  intro u y hy
  have hc : IsClopen ((fun u : ℂˣ => u • y) ⁻¹' (Point.overOpen U : Set (ComplexPoint Y))) :=
    ⟨(isClosed_overOpen_of_isClopen Y U hU).preimage (continuous_id.smul continuous_const),
      (Point.isOpen_overOpen U).preimage (continuous_id.smul continuous_const)⟩
  have h1 : (fun u : ℂˣ => u • y) ⁻¹' (Point.overOpen U : Set (ComplexPoint Y)) = univ :=
    hc.eq_univ ⟨1, by simpa using hy⟩
  exact (h1.symm ▸ mem_univ u :)

/-- On an open and closed subset of constant relative dimension of a smooth proper scheme with an
action of the rank-one torus, the points fixed by the unit circle have an invariant open
neighborhood which deforms equivariantly onto them. -/
theorem equivariantNeighborhoodRetraction_openPiece
    {V : Scheme} (v : V ⟶ S) [IsProper v] [ModObj (Grp.X T) (Over.mk v)]
    (U : V.Opens) (hU : IsClopen (U : Set V)) (d : ℕ)
    (hd : SmoothOfRelativeDimension d (U.ι ≫ v)) :
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Over.mk v)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk v)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : MulAction Circle (ComplexPoint (Over.mk v)) := MulAction.compHom _ Circle.toUnits
    Tube[Circle, ComplexPoint (Over.mk v),
      fixedPoints Circle (ComplexPoint (Over.mk v)) ∩ Point.overOpen (X := Over.mk v) U,
      (Point.overOpen (X := Over.mk v) U : Set (ComplexPoint (Over.mk v)))] := by
  let _ : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint (Over.mk v)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint (Over.mk v)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : MulAction Circle (ComplexPoint (Over.mk v)) := MulAction.compHom _ Circle.toUnits
  have hstab := unit_smul_mem_overOpen (Over.mk v) U hU
  have stable : letI := ClosedPointAction.action v
      ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U := by
    intro u x hx
    have h := hstab u ((ClosedPointAction.closedPointEquiv v).symm x) (by
      change (ClosedPointAction.closedPointEquiv v
        ((ClosedPointAction.closedPointEquiv v).symm x)).val ∈ U
      rwa [Equiv.apply_symm_apply])
    exact h
  let X : Over S := openScheme (Over.mk v) U
  let _ : ModObj (Grp.X T) X := ClosedPointAction.openAction v U stable
  have hmod : IsModHom (Grp.X T) (openInclusion (Over.mk v) U) :=
    ClosedPointAction.openAction_equivariant v U stable
  have : SmoothOfRelativeDimension d X.hom := hd
  let _ : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint X) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint X) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : MulAction Circle (ComplexPoint X) := MulAction.compHom _ Circle.toUnits
  let j : ComplexPoint X → ComplexPoint (Over.mk v) := Point.map (openInclusion (Over.mk v) U)
  have hj : IsOpenEmbedding j := isOpenEmbedding_map_open (Over.mk v) U
  have hjs (c : Circle) (x : ComplexPoint X) : j (c • x) = c • j x :=
    IsModHom.map_smul (openInclusion (Over.mk v) U)
      (ClosedPointAction.pointsEquiv.symm (Circle.toUnits c)) x
  have hrange : range j = Point.overOpen (X := Over.mk v) U := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact (openEquiv (Over.mk v) U x).2
    · intro hz
      exact ⟨(openEquiv (Over.mk v) U).symm ⟨z, hz⟩,
        congrArg Subtype.val ((openEquiv (Over.mk v) U).apply_symm_apply ⟨z, hz⟩)⟩
  have : IsProper (Over.mk v).hom := ‹IsProper v›
  have : CompactSpace (ComplexPoint (Over.mk v)) := proper_analytic_points_compact (Over.mk v)
  have : T2Space (ComplexPoint (Over.mk v)) := separated_analytic_points_t2 (Over.mk v)
  have : SecondCountableTopology (ComplexPoint (Over.mk v)) :=
    generalAnalyticLineBundle_finite_type_second_countable (Over.mk v)
  have : T2Space (ComplexPoint X) := hj.isEmbedding.t2Space
  have : SecondCountableTopology (ComplexPoint X) := hj.isEmbedding.secondCountableTopology
  have : CompactSpace (ComplexPoint X) := by
    refine ⟨hj.isEmbedding.isCompact_iff.2 ?_⟩
    rw [image_univ, hrange]
    exact (isClosed_overOpen_of_isClopen (Over.mk v) U hU).isCompact
  have : ContMDiffSMul (𝓡 1) 𝓘(ℝ, Fin d → ℂ) ∞ Circle (ComplexPoint X) :=
    complexPoint_circle_contMDiffSMul X d
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X) := by
    have h : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ (ComplexPoint X) := IsManifold.of_le le_top
    exact h.restrictScalars ℝ
  have key := equivariantNeighborhoodRetraction_image (K := Circle) j hj hjs _ _
    (equivariantNeighborhoodRetraction_fixedPoints (K := Circle) (M := ComplexPoint X)
      𝓘(ℝ, Fin d → ℂ) (𝓡 1))
  have hfix : j '' fixedPoints Circle (ComplexPoint X) =
      fixedPoints Circle (ComplexPoint (Over.mk v)) ∩ Point.overOpen (X := Over.mk v) U := by
    rw [← hrange]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fun c => (hjs c x).symm.trans (congrArg j (hx c)), x, rfl⟩
    · rintro ⟨hz, x, rfl⟩
      exact ⟨x, fun c => hj.injective ((hjs c x).trans (hz c)), rfl⟩
  rw [hfix, image_univ, hrange] at key
  exact key

end HodgeAtoms
