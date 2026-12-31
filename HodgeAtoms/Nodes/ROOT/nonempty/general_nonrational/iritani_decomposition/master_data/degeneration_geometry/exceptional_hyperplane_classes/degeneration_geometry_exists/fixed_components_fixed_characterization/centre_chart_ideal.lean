module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.FormalScheme.FormalSpectrumFpqcSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineBaseChange
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Smooth.CotangentRestrictNatural
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.slice_ker_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "V[" XX "," AA "]" => pullback ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom)
local notation "inclV[" XX "," AA "]" => (pullback.lift
  (pullback.fst ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (AA).1.ι)
  (pullback.snd ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι)
  (by simp only [Category.assoc, pullback.condition]; exact (Category.assoc _ _ _).symm) :
  V[XX,AA] ⟶ (XX ⊗ PL).left)
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

theorem fstComap_ideal_map (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens) :
    ((Z.comap (pullback.fst X.hom (PL).hom)).ideal
      ⟨UA[X,A], prodChartUIsAffineOpen X A⟩).map (prodChartRingIso X A).toRingHom =
      Ideal.span ((fun a : Γ(X.left, A.1) => a ⊗ₜ[ℂ] (1 : Γ((PL).left, D0))) ''
        ↑(Z.ideal A)) := by
  rw [Scheme.IdealSheafData.ideal_comap_of_le Z (pullback.fst X.hom (PL).hom) A
    ⟨UA[X,A], prodChartUIsAffineOpen X A⟩ inf_le_left, Ideal.map_map]
  refine congrArg Ideal.span (Set.image_congr (fun a _ => ?_))
  exact prodChartRingIso_fstpull X A a

theorem masterCentre_ideal_map (X : Over S) (Z : X.left.IdealSheafData) (A : X.left.affineOpens) :
    ((Cn[X,Z]).ideal ⟨UA[X,A], prodChartUIsAffineOpen X A⟩).map
        (prodChartRingIso X A).toRingHom = chartJ X Z A := by
  have hD0 : IsAffineOpen D0 := by
    haveI : IsAffineHom π₂ := Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd _ _
    exact IsAffineOpen.preimage (Proj.isAffineOpen_basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
      (isHomogeneous_X _ (0 : Fin 2)) (by decide)) π₂
  rw [masterCentreEqSup, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Ideal.map_sup,
    sliceKer_ideal_map X A hD0, fstComap_ideal_map, chartJ_def, Ideal.span_insert, sup_comm]

end HodgeAtoms
