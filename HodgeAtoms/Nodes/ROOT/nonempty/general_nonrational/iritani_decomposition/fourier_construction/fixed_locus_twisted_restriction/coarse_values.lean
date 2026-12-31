module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_fixed.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_torus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.proper_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open _root_.AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A property of all evaluations on the equivariant inclusion holds at every realized point of the coarse component, after the scheme comparison map. -/
theorem bigJFixed_coarse_values (Y : SmoothProjectiveComplexVariety)
    (X : AffineEquivariantDMStack ℂ 1)
    {L : StackOver S} (r : StackOver.Hom L X.toStackOver)
    {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X r c)
    (v : StackOver.Hom X.toStackOver (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y.over)))
    (P : ComplexPoint Y.over → Prop) :
    let B := trivialCoherentAction (yonedaGrp.obj T1) I.stack.val
    let incl := coherentActionUnderlyingMap T1 I.stack B X.stack X.action I.equivariant
    (∀ (t : (StackOver.ofSlice I.stack.val I.stack.property.1 I.stack.property.2).X.toSchPseudofunctor.obj ⟨op S⟩)
      (y : ComplexPoint Y.over),
      pt (yoneda.obj Y.scheme) ((v.left.app ⟨op S⟩).toFunctor.obj
        ((incl.left.app ⟨op S⟩).toFunctor.obj t)) = y.left → P y) →
    let G := (trivialEquivariantDMStack I.stack I.isDM 1).toStackOver
    ∀ (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
      (hc : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
    let p := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph p (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
    let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ r v
    let f := (coarseModuliFactorOver I.isDM π hc
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
    ∀ u : complexAlgebraicSpaceRealization.obj U,
      P ((cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom) u) := by
  intro B incl h G U π hc
  exact bigJFixed_coarse_image I.isDM incl I.component r I.overEvaluation Y.over v P h π hc

end HodgeAtoms
