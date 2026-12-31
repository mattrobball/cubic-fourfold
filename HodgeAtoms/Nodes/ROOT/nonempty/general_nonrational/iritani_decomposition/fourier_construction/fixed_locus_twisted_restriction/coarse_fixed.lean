module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_fixed.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.lift_torus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.proper_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
public import HodgeAtoms.Nodes.Concepts.fixed_component_localization_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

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

/-- A predicate on the values of an evaluation along a stack morphism
also holds on the coarse evaluation along any isomorphic composite. -/
theorem bigJFixed_coarse_image {G L M : StackOver S} (hG : IsSeparatedDMFiniteType G)
    (i : StackOver.Hom G M) (a : StackOver.Hom G L) (p : StackOver.Hom L M)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := G.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor)) i.left (a.left.vcomp p.left))
    (Y : Over S) (v : StackOver.Hom M (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y)))
    (P : ComplexPoint Y → Prop)
    (h : ∀ (z : G.X.toSchPseudofunctor.obj ⟨op S⟩) (x : ComplexPoint Y),
      pt (yoneda.obj Y.left) ((v.left.app ⟨op S⟩).toFunctor.obj
        ((i.left.app ⟨op S⟩).toFunctor.obj z)) = x.left → P x)
    {U : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom G (StackOver.ofAlgSpace U))
    (hc : coarseModuliSpaceDMStack G hG.1 hG.2.1 hG.2.2 U.left π.left) :
    let r := (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph r (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)
    let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ p v
    let m := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ a mark
    let f := (coarseModuliFactorOver hG π hc m).val
    ∀ u : complexAlgebraicSpaceRealization.obj U,
      P (cmp.symm ((complexAlgebraicSpaceRealization.map f).hom u)) := by
  intro r cmp mark m f u
  let x := cmp.symm ((complexAlgebraicSpaceRealization.map f).hom u)
  obtain ⟨z, hz⟩ := coarseModuliFactorOver_lift hG π hc Y m x
    ⟨u, (cmp.apply_symm_apply ((complexAlgebraicSpaceRealization.map f).hom u)).symm⟩
  have he := hom_eq (yoneda.obj Y.left) ((v.left.app ⟨op S⟩).toFunctor.map
    ((e.hom.as.app ⟨op S⟩).toNatTrans.app z))
  exact h z x (he.trans hz)

/-- Each component has proper coarse data on which every marked evaluation
is equivariant for the acting torus and the trivial source action. -/
theorem bigJFixed_coarse_fixed (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T1) [ModObj (T1).X Y.over]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let X := stableMapEquivariantChowStack Y T1 hT n β (𝟙 T1)
    ∀ {L : StackOver S} (p : StackOver.Hom L X.toStackOver)
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion X p c),
    let G := StackOver.ofSlice I.stack.val I.stack.property.1 I.stack.property.2
    dmFiniteTypeProperStacks.IsProperStack G ∧
    ∃ (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
      (hc : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
    let A := complexAlgebraicSpaceRealization.obj U
    let r := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph r (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
    let ev := fun i : Fin n =>
      let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
        p (stableMapMarkedEvaluationOver Y T1 hT n β (𝟙 T1) i)
      let f := (coarseModuliFactorOver I.isDM π hc
        (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
      cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
    ∀ i (u : A) (g : ComplexPoint (T1).X), g • ev i u = ev i u := by
  intro X
  suffices ∀ (W : AffineEquivariantDMStack ℂ 1) (hp : dmFiniteTypeProperStacks.IsProperStack W.toStackOver)
      (v : Fin n → StackOver.Hom W.toStackOver
        (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj Y.over))),
      (∀ (Z : FppfSliceStack S) (i : Fin n),
        let B := trivialCoherentAction (yonedaGrp.obj T1) Z.val
        ∀ (f : B.action ⟶ W.action.action)
          (t : (StackOver.ofSlice Z.val Z.property.1 Z.property.2).X.toSchPseudofunctor.obj ⟨op S⟩)
          (x : ComplexPoint Y.over),
        let j := coherentActionUnderlyingMap T1 Z B W.stack W.action f
        pt (yoneda.obj Y.scheme) (((v i).left.app ⟨op S⟩).toFunctor.obj
          ((j.left.app ⟨op S⟩).toFunctor.obj t)) = x.left →
        ∀ g : ComplexPoint (T1).X, g • x = x) →
    ∀ {L : StackOver S} (p : StackOver.Hom L W.toStackOver)
      {c : ConnectedComponents (StackPoints L.X)} (I : FixedComponentLocalizationInclusion W p c),
    let G := StackOver.ofSlice I.stack.val I.stack.property.1 I.stack.property.2
    dmFiniteTypeProperStacks.IsProperStack G ∧
    ∃ (U : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom G (StackOver.ofAlgSpace U))
      (hc : coarseModuliSpaceDMStack G I.isDM.1 I.isDM.2.1 I.isDM.2.2 U.left π.left),
    let A := complexAlgebraicSpaceRealization.obj U
    let r := (complexAlgebraicSpaceSchemeMap Y.over (𝟙 _)).hom
    let cmp := IsHomeomorph.homeomorph r (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y.over)
    let ev := fun i : Fin n =>
      let mark := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _
        p (v i)
      let f := (coarseModuliFactorOver I.isDM π hc
        (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ I.component mark)).val
      cmp.symm.toContinuousMap.comp (complexAlgebraicSpaceRealization.map f).hom
    ∀ i (u : A) (g : ComplexPoint (T1).X), g • ev i u = ev i u from by
    exact @this X (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2
      (stableMapMarkedEvaluationOver Y T1 hT n β (𝟙 T1)) (bigJFixed_marked_fixed Y hT n β)
  intro W hp v h L p c I G
  let B := trivialCoherentAction (yonedaGrp.obj T1) I.stack.val
  let incl := coherentActionUnderlyingMap T1 I.stack B W.stack W.action I.equivariant
  obtain ⟨U, π, _, _, hc⟩ := coarseModuliSpace_exists G I.isDM.1 I.isDM.2.1 I.isDM.2.2
  refine ⟨bigJFixed_proper_source I.isDM hp incl I.closed, U, π, hc, ?_⟩
  intro A r cmp ev i
  exact bigJFixed_coarse_image I.isDM incl I.component p I.overEvaluation Y.over
    (v i)
    (fun x => ∀ g : ComplexPoint (T1).X, g • x = x)
    (h I.stack i I.equivariant) π hc

end HodgeAtoms
