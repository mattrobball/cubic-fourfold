module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliProperness.ModuliSpaceProper
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_finite_type_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_separated_iff
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.proper_map_to_space_points
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import StacksFrontier.AlgebraicGeometry.Stacks.DenseTestValuative.SpaceCover
import StacksFrontier.AlgebraicGeometry.Stacks.ProperCancellation
import StacksFrontier.AlgebraicGeometry.Stacks.UniversallyClosedSmoothLocal

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Relative properness of a DM-stack morphism to an algebraic space transports to the
restricted morphism with the same action on objects. -/
@[blueprint "def.stack_layer.stacks_bridge.proper_map_to_space_restriction"]
theorem isProper_restrictionMap_to_space {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hXalg : IsAlgebraicStack X.X)
    (hAX : ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (πM : EtalePresentation M.left.obj) (hπM : B.Contains πM.U)
    (p : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hp : IsProperMorphismDMStacks hX hM p)
    (f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor)
    (hf : ∀ a : ToBigFppfObj B S hS X,
      ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
        x.1 = pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) ∧
        f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) = ⟨a.base, Discrete.mk x⟩) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsProper.{u, w} B S hS
      (𝒳 := ⟨toCatFiberedInGroupoids B S hS X,
        isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS X hXalg hAX⟩)
      (𝒴 := Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS _
        (isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property M.hom.hom πM hπM))
      (Bicategory.InducedBicategory.mkHom f) := by
  let Xb : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS :=
    ⟨toCatFiberedInGroupoids B S hS X,
      isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS X hXalg hAX⟩
  have hXeq : toAlgebraicStack.{u, w} B S hS X hXalg hAX = Xb :=
    toAlgebraicStack_eq B S hS X hXalg hAX
  let F := (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor
  have hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F :=
    isAlgebraicSpace_spaceRestriction B S hS M.left.obj M.left.property M.hom.hom πM hπM
  let Mb := Stacks.AlgebraicGeometry.Stack.algebraicSpaceStack.{u, w} B S hS F hF
  let fb : Xb ⟶ Mb := Bicategory.InducedBicategory.mkHom f
  let s := Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS Mb
  have hs : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSeparated B S hS s := by
    let U : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
    have hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS (yoneda.obj U) :=
      Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U
    have hsepM := (algebraic_space_agreement_separated M).1 hM.2.1
    have hsep := (isSeparatedHom_iff_isSeparated_spaceRestriction B S hS U M.left.obj
      M.left.property M.hom.hom πM hπM hF).1 hsepM
    have : (Stacks.AlgebraicGeometry.Space.separatedProperty B S hS).RespectsIso :=
      (Stacks.AlgebraicGeometry.Space.separatedProperty_isStableUnderBaseChange B S hS).respectsIso
    have hrel := (Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B S hS
      (Stacks.AlgebraicGeometry.Space.separatedProperty B S hS) U F hF).1 hsep
    have hterm := (Stacks.AlgebraicGeometry.Space.isSeparated_relocalizeToYoneda_iff B S S hS hS U.hom F hF).1 hrel
    let eF : Stacks.StacksRepresentableCFG.EquivalenceOver Mb.val.val.p
        (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p :=
      Stacks.StacksRepresentableCFG.EquivalenceOver.refl _
    let eG := Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver.{u} U
    apply (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isSeparated_iff_representingMap B S hS
      F (yoneda.obj U) hF hG eF eG s).2
    have hterminal := Stacks.AlgebraicGeometry.Space.isTerminal_yoneda_obj_base B S hS
    have heq := hterminal.hom_ext
      (Stacks.AlgebraicGeometry.Stack.representingMap B S hS Mb.val _ F (yoneda.obj U) eF eG s.hom)
      (Stacks.AlgebraicGeometry.Space.toYonedaId B S hS F)
    exact heq.symm ▸ hterm
  have hcompSep : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSeparated B S hS (fb ≫ s) := by
    rw [Stacks.AlgebraicGeometry.Stack.comp_structureMorphism, ← hXeq]
    exact (isSeparated_iff.{u, w} B S hS X hXalg hAX).1 hX.2.1
  have hcompFT : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFiniteType B S hS (fb ≫ s) := by
    rw [Stacks.AlgebraicGeometry.Stack.comp_structureMorphism, ← hXeq]
    exact isFiniteType_toStacks.{u, w} B S hS X hXalg hAX hX.2.2
  change Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsProper B S hS fb
  refine ⟨Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isSeparated_of_comp_of_isSeparated_diagonal
    B S hS fb s hcompSep (Stacks.AlgebraicGeometry.Stack.isSeparated_of_isProper B S hS _ hs), ⟨?_, ?_⟩,
    ?_⟩
  · exact Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isLocallyOfFiniteType_of_comp B S hS fb s hcompFT.1
  · exact Stacks.AlgebraicGeometry.Stack.isQuasiCompactMorphism_of_comp_of_isQuasiSeparated
      B S hS fb s hcompFT.2 (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isQuasiSeparated_of_isSeparated
        B S hS hs)
  · refine ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.universallyClosed_tfae B S hS fb).out 1 2).2 ?_
    intro U g
    let Q := Stacks.AlgebraicGeometry.Stack.twoFibreProductSquareAlgebraicStacks B S hS g fb
    let ξ := Stacks.AlgebraicGeometry.Stack.representingMap B S hS _ _ (yoneda.obj U) F
      (Stacks.CategoryTheory.PresheafOfCategories.sliceElementsEquivalenceOver.{u} U)
      (Stacks.StacksRepresentableCFG.EquivalenceOver.refl _) g.hom
    let t : StackInGroupoids.Hom (schemeStack U.left.obj) (StackOver.ofAlgSpace M).X :=
      ofPresheafHom (yonedaEquiv.symm (yonedaEquiv ξ).val)
    obtain ⟨φ, ψ, hpts⟩ :=
      exists_homeomorph_baseChangePoints_to_space B hS X hXalg hAX M πM hπM p f hf U g
    let π := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t
    have hclosed := ((IsProperMorphismDMStacks.iff_stackPointsMap hX hM p).mp hp).2.2.2
      U.left.obj t
    let := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS Q.pt.val
    let := Stacks.AlgebraicGeometry.Stack.pointTopology B S hS
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, w} B S hS U).val
    let := dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack p.left t)
    let := dmFiniteTypeProperStacks.pointsTopology (schemeStack U.left.obj)
    change IsClosedMap (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS Q.fst)
    convert ψ.symm.isClosedMap.comp (hclosed.comp φ.isClosedMap) using 1
    exact funext fun x => (ψ.symm_apply_apply _).symm.trans
      (congrArg ψ.symm (hpts (stackPointsMap π)
        (fun _ a s => stackPointsMap_ofScheme_comp a π s) x))

end HodgeAtoms.Stack.StacksBridge
