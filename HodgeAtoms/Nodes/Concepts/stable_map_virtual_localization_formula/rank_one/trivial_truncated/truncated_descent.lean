module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.Concepts.is_truncated_mixed_obstruction_descent.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.torsor_geometry
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.torsor_marking
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.truncated_arrow
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.trivial_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

/-!
# The truncated descent of the stage theories for a trivial action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "qt(" k "," r "," F ")" => stackActionQuotientForget Tor(k, r) F
  (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) (Subtype.val F))

/-- A lift of the torsor of a good pair to a mixed stage of the base lies over the base through the
structure map of the torsor. -/
theorem goodPairBaseLift_iso {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    {Q : StackOver (Spec (CommRingCat.of k))}
    (q : StackOver.Hom Q (quotientStackOver (Grp.X Tor(k, r))
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))))
    (a : EdidinGrahamStablePair (K := k) r v d)
    (b : StackInGroupoids.Hom (schemeStack a.pair.torsorObject.E.left) (a.mixed q).X)
    (hb : Nonempty ((b ≫ (StackOver.twoFibreProductSnd q a.classifying).left :
      (schemeStack a.pair.torsorObject.E.left).toSchPseudofunctor ⟶
        (schemeStack a.pair.quotient.left).toSchPseudofunctor) ≅
          schemeStackMap a.pair.torsorObject.π.left)) :
    Nonempty (@Iso ((schemeStack a.pair.torsorObject.E.left).toSchPseudofunctor ⟶
        (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (b.vcomp (a.mixed q).toBase)
        (schemeStackMap a.pair.torsorObject.E.hom)) := by
  obtain ⟨m⟩ := hb
  have h₁ : (StackOver.twoFibreProductSnd q a.classifying).left.vcomp
      (schemeStackMap a.pair.quotient.hom) = (a.mixed q).toBase :=
    Over.w (StackOver.twoFibreProductSnd q a.classifying)
  have h₂ : (schemeStackMap a.pair.torsorObject.π.left).vcomp
      (schemeStackMap a.pair.quotient.hom) = schemeStackMap a.pair.torsorObject.E.hom := by
    have := schemeStackMap_comp_eq a.pair.torsorObject.π.left a.pair.quotient.hom
    rw [Over.w a.pair.torsorObject.π] at this
    exact this.symm
  rw [← h₁, ← h₂]
  exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) m (schemeStackMap a.pair.quotient.hom)⟩

/-- For a trivial torus action, let the stage theories of a compatible family be the pullbacks of
one theory `E` along the projections to the stack. A truncated arrow which is the truncated arrow of
`E`, on an object with the descent given by the equality of the action map with the projection,
descends to that family. -/
theorem trivialAction_isTruncatedMixedObstructionDescent {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 Tor(k, r)) F F
      (trivialCoherentAction (yonedaGrp.obj Tor(k, r)) F.val) (𝟙 _) desc)
    (E : RelativePerfectObstructionTheory (OnBase F).toBase hF.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack)
    {K : DerivedCategory (DifferentialStackModules (OnBase F).X)}
    (κ : DerivedCategory.Q.obj E.resolution ≅ K)
    (ψ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (E.presentation.cotangentObject hF.1
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack))
    (hψ : κ.hom ≫ ψ = E.morphism ≫ (DerivedCategory.TStructure.t.truncGEπ (-1)).app _)
    (d : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Tor(k, r)).X
      hF.1 (trivialDmStackGroupAction Tor(k, r) F) K
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford Tor(k, r) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (h : groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase F) =
      (trivialDmStackGroupAction Tor(k, r) F).smul)
    (hd : d.descentIso = (dmEtaleDerivedTwoMorphism hF.1
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF.1) (eqToIso h)).app K)
    {v : ℤ} {r₁ r₀ : ℕ}
    (A : EdidinGrahamCompatibleObstructionTheories (absoluteEdidinGrahamMixedSpaces qt(k, r, F))
      ((trivialEquivariantDMStack F hF r).comparisons v) 0 r₁ r₀)
    (hA : A.diagram = (absoluteEdidinGrahamMixedSpaces qt(k, r, F)).inducedDiagram v
      (OnBase F).chowDimension)
    (cell : ∀ a, ((trivialActionMixedProjection r F hdesc a).left ≫ (OnBase F).toBase :
      (a.mixed qt(k, r, F)).X.toSchPseudofunctor ⟶
          (schemeStack (Spec (CommRingCat.of k))).toSchPseudofunctor) ≅
      (A.diagram.stage a).left ≫
        (a.mixed (absoluteEdidinGrahamMixedSpaces qt(k, r, F)).baseAction).toBase)
    (pull : ∀ a, E.Pullback (A.stage a) (trivialActionMixedProjection r F hdesc a).left
      (a.mixed (absoluteEdidinGrahamMixedSpaces qt(k, r, F)).baseAction).toBase (cell a)) :
    IsTruncatedMixedObstructionDescent (trivialEquivariantDMStack F hF r)
      (trivialDmStackGroupAction Tor(k, r) F) E.presentation ψ d A := by
  obtain ⟨diagram, stageBase, commonBase, stage, common, sr, cr, fp, sp⟩ := A
  dsimp only at hA cell pull
  subst hA
  refine (truncatedMixedObstructionDescent_iff (trivialEquivariantDMStack F hF r)
    (trivialDmStackGroupAction Tor(k, r) F) E.presentation ψ d _).mpr ?_
  intro a Z P U z u t cover hZ hU f
  obtain ⟨p, e, b, hb, cell₁, hP, C, cart₁, cart₂, zcot, xcot⟩ :=
    goodPairTorsorGeometry (trivialEquivariantDMStack F hF r) a (stageBase a).1
  obtain ⟨lam⟩ := principalCover_trivialProjection_iso r F hdesc a p cart₁
  obtain ⟨β⟩ := goodPairBaseLift_iso _ a b hb
  obtain ⟨O, hO, mark⟩ := exists_overlap_pulledBackMarking (X := OnBase F) cover
    (trivialActionMixedProjection r F hdesc a).left p (trivialDmStackGroupAction Tor(k, r) F)
    hF.1 hP hZ _ _ lam
    ((pull a).comparison.symm ≪≫ (dmStackDerivedPullback _ hF.1 hZ).mapIso κ) d h hd
    (a.cechActionTransition qt(k, r, F) (OnBase F) p e).val
    (a.cechActionTransition qt(k, r, F) (OnBase F) p e).property.2
  refine ⟨p, e, b, hb, cell₁, hP, O, C, cart₁, cart₂, hO, zcot _, xcot _, _, mark, ?_⟩
  exact truncatedArrow_comp u hP hU E (stage a) (pull a) cover b cell₁ p t e lam β
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) C κ ψ hψ

end HodgeAtoms
