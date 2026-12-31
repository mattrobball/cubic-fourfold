module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.coordinateIsogeny
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedInclusion
public import HodgeAtoms.Nodes.Concepts.equivariant_fixed_component_data_public.fixedStack_isDM
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.mkSplitTorusWeightSummandsObjData
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

set_option quotPrecheck false in
/-- The split torus of rank `r` whose characters index the weights. -/
local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

local notation "Ring(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The derived restriction of the obstruction complex to the component. -/
def restrictedComplex : DerivedCategory (DifferentialStackModules D.fixedStack.X) :=
  (dmStackDerivedPullback D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1).obj D.theory.E

/-- Module pullback along the inclusion of the component is additive. -/
theorem fixedModulePullback_additive :
    (Sheaf.modulePullback Ring(D.space.toStackOver.X) Ring(D.fixedStack.X)
      (inducedEtaleRingedToposMorphism D.fixedInclusion.left D.space.isDM.1
        D.fixedStack_isDM.1)).Additive :=
  (Sheaf.modulePullback_preserves_kflat_and_quasi_iso.{1} _ _ _).choose

/-- The termwise restriction of the complex of bundles to the component. -/
def restrictedBundles : CochainComplex (DifferentialStackModules D.fixedStack.X) ℤ :=
  letI := D.fixedModulePullback_additive
  ((Sheaf.modulePullback Ring(D.space.toStackOver.X) Ring(D.fixedStack.X)
      (inducedEtaleRingedToposMorphism D.fixedInclusion.left D.space.isDM.1
        D.fixedStack_isDM.1)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
    D.theory.underlying.resolution

/-- The restricted bundles represent the derived restriction. -/
def restrictedBundlesIso :
    DerivedCategory.Q.obj D.restrictedBundles ≅ D.restrictedComplex :=
  haveI : IsIso ((Sheaf.ringedToposPullbackCochainComparison Ring(D.space.toStackOver.X)
      Ring(D.fixedStack.X) (inducedEtaleRingedToposMorphism D.fixedInclusion.left
        D.space.isDM.1 D.fixedStack_isDM.1)).app D.theory.underlying.resolution) := by
    have hGE := D.theory.underlying.boundedBelow
    have hLE := D.theory.underlying.boundedAbove
    refine boundedFiniteLocallyFreeCochainComparisonIso.{1} _ _ _ _ (-1) 0 ?_ ?_
    · rintro n (hn | hn)
      · exact D.theory.underlying.resolution.isZero_of_isStrictlyGE (-1) n hn
      · exact D.theory.underlying.resolution.isZero_of_isStrictlyLE 0 n hn
    · exact fun n h₁ h₂ => D.theory.underlying.finiteLocallyFreeAt n h₁ h₂
  (asIso ((Sheaf.ringedToposPullbackCochainComparison Ring(D.space.toStackOver.X)
    Ring(D.fixedStack.X) (inducedEtaleRingedToposMorphism D.fixedInclusion.left
      D.space.isDM.1 D.fixedStack_isDM.1)).app D.theory.underlying.resolution)).symm

/-- The trivial action of the split torus of rank `r` on the component. -/
abbrev fixedAction := trivialDmStackGroupAction WTor D.inclusion.stack

/-- The projection of the action product of the component. -/
abbrev fixedProjection : StackInGroupoids.Hom
    (groupSchemeActionProduct (WTor).X D.fixedStack).X D.fixedStack.X :=
  groupSchemeActionProjectionPseudofunctor (WTor).X D.fixedStack

/-- The projection of the action product of `X`. -/
abbrev ambientProjection : StackInGroupoids.Hom
    (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X D.space.toStackOver.X :=
  groupSchemeActionProjectionPseudofunctor D.torus.val.X D.space.toStackOver

set_option genInjectivity false in
set_option genSizeOf false in
/-- The inclusion of the component as a map of action groupoids over the isogeny: a map of
action products with the squares of the projections and of the actions. The square of the
actions is given by the fixing isomorphisms. -/
@[blueprint "fixed_component_action_squares"]
structure ActionSquares where
  /-- The map of action products. -/
  onProduct : StackInGroupoids.Hom (groupSchemeActionProduct (WTor).X D.fixedStack).X
    (groupSchemeActionProduct D.torus.val.X D.space.toStackOver).X
  onProduct_group : Pseudofunctor.StrongTrans.vcomp onProduct
      (actFst (G := D.torus.val.X) D.space.toStackOver.toBase) =
    Pseudofunctor.StrongTrans.vcomp (actFst (G := (WTor).X) D.fixedStack.toBase)
      D.coordinateIsogeny
  /-- The square of projections. -/
  projections : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct (WTor).X D.fixedStack).X.toSchPseudofunctor)
      (G := D.space.toStackOver.X.toSchPseudofunctor))
    (Pseudofunctor.StrongTrans.vcomp D.fixedProjection D.fixedInclusion.left)
    (Pseudofunctor.StrongTrans.vcomp onProduct D.ambientProjection)
  /-- The square of actions. -/
  fixing : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (groupSchemeActionProduct (WTor).X D.fixedStack).X.toSchPseudofunctor)
      (G := D.space.toStackOver.X.toSchPseudofunctor))
    (Pseudofunctor.StrongTrans.vcomp D.fixedAction.smul D.fixedInclusion.left)
    (Pseudofunctor.StrongTrans.vcomp onProduct D.action.smul)

/-- Descent data of the restricted complex for the trivial action. -/
abbrev RestrictedDescent := EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (WTor).X
    D.fixedStack_isDM.1 D.fixedAction D.restrictedComplex (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
    (smallEtaleHasDerivedCategory _) (groupSchemeActionTriple_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1) (smallEtaleHasDerivedCategory _)

/-- Equivariant vector-bundle presentations of the restricted complex. -/
abbrev RestrictedPresentation (descent : D.RestrictedDescent) :=
  EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
    (hDerivedTriple := smallEtaleHasDerivedCategory _) D.fixedStack_isDM.1 D.fixedAction
    (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1) (groupSchemeActionTriple_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1) D.restrictedComplex descent

variable {D} in
/-- A descent of the restricted complex is the restriction of the descent on `X`. -/
@[no_expose] def ActionSquares.IsRestrictedDescent (Q : D.ActionSquares) (descent : D.RestrictedDescent) :
    Prop :=
  descent.descentIso =
    fixedObstructionDescentIso D.fixedInclusion.left Q.onProduct D.ambientProjection
      D.action.smul D.fixedProjection D.fixedAction.smul Q.projections Q.fixing
      D.space.isDM.1 D.fixedStack_isDM.1 (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1) (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
      D.theory.E D.theory.sourceDescent.descentIso

variable {D} in
/-- A presentation of the restricted complex is the one by the restricted bundles. -/
def IsRestrictedBundles {descent : D.RestrictedDescent} (V : D.RestrictedPresentation descent) :
    Prop :=
  V.complex = D.restrictedBundles ∧ HEq V.iso D.restrictedBundlesIso

variable {D} in
/-- The two linearizations of a presentation by the restricted bundles are, after
transport along the bundle identifications in `hBundles`, the restrictions of those
on `X`. The hypothesis `hBundles` is essential: a general equivariant presentation
of the derived restriction (for example one differing by an equivariant contractible
summand) need not have the termwise restricted bundles, so its linearizations have
no common source or target with the restricted ambient ones until they are
transported along such identifications. -/
@[no_expose] def ActionSquares.IsRestrictedBundleLinearization (Q : D.ActionSquares)
    {descent : D.RestrictedDescent} (V : D.RestrictedPresentation descent)
    (hBundles : D.IsRestrictedBundles V) : Prop :=
  let eNeg : V.complex.X (-1) = D.restrictedBundles.X (-1) :=
    congrArg (fun C : CochainComplex (DifferentialStackModules D.fixedStack.X) ℤ =>
      C.X (-1)) hBundles.1
  let eZero : V.complex.X 0 = D.restrictedBundles.X 0 :=
    congrArg (fun C : CochainComplex (DifferentialStackModules D.fixedStack.X) ℤ =>
      C.X 0) hBundles.1
  HEq (((dmModulePullback D.fixedProjection D.fixedStack_isDM.1
          (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)).mapIso (eqToIso eNeg)).symm.trans
        ((V.lin (-1)).lin.trans
          ((dmModulePullback D.fixedAction.smul D.fixedStack_isDM.1
            (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)).mapIso (eqToIso eNeg))))
      (fixedModuleDescentIso D.fixedInclusion.left Q.onProduct D.ambientProjection
        D.action.smul D.fixedProjection D.fixedAction.smul Q.projections Q.fixing
        D.space.isDM.1 D.fixedStack_isDM.1 (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1) (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
        D.theory.underlying.twoTermPresentation.neg D.theory.linearization.linNeg.lin) ∧
    HEq (((dmModulePullback D.fixedProjection D.fixedStack_isDM.1
          (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)).mapIso (eqToIso eZero)).symm.trans
        ((V.lin 0).lin.trans
          ((dmModulePullback D.fixedAction.smul D.fixedStack_isDM.1
            (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)).mapIso (eqToIso eZero))))
      (fixedModuleDescentIso D.fixedInclusion.left Q.onProduct D.ambientProjection
        D.action.smul D.fixedProjection D.fixedAction.smul Q.projections Q.fixing
        D.space.isDM.1 D.fixedStack_isDM.1 (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1) (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
        D.theory.underlying.twoTermPresentation.zero D.theory.linearization.linZero.lin)

set_option genInjectivity false in
set_option genSizeOf false in
/-- The equivariance of the obstruction theory, pulled back along the isogeny and restricted
to the component: the squares of action groupoids, the restricted descent of the complex, and
the equivariant presentation by the restricted bundles with the restricted linearizations. -/
@[blueprint "fixed_component_restricted_linearization"]
structure RestrictedLinearization where
  squares : D.ActionSquares
  descent : D.RestrictedDescent
  isRestrictedDescent : squares.IsRestrictedDescent descent
  presentation : D.RestrictedPresentation descent
  isRestrictedBundles : IsRestrictedBundles presentation
  isRestrictedLinearization : squares.IsRestrictedBundleLinearization presentation
    isRestrictedBundles


end EquivariantFixedComponentData

end HodgeAtoms
