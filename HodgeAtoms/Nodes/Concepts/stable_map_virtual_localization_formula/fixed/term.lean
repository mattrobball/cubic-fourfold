module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_restricted_virtual_localization_term
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.restricted_differentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076»
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.resolution_linearization
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.linearization_term
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.bundles
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.resolution
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.linearization.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api

/-!
# The absolute localization term of a fixed component

Coherent cells for the inclusion of a fixed component restrict the obstruction theory with its
equivariant presentation, and then the absolute localization term exists.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.EquivariantFixedComponentData

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))

/-- Coherent cells for the inclusion of the component restrict the obstruction theory with its
equivariant presentation: every restricted descent underlies a restricted linearization whose bundles
vanish outside degrees `-1` and `0`. -/
theorem exists_restrictedLinearization_of_cells (Q : D.ActionSquares)
    (hh : StackInGroupoids.Hom (tripDom (G := (WTor).X) D.fixedStack.toBase)
      (tripDom (G := D.torus.val.X) D.space.toStackOver.toBase))
    {cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁}
    (C : CoherentActionCells (i := D.fixedInclusion.left) (h := Q.onProduct) (hh := hh)
      (uF := D.fixedAction.unitMap) (uX := D.action.unitMap)
      (d₀ := D.action.faceDrop) (d₁ := D.action.mulWhisker)
      (d₂ := D.action.assoc.vcomp D.action.actWhisker)
      (e₀ := D.fixedAction.faceDrop) (e₁ := D.fixedAction.mulWhisker)
      (e₂ := D.fixedAction.assoc.vcomp D.fixedAction.actWhisker)
      Q.projections Q.fixing cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁)
    (desc : D.RestrictedDescent) (hd : Q.IsRestrictedDescent desc) :
    ∃ R : D.RestrictedLinearization, R.descent = desc ∧ R.squares = Q ∧
      ∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (R.presentation.complex.X l) := by
  have hz := obstructionResolution_isZero D.theory.underlying
  have hfree := obstructionResolution_isFiniteLocallyFree D.theory.underlying
  have hadd := dmModulePullback_additive D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1
  obtain ⟨L, hneg, hzero, hdL, hc⟩ := exists_resolutionLinearization
    (S := Spec (CommRingCat.of k)) (G := D.torus.val.X) (X := D.space.toStackOver.X)
    (toBase := D.space.toStackOver.toBase) (act := D.action)
    (hP := groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver
      D.space.isDM.1)
    D.theory.underlying
    D.theory.linearization D.theory.sourceDescent D.theory.presentationSquare
  obtain ⟨W, hW, hlin, hiso⟩ := exists_restrictedPresentation
    (S := Spec (CommRingCat.of k)) (G := (WTor).X) (H := D.torus.val.X)
    (F := D.fixedStack.X) (X := D.space.toStackOver.X)
    (toBaseF := D.fixedStack.toBase) (toBase := D.space.toStackOver.toBase)
    D.fixedStack_isDM.1 D.space.isDM.1
    D.fixedAction D.action
    (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
    (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
    (groupSchemeActionTriple_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
    D.theory.linearization.hTriple (trivialDmStackGroupAction_smul_eq_proj WTor D.inclusion.stack)
    D.fixedInclusion.left Q.onProduct hh Q.projections Q.fixing cu c₀ c₁ c₂ C
    D.theory.underlying.resolution (-1) 0 hz hfree D.theory.sourceDescent L hdL hc desc
    ((ActionSquares.isRestrictedDescent_iff Q desc).mp hd)
  have := D.fixedModulePullback_additive
  have hB : D.IsRestrictedBundles W := restrictedComplex_heq
    (X := D.space.toStackOver.X) (F := D.fixedStack.X) (C := W.complex)
    D.fixedInclusion.left D.space.isDM.1
    D.fixedStack_isDM.1 D.theory.underlying.resolution W.iso hW hiso D.restrictedBundlesIso
    D.restrictedBundlesIso_inv
  obtain ⟨R, hR, hQ, hV⟩ := Q.exists_restrictedLinearization desc hd W hB L hneg hzero hlin
  refine ⟨R, hR, hQ, fun l h₁ h₀ => ?_⟩
  rw [hV, hW]
  exact (dmModulePullback D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1).map_isZero
    (hz l (by omega))

/-- Coherent cells for the inclusion of the component give the absolute localization term of every
restricted descent. -/
theorem exists_absoluteTerm_of_cells (Q : D.ActionSquares)
    (hh : StackInGroupoids.Hom (tripDom (G := (WTor).X) D.fixedStack.toBase)
      (tripDom (G := D.torus.val.X) D.space.toStackOver.toBase))
    {cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁}
    (C : CoherentActionCells (i := D.fixedInclusion.left) (h := Q.onProduct) (hh := hh)
      (uF := D.fixedAction.unitMap) (uX := D.action.unitMap)
      (d₀ := D.action.faceDrop) (d₁ := D.action.mulWhisker)
      (d₂ := D.action.assoc.vcomp D.action.actWhisker)
      (e₀ := D.fixedAction.faceDrop) (e₁ := D.fixedAction.mulWhisker)
      (e₂ := D.fixedAction.assoc.vcomp D.fixedAction.actWhisker)
      Q.projections Q.fixing cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁)
    (desc : D.RestrictedDescent) (hd : Q.IsRestrictedDescent desc)
    (hi : Stack.IsClosedImmersion D.fixedInclusion.left)
    (n : D.DifferentialsLinearization) (hn : Q.IsRestrictedDifferentials n)
    (qn : SheafOfModules.isQuasicoherent
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing D.fixedStack.X.toSchPseudofunctor))
      D.restrictedDifferentials)
    (u : dmConormalModule D.fixedInclusion.left D.space.isDM.1 D.fixedStack_isDM.1 ≅
      moduleMovingSubsheaf r D.inclusion.stack D.fixedStack_isDM.1 D.restrictedDifferentials qn n)
    (hu : u.hom ≫ moduleMovingSubsheafInclusion r D.inclusion.stack D.fixedStack_isDM.1
        D.restrictedDifferentials qn n =
      dmConormalDifferential D.fixedStack_isDM.1 D.space.isDM.1
        (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))) D.fixedInclusion.left
        D.space.toStackOver.toBase) :
    ∃ x, AbsoluteRestrictedVirtualLocalizationTerm r D.inclusion.stack D.inclusion.isDM
      D.space.isDM.1 (schemeStack_isDeligneMumford (Spec (CommRingCat.of k))).isAlgebraicStack
      D.fixedInclusion D.theory.underlying.presentation D.theory.underlying.morphism desc
      (trivialEquivariantDMStack D.inclusion.stack D.inclusion.isDM r) x := by
  obtain ⟨R, hR, hQ, hV⟩ := D.exists_restrictedLinearization_of_cells Q hh C desc hd
  subst hQ
  subst hR
  exact D.exists_absoluteTerm_of_restrictedLinearization R hV hi n hn qn u hu

end HodgeAtoms.EquivariantFixedComponentData
