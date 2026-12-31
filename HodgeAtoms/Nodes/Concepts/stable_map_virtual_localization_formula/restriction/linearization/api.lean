module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import all HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.api
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api

/-!
# The restricted linearization from a restricted presentation

A restricted descent and an equivariant presentation by the restricted bundles, whose
linearizations are the restricted ones, form a restricted linearization of the obstruction theory.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Transport of an isomorphism of values of two functors along an equality of objects. -/
private theorem transport_heq {C D : Type*} [Category* C] [Category* D] (P A : C ⥤ D) {U V : C}
    (e : U = V) (l : P.obj U ≅ A.obj U) :
    HEq ((P.mapIso (eqToIso e)).symm.trans (l.trans (A.mapIso (eqToIso e)))) l := by
  subst e
  apply heq_of_eq
  ext
  simp

/-- The restricted descent isomorphism of a module depends only on the module and its
isomorphism. -/
private theorem fixedModuleDescentIso_heq
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    {M M' : DifferentialStackModules X} (e : M = M')
    (δ : (dmModulePullback p hX hTX).obj M ≅ (dmModulePullback a hX hTX).obj M)
    (δ' : (dmModulePullback p hX hTX).obj M' ≅ (dmModulePullback a hX hTX).obj M') (hδ : HEq δ δ') :
    HEq (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M δ)
      (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M' δ') := by
  subst e
  rw [eq_of_heq hδ]

namespace EquivariantFixedComponentData

variable {k : Type} [Field k] {r : ℕ} {D : EquivariantFixedComponentData k r}

set_option quotPrecheck false in
/-- The split torus of rank `r` whose characters index the weights. -/
local notation "WTor" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Ring(" X ")" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The isomorphism from the restricted bundles to the derived restriction is inverse to the
comparison map. -/
theorem restrictedBundlesIso_inv (D : EquivariantFixedComponentData k r) :
    D.restrictedBundlesIso.inv =
      (Sheaf.ringedToposPullbackCochainComparison Ring(D.space.toStackOver.X) Ring(D.fixedStack.X)
        (inducedEtaleRingedToposMorphism D.fixedInclusion.left D.space.isDM.1
          D.fixedStack_isDM.1)).app D.theory.underlying.resolution :=
  rfl

/-- A restricted descent and a presentation by the restricted bundles with the restricted
linearizations give a restricted linearization of the obstruction theory. -/
theorem ActionSquares.exists_restrictedLinearization (Q : D.ActionSquares)
    (desc : D.RestrictedDescent) (hd : Q.IsRestrictedDescent desc)
    (V : D.RestrictedPresentation desc) (hB : D.IsRestrictedBundles V)
    (L : ∀ n, DmStackModuleLinearization (Spec (CommRingCat.of k)) D.torus.val.X D.space.isDM.1 D.action
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      D.theory.linearization.hTriple (D.theory.underlying.resolution.X n))
    (hneg : HEq (L (-1)).lin D.theory.linearization.linNeg.lin)
    (hzero : HEq (L 0).lin D.theory.linearization.linZero.lin)
    (hlin : ∀ n, HEq (V.lin n).lin (fixedModuleDescentIso D.fixedInclusion.left Q.onProduct
      D.ambientProjection D.action.smul D.fixedProjection D.fixedAction.smul Q.projections Q.fixing
      D.space.isDM.1 D.fixedStack_isDM.1
      (groupSchemeActionProduct_isDeligneMumford D.torus.val D.space.toStackOver D.space.isDM.1)
      (groupSchemeActionProduct_isDeligneMumford WTor D.fixedStack D.fixedStack_isDM.1)
      (D.theory.underlying.resolution.X n) (L n).lin)) :
    ∃ R : D.RestrictedLinearization, R.descent = desc ∧ R.squares = Q ∧
      R.presentation.complex = V.complex :=
  ⟨⟨Q, desc, hd, V, hB,
    (transport_heq _ _ _ _).trans ((hlin (-1)).trans (fixedModuleDescentIso_heq _ _ _ _ _ _ _ _
      _ _ _ _ (twoTermPresentation_neg D.theory.underlying).symm _ _ hneg)),
    (transport_heq _ _ _ _).trans ((hlin 0).trans (fixedModuleDescentIso_heq _ _ _ _ _ _ _ _
      _ _ _ _ (twoTermPresentation_zero D.theory.underlying).symm _ _ hzero))⟩, rfl, rfl, rfl⟩

end EquivariantFixedComponentData

end HodgeAtoms
