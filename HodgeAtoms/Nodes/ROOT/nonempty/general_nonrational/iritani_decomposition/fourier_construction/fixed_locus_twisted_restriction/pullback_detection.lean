module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_projector_equivariance
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_trivial_action
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

open scoped Classical in
/-- Orthogonal coefficients of the action detect endomorphisms after any
pullback, and the pulled action on each image is its monomial. -/
theorem bigJFixed_pullback_detection {S : Scheme.{u}} (r : ℕ)
    (Z : StackOver S) (hZ : IsDeligneMumford Z.X)
    (H : DifferentialStackModules Z.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) H)
    (e : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H))
    (ho : ∀ i k, e i ≫ e k = if i = k then e i else 0) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Z).X
    let p := groupSchemeActionProjectionPseudofunctor T.X Z
    let hP := groupSchemeActionProduct_isDeligneMumford T Z hZ
    let L := dmModulePullback p hZ hP
    let M := L.obj H
    ∀ (α : M ≅ M), (∀ i, e i = dmModuleWeightProjectorOfProjFormula r p hZ hP
      (splitTorusProjectionFormula r Z hZ) H hH α.hom i) →
    ∀ {W : StackInGroupoids.{u}} (hW : IsDeligneMumford W) (u : StackInGroupoids.Hom W P),
      let F := dmModulePullback u hP hW
      (∀ f g : F.obj M ⟶ F.obj M,
        (∀ i, f ≫ F.map (L.map (e i)) = g ≫ F.map (L.map (e i))) → f = g) ∧
      ∀ i, F.map (L.map (e i)) ≫ F.map α.hom = F.map (L.map (e i)) ≫
        F.map ((λ_ M).inv ≫ (splitTorusMonomialMultiplication Z i ▷ M) ≫ (λ_ M).hom) := by
  intro T P p hP L M α he W hW u F
  obtain ⟨h1, h2⟩ := splitTorus_weight_detection r Z hZ H hH e ho α he
  refine ⟨h2 hW u, ?_⟩
  intro i
  have : L.Additive := dmModulePullback_additive p hZ hP
  have hf : (dmModulePullback (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor) hP hP).Faithful :=
    Functor.Faithful.of_iso (dmModulePullbackId hP).symm
  have hc : L.map (e i) ≫ α.hom = α.hom ≫ L.map (e i) :=
    map_comm_of_idempotent_detection L (dmModulePullback (Pseudofunctor.StrongTrans.id
      P.toSchPseudofunctor) hP hP) e ho α.hom _ h1 (h2 hP _) i
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg F.map (hc.trans (h1 i))

end HodgeAtoms
