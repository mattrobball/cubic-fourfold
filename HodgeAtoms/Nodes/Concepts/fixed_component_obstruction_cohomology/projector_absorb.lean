module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction

import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.monomial_one
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projection_summand
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.group_algebra_coord_retract

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

variable {S : Scheme.{u}} (r : ℕ)
  (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
  (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
  {K M : DerivedCategory.{u + 1}
    (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
  (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
    (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
    (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
    (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
      (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))

/-- The derived pullback functor along the projection `T ×_S Y → Y` for the trivial action
of the rank-`r` split torus, packaged as a pure transparent renaming of
`dmStackDerivedPullback` so that statements applying it elaborate cheaply. -/
noncomputable abbrev trivialActionDescentPullback :
    DerivedCategory.{u + 1}
        (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) ⥤
      DerivedCategory.{u + 1}
        (DifferentialStackModules (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X) :=
  dmStackDerivedPullback
    (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩)
    hY
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
      ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
       (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)

/-- A map out of `K` fixed by the descent automorphism attached to `desc` is fixed by the
weight-one derived projector. -/
theorem derivedWeightProjector_one_absorb (hM : IsDmSmallQcoh hY M) (f : K ⟶ M)
    (h : (trivialActionDescentAut r Y hY K desc).hom ≫
          (trivialActionDescentPullback r Y hY).map f =
        (trivialActionDescentPullback r Y hY).map f) :
    derivedWeightProjector r Y hY K desc 1 ≫ f = f := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  let φp := inducedEtaleRingedToposMorphism p hY hTY
  let Lp := dmStackDerivedPullback p hY hTY
  let Rp := unboundedTotalDirectImage φp
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction
    (structureSheafCommRing YOver.X.toSchPseudofunctor)
    (structureSheafCommRing (groupSchemeActionProduct T.X Y').X.toSchPseudofunctor) φp).derivedAdj
  let F := DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0
  let v := HodgeAtoms.Stack.etaleDerivedTensorUnitIso YOver.X
  let j := v.hom ≫ F.map (groupAlgebraCoordIncl YOver.X r 1)
  let q := F.map (groupAlgebraCoordProj YOver.X r 1) ≫ v.inv
  have hone : splitTorusMonomialMultiplication Y'
      (1 : TauCeti.SplitTorus.characterGroup (Fin r)) = 𝟙 _ := by
    simpa using splitTorusMonomialMultiplication_one (S := S) Y'
  have hjq : j ≫ q = 𝟙 _ := by
    have := derivedGroupAlgebraUnitRetraction YOver.X r 1
    simpa only [j, q, F, v, Category.assoc] using this
  have h' : (trivialActionDescentAut r Y hY K desc).hom ≫ Lp.map f = Lp.map f := h
  have hCoact : derivedWeightCoaction r Y hY K desc ≫ Rp.map (Lp.map f) =
      f ≫ adj.homEquiv M (Lp.obj M) (𝟙 _) := by
    rw [derivedWeightCoaction_def r Y hY K desc]
    dsimp only []
    refine (adj.homEquiv_naturality_right _ _).symm.trans ?_
    refine Eq.trans ?_ (adj.homEquiv_naturality_left f (𝟙 (Lp.obj M)))
    exact congrArg (adj.homEquiv K (Lp.obj M)) (h'.trans (Category.comp_id _).symm)
  have hProj : Rp.map (Lp.map f) ≫ (splitTorusDerivedProjectionIso r Y' hY M hM).hom =
      (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom ≫
        (f ⊗ₘ 𝟙 (F.obj (groupAlgebraSheaf YOver.X r))) := by
    rw [splitTorusDerivedProjectionIso_eq r Y' hY M hM,
      splitTorusDerivedProjectionIso_eq r Y' hY K desc.quasicoherent]
    exact StackProjectionFormulaData.derivedProjectionIso_natural
      (splitTorusProjectionFormula r Y' hY) desc.quasicoherent hM f
  have hTail : (f ⊗ₘ 𝟙 (F.obj (groupAlgebraSheaf YOver.X r))) ≫ (𝟙 M ⊗ₘ q) ≫ (ρ_ M).hom =
      (𝟙 K ⊗ₘ q) ≫ (ρ_ K).hom ≫ f := by
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
    have h1 : (ρ_ K).hom ≫ f =
        (f ⊗ₘ 𝟙 (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules YOver.X)))) ≫ (ρ_ M).hom := by
      rw [MonoidalCategory.tensorHom_id]
      exact (MonoidalCategory.rightUnitor_naturality f).symm
    rw [h1, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  have hUnit : adj.homEquiv M (Lp.obj M) (𝟙 _) ≫
      (splitTorusDerivedProjectionIso r Y' hY M hM).hom = (ρ_ M).inv ≫ (M ◁ j) := by
    have e := inc_comp_splitTorusDerivedProjectionIso_inv r Y' hY M hM 1
    dsimp only [] at e
    rw [hone, derivedUnitAction_id] at e
    refine (Iso.eq_comp_inv (splitTorusDerivedProjectionIso r Y' hY M hM)).1 ?_
    exact e.symm.trans (Category.assoc _ _ _).symm
  have hEnd : (ρ_ M).inv ≫ (M ◁ j) ≫ (𝟙 M ⊗ₘ q) ≫ (ρ_ M).hom = 𝟙 M := by
    rw [MonoidalCategory.id_tensorHom, ← Category.assoc (M ◁ j), ← MonoidalCategory.whiskerLeft_comp,
      hjq, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]
  rw [derivedWeightProjector_def r Y hY K desc 1]
  change (derivedWeightCoaction r Y hY K desc ≫
      (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom ≫
      (𝟙 K ⊗ₘ q) ≫ (ρ_ K).hom) ≫ f = f
  rw [Category.assoc, Category.assoc, Category.assoc, ← hTail, ← Category.assoc _ (f ⊗ₘ _),
    ← hProj, Category.assoc, ← Category.assoc (derivedWeightCoaction r Y hY K desc), hCoact,
    Category.assoc, ← Category.assoc (adj.homEquiv M (Lp.obj M) (𝟙 _)), hUnit, Category.assoc,
    hEnd, Category.comp_id]

end HodgeAtoms
