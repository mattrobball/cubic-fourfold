module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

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

/-- Naturality of the derived weight-`χ` projector under equivariant derived morphisms. -/
theorem derivedWeightProjector_naturality {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {K₁ K₂ : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (desc₁ : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K₁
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
    (desc₂ : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K₂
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
    (f : K₁ ⟶ K₂)
    (heq : IsEquivariantDerivedHom hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) desc₁ desc₂ f)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    f ≫ derivedWeightProjector r Y hY K₂ desc₂ χ =
      derivedWeightProjector r Y hY K₁ desc₁ χ ≫ f := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  let φp := inducedEtaleRingedToposMorphism p hY hTY
  let Lp := dmStackDerivedPullback p hY hTY
  let Rp := unboundedTotalDirectImage φp
  let qχ := (DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0).map
      (groupAlgebraCoordProj YOver.X r χ) ≫
    (HodgeAtoms.Stack.etaleDerivedTensorUnitIso YOver.X).inv
  rw [isEquivariantDerivedHom_iff] at heq
  have hEQ := dmStackDerivedPullbackEqualityAppIso_naturality
    (trivialDmStackGroupAction T Y).smul p (trivialDmStackGroupAction_smul_eq_proj T Y)
    hY hTY f
  have hAut₂ : (trivialActionDescentAut r Y hY K₂ desc₂).hom =
      desc₂.descentIso.hom ≫
        (dmStackDerivedPullbackEqualityAppIso (trivialDmStackGroupAction T Y).smul p
          (trivialDmStackGroupAction_smul_eq_proj T Y) hY hTY K₂).hom := by
    rw [trivialActionDescentAut_def r Y hY K₂ desc₂]
    simp only [Iso.trans_hom]
    rfl
  have hAut₁ : (trivialActionDescentAut r Y hY K₁ desc₁).hom =
      desc₁.descentIso.hom ≫
        (dmStackDerivedPullbackEqualityAppIso (trivialDmStackGroupAction T Y).smul p
          (trivialDmStackGroupAction_smul_eq_proj T Y) hY hTY K₁).hom := by
    rw [trivialActionDescentAut_def r Y hY K₁ desc₁]
    simp only [Iso.trans_hom]
    rfl
  have hAut : Lp.map f ≫ (trivialActionDescentAut r Y hY K₂ desc₂).hom =
      (trivialActionDescentAut r Y hY K₁ desc₁).hom ≫ Lp.map f := by
    rw [hAut₂, hAut₁, ← Category.assoc, heq, Category.assoc, hEQ, Category.assoc]
  have hCoact : f ≫ derivedWeightCoaction r Y hY K₂ desc₂ =
      derivedWeightCoaction r Y hY K₁ desc₁ ≫ Rp.map (Lp.map f) := by
    rw [derivedWeightCoaction_def r Y hY K₂ desc₂, derivedWeightCoaction_def r Y hY K₁ desc₁]
    dsimp only []
    exact Adjunction.homEquiv_naturality_left_square _ f _ _ _ hAut
  have hProj : Rp.map (Lp.map f) ≫
        (splitTorusDerivedProjectionIso r Y' hY K₂ desc₂.quasicoherent).hom =
      (splitTorusDerivedProjectionIso r Y' hY K₁ desc₁.quasicoherent).hom ≫
        (f ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0).obj
          (groupAlgebraSheaf YOver.X r))) := by
    rw [splitTorusDerivedProjectionIso_eq r Y' hY K₂ desc₂.quasicoherent,
      splitTorusDerivedProjectionIso_eq r Y' hY K₁ desc₁.quasicoherent]
    exact StackProjectionFormulaData.derivedProjectionIso_natural
      (splitTorusProjectionFormula r Y' hY) desc₁.quasicoherent desc₂.quasicoherent f
  have hTail : (f ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0).obj
        (groupAlgebraSheaf YOver.X r))) ≫ (𝟙 K₂ ⊗ₘ qχ) ≫ (ρ_ K₂).hom =
      (𝟙 K₁ ⊗ₘ qχ) ≫ (ρ_ K₁).hom ≫ f := by
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
    have h1 : (ρ_ K₁).hom ≫ f =
        (f ⊗ₘ 𝟙 (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules YOver.X)))) ≫ (ρ_ K₂).hom := by
      rw [MonoidalCategory.tensorHom_id]
      exact (MonoidalCategory.rightUnitor_naturality f).symm
    rw [h1, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, Category.comp_id]
  rw [derivedWeightProjector_def r Y hY K₂ desc₂ χ,
    derivedWeightProjector_def r Y hY K₁ desc₁ χ]
  change f ≫ derivedWeightCoaction r Y hY K₂ desc₂ ≫
      (splitTorusDerivedProjectionIso r Y' hY K₂ desc₂.quasicoherent).hom ≫
      (𝟙 K₂ ⊗ₘ qχ) ≫ (ρ_ K₂).hom =
    (derivedWeightCoaction r Y hY K₁ desc₁ ≫
      (splitTorusDerivedProjectionIso r Y' hY K₁ desc₁.quasicoherent).hom ≫
      (𝟙 K₁ ⊗ₘ qχ) ≫ (ρ_ K₁).hom) ≫ f
  rw [← Category.assoc f, hCoact, Category.assoc, ← Category.assoc (Rp.map (Lp.map f)),
    hProj, Category.assoc, hTail, Category.assoc, Category.assoc, Category.assoc]

end HodgeAtoms
