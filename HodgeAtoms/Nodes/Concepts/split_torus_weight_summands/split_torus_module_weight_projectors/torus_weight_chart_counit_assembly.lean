module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear

import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_counit_decomp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_counit_eval

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] Sheaf.moduleDirectImage inducedEtaleRingedToposMorphism

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

/-- Reduction of `torusWeight_chartCounit` to the single unit-law obligation
saying that pulling back the linearization endomorphism `α` along `act.unitMap` yields `𝟙 _`. -/
theorem torusWeight_chartCounit_of_unitPullback_eq_id {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    ∀ (H : DifferentialStackModules YOver.X)
      (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
      (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
      (U : AffineEtaleChart YOver.X)
      (s : H.val.obj (op U.object))
      (v : Multiplicative (TauCeti.SplitTorus.characterGroup (Fin r)) →₀ H.val.obj (op U.object)),
      (∀ χ, v (Multiplicative.ofAdd χ) =
        ((moduleWeightProjector r Y hY H hH lin χ).val.app (op U.object)) s) →
      (dmModulePullback act.unitMap hTY hY).map
        (lin.lin.hom ≫
          (dmModulePullbackCongr hY hTY (trivialDmStackGroupAction_smul_eq_proj T Y)).hom.app H) = 𝟙 _ →
      (v.sum fun _ w => w) = s := by
  intro T YOver hTY hTTY RY act H hH lin U s v hv hlin_unit
  let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X YOver).X YOver.X :=
    groupSchemeActionProjectionPseudofunctor T.X YOver
  let pf := splitTorusProjectionFormula r YOver hY
  let α : (dmModulePullback p hY hTY).obj H ⟶ (dmModulePullback p hY hTY).obj H :=
    lin.lin.hom ≫
      (dmModulePullbackCongr hY hTY (trivialDmStackGroupAction_smul_eq_proj T Y)).hom.app H
  let δ : H ⟶ groupAlgebraSheaf YOver.X r ⊗ H :=
    dmModuleCoactionOfProjFormula r p hY hTY pf H hH α
  let e : (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hY hTY)).obj
      ((dmModulePullback p hY hTY).obj H) ≅ groupAlgebraSheaf YOver.X r ⊗ H :=
    pf.moduleProjectionIso H hH
  let a_p := dmModulePullbackAdj p hY hTY
  let a_u := dmModulePullbackAdj act.unitMap hTY hY
  -- Step 1: Express `δ(U)(s)` as the finite sum of coordinate inclusions of `v`.
  have hv_δ : ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
      v (Multiplicative.ofAdd χ) =
        ((groupAlgebraCoordApply r H χ).val.app (op U.object)) ((δ.val.app (op U.object)) s) := by
    intro χ
    rw [hv χ, moduleWeightProjector_def r Y hY H hH lin χ,
      dmModuleWeightProjectorOfProjFormula_def]
    rfl
  have hδ_sum :
      (δ.val.app (op U.object)) s =
        v.sum (fun k w =>
          (((λ_ H).inv ≫
            (groupAlgebraCoordIncl YOver.X r (Multiplicative.toAdd k) ▷ H)).val.app
              (op U.object)) w) :=
    groupAlgebraTensor_section_eq_finsupp_sum r H U.object ((δ.val.app (op U.object)) s) v hv_δ
  -- Step 2: Apply `e.inv` and rewrite each inclusion using the normalized projection formula.
  have hpf_match :=
    (moduleFormulaMatchesMonomials_iff pf).mp
      (isMonomialNormalized_moduleFormulaMatchesMonomials
        (splitTorusProjectionFormula_isMonomialNormalized r YOver hY)) H hH
  have hLHS_inv :
      (e.inv.val.app (op U.object)) ((δ.val.app (op U.object)) s) =
        ((a_p.homEquiv H ((dmModulePullback p hY hTY).obj H) α).val.app (op U.object)) s := by
    have hcomp : δ ≫ e.inv = a_p.homEquiv H ((dmModulePullback p hY hTY).obj H) α := by
      change dmModuleCoactionOfProjFormula r p hY hTY pf H hH α ≫ e.inv = _
      rw [dmModuleCoactionOfProjFormula_def, dmModuleCoaction_def, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have happ := congrArg (fun m => (m.val.app (op U.object)) s) hcomp
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using happ
  have hpush :
      ((a_p.homEquiv H ((dmModulePullback p hY hTY).obj H) α).val.app (op U.object)) s =
        v.sum (fun k w =>
          let LH := (dmModulePullback p hY hTY).obj H
          let χk : TauCeti.SplitTorus.characterGroup (Fin r) := Multiplicative.toAdd k
          let t : LH ⟶ LH :=
            (λ_ LH).inv ≫
              (splitTorusMonomialMultiplication YOver χk ▷ LH) ≫ (λ_ LH).hom
          ((a_p.homEquiv H LH t).val.app (op U.object)) w) := by
    rw [← hLHS_inv, hδ_sum, Finsupp.sum, map_sum (e.inv.val.app (op U.object)).hom, Finsupp.sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinc := hpf_match (Multiplicative.toAdd k)
    dsimp only at hinc
    rw [← Category.assoc] at hinc
    have happ := congrArg (fun m => (m.val.app (op U.object)) (v k)) hinc
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] using happ
  -- Step 3: Apply the adjunction evaluation morphism `ev : p_* (p^* H) ⟶ H` at `act.unitMap`.
  let θ : dmModulePullback p hY hTY ⋙ dmModulePullback act.unitMap hTY hY ≅ 𝟭 _ :=
    dmModulePullbackComp act.unitMap p hY hTY hY ≪≫
      dmModulePullbackCongr hY hY act.unitMap_snd ≪≫
      dmModulePullbackId hY
  obtain ⟨ev, hev⟩ := adjunction_section_eval_eq_id a_p a_u θ H
  have hα_ev : a_p.homEquiv H ((dmModulePullback p hY hTY).obj H) α ≫ ev = 𝟙 H :=
    hev α hlin_unit
  have hev_LHS :
      (ev.val.app (op U.object))
        (((a_p.homEquiv H ((dmModulePullback p hY hTY).obj H) α).val.app (op U.object)) s) = s := by
    have happ := congrArg (fun m => (m.val.app (op U.object)) s) hα_ev
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
      SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] using happ
  have hev_eq := congrArg (ev.val.app (op U.object)) hpush
  rw [hev_LHS, Finsupp.sum, map_sum (ev.val.app (op U.object)).hom] at hev_eq
  rw [Finsupp.sum]
  symm
  refine hev_eq.trans (Finset.sum_congr rfl fun k _ => ?_)
  let LH := (dmModulePullback p hY hTY).obj H
  let χk : TauCeti.SplitTorus.characterGroup (Fin r) := Multiplicative.toAdd k
  let t : LH ⟶ LH :=
    (λ_ LH).inv ≫
      (splitTorusMonomialMultiplication YOver χk ▷ LH) ≫ (λ_ LH).hom
  have ht_unit : (dmModulePullback act.unitMap hTY hY).map t = 𝟙 _ :=
    unitPullback_monomialMul_eq_id r YOver hY act.unitMap act.unitMap_fst χk LH
  have ht_ev : a_p.homEquiv H LH t ≫ ev = 𝟙 H := hev t ht_unit
  have happ := congrArg (fun m => (m.val.app (op U.object)) (v k)) ht_ev
  simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
    SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] using happ

end HodgeAtoms
