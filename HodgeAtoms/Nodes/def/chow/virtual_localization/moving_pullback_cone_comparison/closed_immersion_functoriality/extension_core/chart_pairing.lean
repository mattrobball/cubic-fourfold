module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_representative
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.dual_pairing
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_sections
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.carrier_dual
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.chart_sections_of_basis
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped Classical
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_chartPairing {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (B : StackFiniteLocallyFreeModule X)
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ P.neg.dual)
    (W' : RelativeConeEmbeddingChart p) [IsAffine W'.U] :
  let Z := (normalSheafChartEtaleObject W').object
  ∃ l : P.neg.val.obj (op Z) ≃+ Module.Dual Γ(W'.U, ⊤) (B.carrier.val.obj (op W'.point)),
    (∀ (r : Γ(W'.U, ⊤)) v, l (chartRingSection X Z
      ((representedGlobalSectionsEvaluation W'.U).symm r) • v) = r • l v) ∧
    ∀ (v : P.neg.val.obj (op Z))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier Z))
      (a : Γ(W'.U, ⊤)),
      evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) P.neg Z v
        (dual.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection B (op Z) t)) =
          chartRingSection X Z ((representedGlobalSectionsEvaluation W'.U).symm a) →
      l v (t.1 (Functor.elementsMk Z.V.obj (op W'.U) (𝟙 W'.U))) = a := by
  intro Z
  let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom
  let B' := stackFiniteLocallyFree_dual B
  let M := R.obj (stackFiniteLocallyFree_toEtale B)
  let N := R.obj (stackFiniteLocallyFree_toEtale B')
  obtain ⟨u,hu⟩ := coneSpecialization_dualTranspose P.neg P.neg M P.neg_locallyFree (Iso.refl _) dual
  obtain ⟨d,q,hq,hd⟩ := coneSpecialization_etalePairing hX B
  obtain ⟨b,bs,hb⟩ := coneSpecialization_chartSections hX B' W'
  obtain ⟨c,hc⟩ := coneSpecialization_carrierDual B W'.point
  let a : P.neg ≅ N := u ≪≫ d.symm
  let e : ↥(P.neg.val.obj (op Z)) ≃+ ↥(N.val.obj (op Z)) :=
    { toFun := a.hom.val.app (op Z)
      invFun := a.inv.val.app (op Z)
      left_inv := fun v => congrArg (fun f => f.val.app (op Z) v) a.hom_inv_id
      right_inv := fun v => congrArg (fun f => f.val.app (op Z) v) a.inv_hom_id
      map_add' := map_add _ }
  refine ⟨(e.trans b).trans c.toAddEquiv, ?_, ?_⟩
  · intro r v
    let z := chartRingSection X Z ((representedGlobalSectionsEvaluation W'.U).symm r)
    have he : e (z • v) = z • e v := map_smul (a.hom.val.app (op Z)).hom z v
    change c (b (e (z • v))) = r • c (b (e v))
    rw [he, bs, map_smul]
  intro v t r h
  obtain ⟨s,hs⟩ := (stackFiniteLocallyFree_toEtaleSection_bijective B' (op Z)).surjective (e v)
  have hds : d.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection B' (op Z) s) =
      u.hom.val.app (op Z) v := by
    rw [hs]
    exact congrArg (fun f => f.val.app (op Z) v)
      (show a.hom ≫ d.hom = u.hom by simp [a])
  have H := hd Z s t
  rw [hds, hu, ← chartRingSection_eq] at H
  have Hq := (chartRingSection_bijective X Z).1 (H.symm.trans h)
  let j := Functor.elementsMk Z.V.obj (op W'.U) (𝟙 W'.U)
  change c (b (e v)) (t.1 j) = r
  rw [← hs, hb, hc]
  exact (hq Z s t j).symm.trans ((representedGlobalSectionsEvaluation_apply W'.U (q Z s t)).symm.trans
    ((congrArg (representedGlobalSectionsEvaluation W'.U) Hq).trans
      ((representedGlobalSectionsEvaluation W'.U).apply_symm_apply r)))
end HodgeAtoms.Stack
