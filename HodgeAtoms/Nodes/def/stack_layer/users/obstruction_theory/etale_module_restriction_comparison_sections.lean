module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import Mathlib.Algebra.Category.ModuleCat.Ulift

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- There are comparison data (a sheaf of modules on the site over `V`, an isomorphism from the
restricted realization to it, and objectwise isomorphisms to the lifted chart-pullback global
sections) such that, simultaneously for the chosen data, every section is transported by the
composite isomorphism to its image under the *inverse* of the canonical comparison
`N_W ≅ f_W^* N`: pullback composition for `h_W` followed by `f_V`, then pullback congruence
along the restriction-base compatibility identifying `h_W ≫ f_V` with the chart-to-base map
`f_W` of `W`. The inverse is the direction that accepts a section of the direct pullback
`f_W^* N` (where a section of the restricted realization lives) and lands in the iterated
pullback `h_W^* f_V^* N`. Arbitrary comparison isomorphisms need not satisfy this formula. -/
@[blueprint "etale_module_restriction_comparison_sections"]
theorem etaleModuleRestrictionComparisonSections (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let M := etaleModuleRealization X Z g N hN
    ∀ (V : InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)),
      let fV := schemeChartToBase V gT
      let NV := (Scheme.Modules.pullback fV).obj N
      let hW (W : Over V) : W.left.U ⟶ V.U :=
        AlgSpace.ofScheme.preimage (W.left.chart.inv ≫ W.hom.hom.φ ≫ V.chart.hom)
      let NW (W : Over V) : W.left.U.Modules :=
        (Scheme.Modules.pullback (hW W)).obj NV
      let NV_mod (W : Over V) :
          ModuleCat.{u} (((R_sheaf.over V).obj).obj (Opposite.op W)) :=
        (ModuleCat.restrictScalars
          ((representedGlobalSectionsEvaluation W.left.U).toRingHom.comp
            (globalFunctionsMap W.left.chart.inv.hom))).obj
          ((NW W).val.obj (Opposite.op ⊤))
      ∃ (NV_sheaf : SheafOfModules.{u + 1} (R_sheaf.over V))
        (eV : M.over V ≅ NV_sheaf)
        (eW : ∀ (W : Over V),
          NV_sheaf.val.obj (Opposite.op W) ≅
            (ModuleCat.uliftFunctor.{u + 1, u}
              (((R_sheaf.over V).obj).obj (Opposite.op W))).obj (NV_mod W)),
        ∀ (W : Over V) (m : (M.over V).val.obj (Opposite.op W)),
          let compIso :
              NW W ≅ (Scheme.Modules.pullback (schemeChartToBase W.left gT)).obj N :=
            (Scheme.Modules.pullbackComp (hW W) fV).app N ≪≫
              (Scheme.Modules.pullbackCongr
                (chartRealizationRestrictionBaseCompatibility S Z
                  (Opposite.op V) (Opposite.op W.left) W.hom.op gT)).app N
          ((eW W).hom.hom ((eV.hom.val.app (Opposite.op W)).hom m)).down =
            (compIso.inv.app ⊤) m.down := by
  dsimp only
  intro V
  refine ⟨(etaleModuleRealization X Z g N hN).over V, Iso.refl _, fun W => ?_, fun W m => ?_⟩
  · let S := (ofAlgSpace X).toSchPseudofunctor
    let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
      ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
    let fV := schemeChartToBase V gT
    let hW : W.left.U ⟶ V.U :=
      AlgSpace.ofScheme.preimage (W.left.chart.inv ≫ W.hom.hom.φ ≫ V.chart.hom)
    let ringHom :=
      ((representedGlobalSectionsEvaluation W.left.U).toRingHom.comp
        (globalFunctionsMap W.left.chart.inv.hom))
    let compIso :=
      (Scheme.Modules.pullbackComp hW fV).app N ≪≫
        (Scheme.Modules.pullbackCongr
          (chartRealizationRestrictionBaseCompatibility S Z
            (Opposite.op V) (Opposite.op W.left) W.hom.op gT)).app N
    haveI : IsIso (compIso.inv.val.app (Opposite.op ⊤)) := by
      refine ⟨?_⟩
      refine ⟨compIso.hom.val.app (Opposite.op ⊤), ?_, ?_⟩
      · set_option backward.isDefEq.respectTransparency false in
        rw [← PresheafOfModules.comp_app, ← SheafOfModules.comp_val, Iso.inv_hom_id,
          SheafOfModules.id_val, PresheafOfModules.id_app]
      · set_option backward.isDefEq.respectTransparency false in
        rw [← PresheafOfModules.comp_app, ← SheafOfModules.comp_val, Iso.hom_inv_id,
          SheafOfModules.id_val, PresheafOfModules.id_app]
    exact (ModuleCat.uliftFunctor.{u + 1, u}
        (((R_sheaf.over V).obj).obj (Opposite.op W))).mapIso
      ((ModuleCat.restrictScalars ringHom).mapIso
        (asIso (compIso.inv.val.app (Opposite.op ⊤))))
  · dsimp [ModuleCat.uliftFunctor, Iso.refl, SheafOfModules.id_val, PresheafOfModules.id_app]
    rfl

end HodgeAtoms.Stack
