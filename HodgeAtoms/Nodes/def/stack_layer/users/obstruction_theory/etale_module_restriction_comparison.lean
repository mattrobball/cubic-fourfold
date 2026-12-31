module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison_data
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison_restrictions
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison_sections

/-!
# Restriction of the étale module realization to a scheme object

New-layer restatement (algebraic spaces are TauCeti's `AlgSpace`, any universe `u`) of the old
`etaleModuleRestrictionComparison` (stated there over `Spec ℂ` at universe 0; nothing in it uses
the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic space `X`, a scheme `Z`, a morphism `g : X ⟶ Z` and a quasi-coherent
`O_Z`-module `N`, let `M` be the étale module realization of `N` on the scheme-object étale site of
`X`. For every scheme object `V` (chart `U_V`, chart-to-base map `f_V : U_V ⟶ Z`), the pullback
`N_V = f_V^* N` is quasi-coherent and there are a sheaf of modules `N_V'` on the site over `V`, an
isomorphism `M|_V ≅ N_V'`, and for each `W ⟶ V` an isomorphism of `N_V'(W)` with the (lifted)
global sections of the pullback of `N_V` along the chart map `U_W ⟶ U_V`, such that `M|_V` is
quasi-coherent, the restriction maps of `N_V'` are the pullback-pushforward adjunction maps
composed with the canonical pullback-composition isomorphisms, and the composite of the two
isomorphisms is the canonical identification of `M(W)` with the global sections of the pullback of
`N` along `U_W ⟶ Z`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.etale_module_restriction_comparison"]
theorem etaleModuleRestrictionComparison (X : AlgSpace.{u}) (Z : Scheme.{u})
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
      ∃ (hNV : NV.IsQuasicoherent)
        (NV_sheaf : SheafOfModules.{u + 1} (R_sheaf.over V))
        (eV : M.over V ≅ NV_sheaf)
        (eW : ∀ (W : Over V),
          NV_sheaf.val.obj (Opposite.op W) ≅
            (ModuleCat.uliftFunctor.{u + 1, u}
              (((R_sheaf.over V).obj).obj (Opposite.op W))).obj (NV_mod W)),
        (SheafOfModules.isQuasicoherent (R_sheaf.over V)) (M.over V) ∧
        (∀ {W' W : Over V} (k : W' ⟶ W),
          let hk : W'.left.U ⟶ W.left.U :=
            AlgSpace.ofScheme.preimage (W'.left.chart.inv ≫ k.left.hom.φ ≫ W.left.chart.hom)
          ∃ (hbase : hk ≫ hW W = hW W'),
            let compW : (Scheme.Modules.pullback hk).obj (NW W) ≅ NW W' :=
              (Scheme.Modules.pullbackComp hk (hW W)).app NV ≪≫
                (Scheme.Modules.pullbackCongr hbase).app NV
            let adjMap :=
              (Scheme.Modules.pullbackPushforwardAdjunction hk).unit.app (NW W) ≫
                (Scheme.Modules.pushforward hk).map compW.hom
            ∀ (s : NV_sheaf.val.obj (Opposite.op W)),
              ((eW W').hom.hom (NV_sheaf.val.map k.op s)).down =
                (adjMap.app ⊤) (((eW W).hom.hom s).down)) ∧
        (∀ (W : Over V) (m : (M.over V).val.obj (Opposite.op W)),
          let compIso :
              NW W ≅ (Scheme.Modules.pullback (schemeChartToBase W.left gT)).obj N :=
            (Scheme.Modules.pullbackComp (hW W) fV).app N ≪≫
              (Scheme.Modules.pullbackCongr
                (chartRealizationRestrictionBaseCompatibility S Z
                  (Opposite.op V) (Opposite.op W.left) W.hom.op gT)).app N
          ((eW W).hom.hom ((eV.hom.val.app (Opposite.op W)).hom m)).down =
            (compIso.inv.app ⊤) m.down) := by
  dsimp only
  intro V
  rcases etaleModuleRestrictionComparisonData X Z g N hN V with
    ⟨hNV, _NV_sheaf₀, _eV₀, _eW₀, hqc⟩
  rcases etaleModuleRestrictionComparisonSections X Z g N hN V with
    ⟨NV_sheaf, eV, eW, hsec⟩
  refine ⟨hNV, NV_sheaf, eV, eW, hqc, ?_, hsec⟩
  · exact etaleModuleRestrictionComparisonRestrictions X Z g N hN V NV_sheaf eV eW hsec

end HodgeAtoms.Stack
