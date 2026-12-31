module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.Grp.Ulift
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

/-!
# The chart-realization sheaf of a quasi-coherent pullback is quasi-coherent

New-layer restatement (all schemes of a universe `u`, no base; algebraic spaces are TauCeti's
`AlgSpace`) of the old `chartRealizationQuasicoherent` (stated there over `Spec ℂ` at universe 0,
with modules lifted from universe 0 to 1; nothing in it uses the complex numbers). Here the
modules are lifted from universe `u` to `u + 1`, the universe of the site.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an algebraic space `X`, a scheme `Z`, a morphism `g : X ⟶ Z` and a quasi-coherent
`O_Z`-module `N`: the chart-realization structure ring presheaf is a sheaf `R` on the scheme-object
étale site of `X`, and there is a quasi-coherent sheaf of `R`-modules `M` whose values and
restrictions are those of the chart-realization presheaf (lifted to the universe of the site);
moreover over every scheme object `V` (chart `f_V : U_V ⟶ Z`), the restriction of `M` to the site
over `V` is isomorphic to a quasi-coherent sheaf whose value at `W ⟶ V` is the global sections of
the pullback of `N_V = f_V^* N` along the chart map `U_W ⟶ U_V`, with restrictions given by the
pullback-pushforward adjunction and the canonical pullback-composition isomorphisms, and the
isomorphism is compatible with the canonical identification of these sections with those of
`M` at `W`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_quasi_coherent"]
theorem chartRealizationQuasicoherent (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let S := (ofAlgSpace X).toSchPseudofunctor
    let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let C : Type (u + 1) := InducedCategory (AlgebraicSpaceEtaleObject S)
      (fun A : SchemeChartEtaleObjectData S => A.object)
    let J := schemeObjectSite S
    let R_presheaf := (chartRealizationStructureRingPresheaf S) ⋙ forget₂ CommRingCat RingCat
    ∃ (hR : Presheaf.IsSheaf J R_presheaf),
      let R_sheaf : Sheaf J RingCat.{u + 1} := ⟨R_presheaf, hR⟩
      ∃ (M : SheafOfModules.{u + 1} R_sheaf)
        (eM : ∀ (A : Cᵒᵖ), M.val.obj A ≅
          (ModuleCat.uliftFunctor.{u + 1, u} (R_presheaf.obj A)).obj
            ((chartRealization X Z g N hN).obj A))
        (eM_presheaf : M.val.presheaf ≅
          (chartRealization X Z g N hN).presheaf ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}),
        (∀ (A : Cᵒᵖ) (m : M.val.obj A),
          eM_presheaf.hom.app A m = (eM A).hom.hom m) ∧
        (∀ {A B : Cᵒᵖ} (f : A ⟶ B) (m : M.val.obj A),
          ((eM B).hom.hom (M.val.map f m)).down =
            (chartRealization X Z g N hN).map f (((eM A).hom.hom m).down)) ∧
        (SheafOfModules.isQuasicoherent R_sheaf) M ∧
          ∀ (V : C),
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
                  (compIso.inv.app ⊤) (((eM (Opposite.op W.left)).hom.hom m).down)) := by
  let S := (ofAlgSpace X).toSchPseudofunctor
  let C := InducedCategory (AlgebraicSpaceEtaleObject S)
    (fun A : SchemeChartEtaleObjectData S => A.object)
  let J := schemeObjectSite S
  let R_presheaf := (chartRealizationStructureRingPresheaf S) ⋙
    forget₂ CommRingCat RingCat
  have hR : Presheaf.IsSheaf J R_presheaf :=
    chartRealizationStructureRingPresheaf_isSheaf X
  refine ⟨hR, ?_⟩
  let R_sheaf : Sheaf J RingCat.{u + 1} := ⟨R_presheaf, hR⟩
  let M : SheafOfModules.{u + 1} R_sheaf :=
    etaleModuleRealization X Z g N hN
  obtain ⟨eM, eM_presheaf, heM, hEid, hCompat⟩ :=
    etaleModuleRealizationIdentification X Z g N hN
  have hQC : (SheafOfModules.isQuasicoherent R_sheaf) M :=
    etaleModuleRealization_isQuasicoherent X Z g N hN
  have hComparison := etaleModuleRestrictionComparison X Z g N hN
  refine ⟨M, eM, eM_presheaf, heM, ?_⟩
  constructor
  · exact hCompat
  · constructor
    · exact hQC
    · intro V
      rcases hComparison V with ⟨_hNV, NV_sheaf, eV, eW, hQCOver, hArrow, hIdent⟩
      refine ⟨_hNV, NV_sheaf, eV, eW, hQCOver, hArrow, ?_⟩
      intro W m
      rw [hEid (Opposite.op W.left) m]
      exact hIdent W m

end HodgeAtoms.Stack
