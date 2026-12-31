module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import Mathlib.Algebra.Category.ModuleCat.Ulift
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- On plain schemes, the inverse canonical comparison `N_W' ≅ f_W'^* N` sends the big-site
restriction of a section of `f_W^* N` along `h_k` to the same section as the pullback-pushforward
unit of `h_k` followed by the canonical comparison `h_k^* N_W ≅ N_W'`. -/
private theorem etaleModuleRestrictionSchemeSquare
    {Z UV UW UW' : Scheme.{u}}
    (fV : UV ⟶ Z) (hWW : UW ⟶ UV) (hWW' : UW' ⟶ UV) (hk : UW' ⟶ UW)
    (fW : UW ⟶ Z) (fW' : UW' ⟶ Z) (N : Z.Modules)
    (compatW : hWW ≫ fV = fW) (compatW' : hWW' ≫ fV = fW')
    (hbase : hk ≫ hWW = hWW') (compatD : hk ≫ fW = fW')
    (x : Γ((Scheme.Modules.pullback fW).obj N, ⊤)) :
    ((Scheme.Modules.pullbackComp hWW' fV).app N ≪≫
        (Scheme.Modules.pullbackCongr compatW').app N).inv.app ⊤
      (Scheme.Modules.bigSectionsRestrict N
        (Over.homMk hk compatD : Over.mk fW' ⟶ Over.mk fW) x) =
    ((Scheme.Modules.pullbackPushforwardAdjunction hk).unit.app
        ((Scheme.Modules.pullback hWW).obj ((Scheme.Modules.pullback fV).obj N)) ≫
      (Scheme.Modules.pushforward hk).map
        ((Scheme.Modules.pullbackComp hk hWW).app ((Scheme.Modules.pullback fV).obj N) ≪≫
            (Scheme.Modules.pullbackCongr hbase).app
              ((Scheme.Modules.pullback fV).obj N)).hom).app ⊤
      (((Scheme.Modules.pullbackComp hWW fV).app N ≪≫
          (Scheme.Modules.pullbackCongr compatW).app N).inv.app ⊤ x) := by
  subst fW
  subst fW'
  let q : Over.mk hWW' ⟶ Over.mk hWW := Over.homMk hk hbase
  have H := Scheme.Modules.bigSectionsPullbackEquiv_bigSectionsRestrict fV N q x
  rw [Scheme.Modules.bigSectionsPullbackEquiv_apply,
    Scheme.Modules.bigSectionsPullbackEquiv_apply] at H
  have hq :
      (Over.map fV).map q =
        (Over.homMk hk compatD : Over.mk (hWW' ≫ fV) ⟶ Over.mk (hWW ≫ fV)) := by
    ext
    rfl
  rw [hq] at H
  conv at H =>
    rhs
    rw [Scheme.Modules.bigSectionsRestrict_apply, Scheme.Hom.pullbackSections_apply]
  have hreflInv {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules) :
      ((Scheme.Modules.pullbackCongr (rfl : f = f)).app M).inv = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  erw [Iso.trans_inv, Iso.trans_inv, hreflInv (hWW' ≫ fV) N, hreflInv (hWW ≫ fV) N,
    Category.id_comp, Category.id_comp]
  exact H

/-- Given comparison data (a sheaf of modules on the site over `V`, an isomorphism from the
restricted realization to it, and objectwise isomorphisms to the lifted chart-pullback global
sections) satisfying the canonicality identity: for every `W` and every section `m` of the
restricted realization at `W`, the composite identification sends `m` to its image under the
*inverse* of the canonical comparison `N_W ≅ f_W^* N` (pullback composition for `h_W` followed
by `f_V`, then pullback congruence along restriction-base compatibility). Restriction along a
site arrow then corresponds to the pullback-pushforward adjunction unit followed by the
canonical pullback-composition map. The canonicality hypothesis is essential: arbitrary
objectwise isomorphisms (e.g. negated at one object) need not satisfy the restriction formula. -/
@[blueprint "etale_module_restriction_comparison_restrictions"]
theorem etaleModuleRestrictionComparisonRestrictions (X : AlgSpace.{u}) (Z : Scheme.{u})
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
      ∀ (NV_sheaf : SheafOfModules.{u + 1} (R_sheaf.over V))
        (eV : M.over V ≅ NV_sheaf)
        (eW : ∀ (W : Over V),
          NV_sheaf.val.obj (Opposite.op W) ≅
            (ModuleCat.uliftFunctor.{u + 1, u}
              (((R_sheaf.over V).obj).obj (Opposite.op W))).obj (NV_mod W)),
        (∀ (W : Over V) (m : (M.over V).val.obj (Opposite.op W)),
          let compIso :
              NW W ≅ (Scheme.Modules.pullback (schemeChartToBase W.left gT)).obj N :=
            (Scheme.Modules.pullbackComp (hW W) fV).app N ≪≫
              (Scheme.Modules.pullbackCongr
                (chartRealizationRestrictionBaseCompatibility S Z
                  (Opposite.op V) (Opposite.op W.left) W.hom.op gT)).app N
          ((eW W).hom.hom ((eV.hom.val.app (Opposite.op W)).hom m)).down =
            (compIso.inv.app ⊤) m.down) →
        ∀ {W' W : Over V} (k : W' ⟶ W),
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
                (adjMap.app ⊤) (((eW W).hom.hom s).down) := by
  dsimp only
  intro V NV_sheaf eV eW hsec W' W k
  let S := (ofAlgSpace X).toSchPseudofunctor
  let gT : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  let fV := schemeChartToBase V gT
  let hOf (W : Over V) : W.left.U ⟶ V.U :=
    AlgSpace.ofScheme.preimage (W.left.chart.inv ≫ W.hom.hom.φ ≫ V.chart.hom)
  let hk : W'.left.U ⟶ W.left.U :=
    AlgSpace.ofScheme.preimage (W'.left.chart.inv ≫ k.left.hom.φ ≫ W.left.chart.hom)
  let hWW : W.left.U ⟶ V.U := hOf W
  let hWW' : W'.left.U ⟶ V.U := hOf W'
  have hbase : hk ≫ hWW = hWW' := by
    dsimp only [hWW, hWW', hk, hOf]
    apply Functor.map_injective AlgSpace.ofScheme
    simp only [Functor.map_preimage, Functor.map_comp]
    have hw : k.left ≫ W.hom = W'.hom := Over.w k
    rw [← hw, InducedCategory.comp_hom]
    cat_disch
  let fW := schemeChartToBase W.left gT
  let fW' := schemeChartToBase W'.left gT
  have compatW : hWW ≫ fV = fW :=
    chartRealizationRestrictionBaseCompatibility S Z (Opposite.op V) (Opposite.op W.left)
      W.hom.op gT
  have compatW' : hWW' ≫ fV = fW' :=
    chartRealizationRestrictionBaseCompatibility S Z (Opposite.op V) (Opposite.op W'.left)
      W'.hom.op gT
  have compatD : hk ≫ fW = fW' :=
    chartRealizationRestrictionBaseCompatibility S Z (Opposite.op W.left) (Opposite.op W'.left)
      k.left.op gT
  refine ⟨hbase, ?_⟩
  intro s
  let M := etaleModuleRealization X Z g N hN
  let m : (M.over V).val.obj (Opposite.op W) := (eV.inv.val.app (Opposite.op W)).hom s
  have hs : (eV.hom.val.app (Opposite.op W)).hom m = s := by
    have hid : eV.inv ≫ eV.hom = 𝟙 NV_sheaf := eV.inv_hom_id
    have hval := congrArg SheafOfModules.Hom.val hid
    rw [SheafOfModules.comp_val, SheafOfModules.id_val] at hval
    have happ := congrArg (fun η => η.app (Opposite.op W)) hval
    rw [PresheafOfModules.comp_app, PresheafOfModules.id_app] at happ
    have happ' := congrArg (fun φ => φ.hom s) happ
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply] at happ'
    simpa [m] using happ'
  have hnat := PresheafOfModules.naturality_apply eV.hom.val k.op m
  have hmove :
      (eV.hom.val.app (Opposite.op W')).hom ((M.over V).val.map k.op m) =
        NV_sheaf.val.map k.op s := by
    simpa [hs] using hnat
  have hL := hsec W' ((M.over V).val.map k.op m)
  have hR := hsec W m
  have hcast :
      cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op W.left)) m.down = m.down :=
    eq_of_heq (cast_heq _ _)
  have hformula :=
    chartRealizationRestrictionFormula X Z g N hN (Opposite.op W.left) (Opposite.op W'.left)
      k.left.op m.down
  dsimp only at hformula
  rw [hcast] at hformula
  rw [← hmove, hL, ← hs, hR, etaleModuleRealization_over_map_down X Z g N hN V k m, hformula]
  exact etaleModuleRestrictionSchemeSquare fV hWW hWW' hk fW fW' N compatW compatW' hbase compatD
    m.down
end HodgeAtoms.Stack
