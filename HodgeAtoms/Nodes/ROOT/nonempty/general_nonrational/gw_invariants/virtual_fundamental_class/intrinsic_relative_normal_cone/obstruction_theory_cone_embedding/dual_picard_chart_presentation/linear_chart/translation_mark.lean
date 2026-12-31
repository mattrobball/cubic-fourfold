module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas



public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.big_flat_quotient_total_equivalence_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.point_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- The translation atlas corresponds to the trivial torsor labelled
by the universal section of the second bundle. -/
theorem translationAtlas_markedEquivalence {W : Scheme.{0}} [IsLocallyNoetherian W]
    {F₀ F₁ : FiniteLocallyFreeSheaf W} (d : F₀ ⟶ F₁) :
    let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F₁.dual
    let B := dualPicardChartSymmetricConeAlgebra D hD
    let C := gradedConeScheme B
    let T := Over.mk (gradedConeProj B)
    let J := Scheme.fppfTopology.over W
    let A₀ : Sheaf J AddCommGrpCat.{0} := ⟨F₀.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf F₀⟩
    let A₁ : Sheaf J AddCommGrpCat.{0} := ⟨F₁.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf F₁⟩
    let m : A₀ ⟶ A₁ := ObjectProperty.homMk
      ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf W).obj).map
        ((Scheme.bigPresheafFunctor W).map d.hom))
    let Q := abelianQuotientStack J A₀ A₁ m
    let p := Pseudofunctor.CoGrothendieck.forget Q ⋙ Over.forget W
    let V := (vectorBundleTranslationQuotient d).X.toSchPseudofunctor
    let a := dualPicardChartAtlas d hD
    ∃ (s : (A₁.over T).obj.obj (op (Over.mk (𝟙 T)))),
      (totalSpaceSectionPoint F₁ T s).left = (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom ∧
      ∃ (f : V.CoGrothendieck ≌ Q.CoGrothendieck)
        (v : f.functor ⋙ p ≅ Pseudofunctor.CoGrothendieck.forget V)
        (i : f.functor.obj ⟨C, (a.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩⟩ ≅
          ⟨T, trivialQuotientObject J A₀ A₁ m T s⟩),
        p.map i.hom = v.hom.app ⟨C, (a.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩⟩ := by
  intro hD D B C T J A₀ A₁ m Q p V a
  classical
  let P : Over W := (vectorBundleTranslationAction d).2.X
  have hP : P.hom = ((totalSpaceScheme W).obj F₁).hom := rfl
  let e : T ⟶ P :=
    Over.homMk (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom
      (by
        dsimp only [T, B]
        rw [hP]
        exact dualPicardChartConeSchemeIsoTotalSpace_hom_proj F₁ hD)
  let sSec : Γ((Scheme.Modules.pullback T.hom).obj F₁.obj, ⊤) :=
    ((Scheme.Modules.pullback T.hom).obj F₁.obj).unitHomEquivTop
      (totalSpaceHomEquiv F₁ T e)
  let s : (A₁.over T).obj.obj (op (Over.mk (𝟙 T))) := sSec
  have hs_over : totalSpaceSectionPoint F₁ T s = e := by
    rw [totalSpaceSectionPoint_def]
    exact (congrArg (totalSpaceHomEquiv F₁ T).symm
      (Equiv.symm_apply_apply ((Scheme.Modules.pullback T.hom).obj F₁.obj).unitHomEquivTop
        (totalSpaceHomEquiv F₁ T e))).trans
      (Equiv.symm_apply_apply (totalSpaceHomEquiv F₁ T) e)
  have hs : (totalSpaceSectionPoint F₁ T s).left =
      (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom :=
    congrArg CommaMorphism.left hs_over
  exact (exists_bigFlat_quotient_total_equivalence_atlas F₀ F₁ d).elim fun G h1 =>
    h1.elim fun hG h2 =>
      h2.elim fun hforget h3 =>
        h3.elim fun α hprops => by
          have hα := hprops.1
          let Gp : Over W := (vectorBundleTranslationAction d).1.X
          let _ : GrpObj Gp := (vectorBundleTranslationAction d).1.grp
          let _ : ModObj Gp P := (vectorBundleTranslationAction d).2.mod
          have _ : Smooth Gp.hom := SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
          let Fq := quotientSlice Gp P
          let V' := sliceExtension Fq
          let L := sliceExtensionTotalComparison Fq
          let trivialObj : Fq.obj ⟨op P⟩ := trivialQuotientStackObj Gp P
          let xE : Fq.obj ⟨op T⟩ := (Fq.map e.op.toLoc).toFunctor.obj trivialObj
          let aPoint : V'.obj ⟨op C⟩ := (a.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩
          have ha_point : aPoint = SliceExtension.mk (F := Fq) T.hom xE := by
            have hp : aPoint = (SliceExtension.pull (F := Fq) e.left).obj
                (vectorBundleTranslationQuotientTrivialPoint d) :=
              dualPicardChartAtlas_point d hD
            have htriv : vectorBundleTranslationQuotientTrivialPoint d =
                SliceExtension.mk (F := Fq) P.hom trivialObj :=
              (dualPicardChartAtlas_point_coordinates d hD).2
            have hpk := pullObj_mk (F := Fq) (w₁ := P.hom) e trivialObj
            exact hp.trans (htriv ▸ hpk.symm)
          let O : V'.CoGrothendieck := ⟨C, aPoint⟩
          let xObj : Fq.CoGrothendieck := L.obj O
          have hxObj : xObj = ⟨T, xE⟩ := by
            change aPoint.1 = ⟨T, xE⟩
            rw [ha_point]
            rfl
          let p' : T ⟶ P := totalSpaceSectionPoint F₁ T s
          have hp' : p' = e := hs_over
          let qTobj : Fq.obj ⟨op T⟩ := trivialQuotientStackObjAt Gp P T p'
          let qT : Fq.CoGrothendieck := ⟨T, qTobj⟩
          let z : Q.CoGrothendieck := ⟨T, trivialQuotientObject J A₀ A₁ m T s⟩
          have hpull : QuotientStack.pullbackObj p' (trivialQuotientStackObj Gp P) = xE := by
            dsimp only [xE]
            rw [hp']
            rfl
          let jFiber : xE ≅ qTobj :=
            ((trivialQuotientStackObjAtIsoPullback Gp P T p').trans (eqToIso hpull)).symm
          let j : xObj ≅ qT :=
            eqToIso hxObj ≪≫ (Pseudofunctor.CoGrothendieck.ι Fq T).mapIso jFiber
          have _ : G.IsEquivalence := hG
          have _ : L.IsEquivalence := sliceExtensionTotalComparison_isEquivalence Fq
          let eG : Q.CoGrothendieck ≌ Fq.CoGrothendieck := G.asEquivalence
          let Ginv : Fq.CoGrothendieck ⥤ Q.CoGrothendieck := eG.inverse
          let eL : V'.CoGrothendieck ≌ Fq.CoGrothendieck := L.asEquivalence
          let f : V'.CoGrothendieck ≌ Q.CoGrothendieck := eL.trans eG.symm
          let forgetFq : Fq.CoGrothendieck ⥤ Over W := Pseudofunctor.CoGrothendieck.forget Fq
          let forgetQ : Q.CoGrothendieck ⥤ Over W := Pseudofunctor.CoGrothendieck.forget Q
          let forgetW : Over W ⥤ Scheme.{0} := Over.forget W
          let forgetV : V'.CoGrothendieck ⥤ Scheme.{0} := Pseudofunctor.CoGrothendieck.forget V'
          let μ : Ginv ⋙ forgetQ ≅ forgetFq :=
            (Functor.isoWhiskerLeft Ginv hforget.symm) ≪≫
              (Functor.associator Ginv G forgetFq).symm ≪≫
              (Functor.isoWhiskerRight eG.counitIso forgetFq) ≪≫
              (Functor.leftUnitor forgetFq)
          let v : f.functor ⋙ p ≅ forgetV :=
            (Functor.isoWhiskerRight (Functor.isoWhiskerLeft L μ) forgetW) ≪≫
              sliceExtensionTotalComparisonProjection Fq
          let aIso : G.obj z ≅ qT := α T s
          let i : f.functor.obj O ≅ z :=
            (Ginv.mapIso j) ≪≫ (Ginv.mapIso aIso).symm ≪≫ (eG.unitIso.app z).symm
          have hμ_Gz : μ.hom.app (G.obj z) =
              forgetQ.map (eG.unitIso.inv.app z) ≫ hforget.inv.app z := by
            have h1 : μ.hom.app (G.obj z) =
                hforget.inv.app (Ginv.obj (G.obj z)) ≫
                  forgetFq.map (eG.counitIso.hom.app (G.obj z)) := by
              change hforget.inv.app (Ginv.obj (G.obj z)) ≫
                  𝟙 _ ≫ forgetFq.map (eG.counitIso.hom.app (G.obj z)) ≫ 𝟙 _ = _
              rw [Category.comp_id, Category.id_comp]
            rw [h1]
            have htri : eG.counitIso.hom.app (G.obj z) = G.map (eG.unitIso.inv.app z) :=
              eG.counit_app_functor z
            rw [htri]
            exact (hforget.inv.naturality (eG.unitIso.inv.app z)).symm
          have hQ : forgetQ.map i.hom = μ.hom.app xObj ≫ forgetFq.map j.hom := by
            have hnat : forgetQ.map (Ginv.map (j.hom ≫ aIso.inv)) ≫ μ.hom.app (G.obj z) =
                μ.hom.app xObj ≫ forgetFq.map (j.hom ≫ aIso.inv) :=
              μ.hom.naturality (j.hom ≫ aIso.inv)
            have hLHS : forgetQ.map (Ginv.map (j.hom ≫ aIso.inv)) ≫ μ.hom.app (G.obj z) =
                forgetQ.map i.hom ≫ hforget.inv.app z := by
              rw [hμ_Gz, ← Category.assoc, ← Functor.map_comp]
              congr 1
              simp only [i, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
                Functor.map_comp, Category.assoc]
              rfl
            have hcomp := congrArg (· ≫ forgetFq.map aIso.hom) (hLHS.symm.trans hnat)
            have hR : (μ.hom.app xObj ≫ forgetFq.map (j.hom ≫ aIso.inv)) ≫ forgetFq.map aIso.hom =
                μ.hom.app xObj ≫ forgetFq.map j.hom := by
              rw [Functor.map_comp, Category.assoc, Category.assoc, ← Functor.map_comp,
                Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
            have hα_z : forgetFq.map aIso.hom = hforget.hom.app z := hα T s
            have hL : (forgetQ.map i.hom ≫ hforget.inv.app z) ≫ forgetFq.map aIso.hom =
                forgetQ.map i.hom :=
              (congrArg ((forgetQ.map i.hom ≫ hforget.inv.app z) ≫ ·) hα_z).trans
                ((Category.assoc (forgetQ.map i.hom) (hforget.inv.app z) (hforget.hom.app z)).trans
                  ((congrArg (forgetQ.map i.hom ≫ ·) (Iso.inv_hom_id_app hforget z)).trans
                    (Category.comp_id _)))
            exact hL.symm.trans (hcomp.trans hR)
          have hfj : forgetFq.map j.hom = eqToHom (congrArg forgetFq.obj hxObj) := by
            have hcompj : j.hom =
                eqToHom hxObj ≫ (Pseudofunctor.CoGrothendieck.ι Fq T).map jFiber.hom := rfl
            have h1 : forgetFq.map j.hom =
                forgetFq.map (eqToHom hxObj) ≫
                  forgetFq.map ((Pseudofunctor.CoGrothendieck.ι Fq T).map jFiber.hom) :=
              (congrArg forgetFq.map hcompj).trans (forgetFq.map_comp _ _)
            have h2 : forgetFq.map (eqToHom hxObj) = eqToHom (congrArg forgetFq.obj hxObj) :=
              eqToHom_map forgetFq hxObj
            have h3 : forgetFq.map ((Pseudofunctor.CoGrothendieck.ι Fq T).map jFiber.hom) =
                𝟙 (forgetFq.obj ⟨T, xE⟩) := rfl
            exact h1.trans
              ((congrArg (· ≫ _) h2).trans
                ((congrArg (eqToHom (congrArg forgetFq.obj hxObj) ≫ ·) h3).trans
                  (Category.comp_id _)))
          have hvO : v.hom.app O =
              forgetW.map (μ.hom.app xObj) ≫ (sliceExtensionTotalComparisonProjection Fq).hom.app O := by
            simp only [v, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
              Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app]
            rfl
          have hproj : forgetW.map (forgetFq.map j.hom) =
              (sliceExtensionTotalComparisonProjection Fq).hom.app O :=
            (congrArg forgetW.map hfj).trans
              ((eqToHom_map forgetW (congrArg forgetFq.obj hxObj)).trans rfl)
          have hgoal : p.map i.hom = v.hom.app O :=
            (congrArg forgetW.map hQ).trans
              ((Functor.map_comp forgetW (μ.hom.app xObj) (forgetFq.map j.hom)).trans
                ((congrArg (forgetW.map (μ.hom.app xObj) ≫ ·) hproj).trans hvO.symm))
          refine ⟨s, hs, ?_⟩
          dsimp only [V, vectorBundleTranslationQuotient, quotientStackOver, StackOver.ofSlice]
          exact ⟨f, v, i, hgoal⟩

end HodgeAtoms
