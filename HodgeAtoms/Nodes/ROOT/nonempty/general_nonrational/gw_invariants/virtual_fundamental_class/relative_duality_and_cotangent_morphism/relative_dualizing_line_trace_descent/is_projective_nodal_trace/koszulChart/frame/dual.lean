module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frame.chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- The dual factor of the determinant frame under a lax monoidal functor. -/
theorem dualFrame_chase {𝒳 𝒳' : Type*} [Category 𝒳] [Category 𝒳'] [MonoidalCategory 𝒳]
    [MonoidalCategory 𝒳'] [MonoidalClosed 𝒳] [MonoidalClosed 𝒳'] (G : 𝒳 ⥤ 𝒳') [G.LaxMonoidal]
    {K N U V : 𝒳} (a : V ⟶ (ihom K).obj N) (uF : N ⟶ U) (e : K ≅ U)
    {V' K' N' U' : 𝒳'} (cV : G.obj V ⟶ V') (cK : G.obj K ≅ K') (cN : G.obj N ⟶ N')
    (b : V' ⟶ (ihom K').obj N') (uH : N' ⟶ U') (uG : G.obj U ≅ U')
    (hc : G.map a ≫ (G.ihomComparison K).app N ≫ (ihom (G.obj K)).map cN =
      cV ≫ b ≫ (MonoidalClosed.pre cK.hom).app N')
    (hu : cN ≫ uH = G.map uF ≫ uG.hom) :
    cV ≫ b ≫ (ihom K').map uH ≫ (MonoidalClosed.pre (uG.inv ≫ G.map e.inv ≫ cK.hom)).app U' =
      G.map (a ≫ (ihom K).map uF ≫ (MonoidalClosed.pre e.inv).app U) ≫
        (G.ihomComparison U).app U ≫ (ihom (G.obj U)).map uG.hom ≫
          (MonoidalClosed.pre uG.inv).app U' := by
  have n1 := (MonoidalClosed.pre cK.hom).naturality uH
  have n2 := (MonoidalClosed.pre (G.map e.inv)).naturality uG.hom
  have n3 := (G.ihomComparison K).naturality uF
  have n4 : (G.ihomComparison K).app U ≫ (MonoidalClosed.pre (G.map e.inv)).app (G.obj U) =
      G.map ((MonoidalClosed.pre e.inv).app U) ≫ (G.ihomComparison U).app U := by
    have h := congrArg (fun t => t.app U) (G.ihomComparison_whiskerLeft e.inv)
    simpa [TwoSquare.whiskerBottom, TwoSquare.whiskerTop] using h
  simp only [Functor.comp_map] at n3
  simp only [MonoidalClosed.pre_map, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [reassoc_of% n1, ← reassoc_of% hc, ← Functor.map_comp_assoc, hu, Functor.map_comp_assoc,
    reassoc_of% n2, ← reassoc_of% n4, ← reassoc_of% n3]

/-- The two tensor factors of the determinant frame under an oplax monoidal functor. -/
theorem detFrame_chase {𝒳 𝒳' : Type*} [Category 𝒳] [Category 𝒳'] [MonoidalCategory 𝒳]
    [MonoidalCategory 𝒳'] (G : 𝒳 ⥤ 𝒳') [G.OplaxMonoidal]
    {L T D N U V : 𝒳} (l : L ⟶ T) (δF : T ⟶ D ⊗ N) (x : D ⟶ U) (y : N ⟶ V)
    {L' T' D' N' U' V' : 𝒳'} (cL : G.obj L ⟶ L') (cT : G.obj T ⟶ T') (cD : G.obj D ⟶ D')
    (cN : G.obj N ⟶ N') (l' : L' ⟶ T') (δH : T' ⟶ D' ⊗ N') (x' : D' ⟶ U') (y' : N' ⟶ V')
    (uG : G.obj U ⟶ U') (vG : G.obj V ⟶ V') (hl : cL ≫ l' = G.map l ≫ cT)
    (hδ : cT ≫ δH = G.map δF ≫ Functor.OplaxMonoidal.δ G D N ≫ (cD ⊗ₘ cN))
    (hx : cD ≫ x' = G.map x ≫ uG) (hy : cN ≫ y' = G.map y ≫ vG) :
    cL ≫ l' ≫ δH ≫ (x' ⊗ₘ y') =
      G.map (l ≫ δF ≫ (x ⊗ₘ y)) ≫ Functor.OplaxMonoidal.δ G U V ≫ (uG ⊗ₘ vG) := by
  have h := Functor.OplaxMonoidal.δ_natural G x y
  rw [reassoc_of% hl, reassoc_of% hδ]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom, hx, hy]

/-- The comparison of pullbacks is compatible with the tensor maps. -/
theorem pullbackComp_hom_comp_δ {W X X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ W) (M N : W.Modules) :
    (pullbackComp g f).hom.app (M ⊗ N) ≫ Functor.OplaxMonoidal.δ (pullback (g ≫ f)) M N =
      (pullback g).map (Functor.OplaxMonoidal.δ (pullback f) M N) ≫
        Functor.OplaxMonoidal.δ (pullback g) _ _ ≫
          ((pullbackComp g f).hom.app M ⊗ₘ (pullbackComp g f).hom.app N) := by
  rw [Scheme.Modules.pullback_comp_δ g f]
  exact Iso.hom_inv_id_app_assoc _ _ _

/-- The dual factor of the determinant frame under pullback. -/
theorem dualFrame_pullback {W X X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ W) {C : W.Modules}
    (eC : (pullback f).obj C ≅ 𝟙_ X.Modules) :
    (pullbackComp g f).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        ((pullback (g ≫ f)).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((pullback (g ≫ f)).obj C)).map (pullbackObjUnitIso (g ≫ f)).hom ≫
            (MonoidalClosed.pre (pullbackFrameRestrict g f eC).inv).app (𝟙_ X'.Modules) =
      (pullback g).map (((pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((pullback f).obj C)).map (pullbackObjUnitIso f).hom ≫
            (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules)) ≫
        (pullbackDualUnitComparison g).hom := by
  have hu : (pullbackComp g f).hom.app (𝟙_ W.Modules) ≫ (pullbackObjUnitIso (g ≫ f)).hom =
      (pullback g).map (pullbackObjUnitIso f).hom ≫ (pullbackObjUnitIso g).hom := by
    have h := pullbackComp_congr_unit g f rfl
    have hr : pullbackCongr (rfl : g ≫ f = g ≫ f) = Iso.refl _ := by simp [pullbackCongr]
    rwa [hr, Iso.trans_refl] at h
  rw [pullbackDualUnitComparison_hom_eq, pullbackFrameRestrict_inv]
  exact dualFrame_chase (pullback g) _ _ eC _ ((pullbackComp g f).app C) _ _ _ (pullbackObjUnitIso g)
    (pullback_ihomComparison_comp g f C (𝟙_ W.Modules)) hu

/-- The determinant frame under pullback, for arbitrary modules. -/
theorem detFrame_pullback {W X X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ W) {L D C : W.Modules}
    (l : L ⟶ D ⊗ (ihom C).obj (𝟙_ W.Modules)) (eD : (pullback f).obj D ≅ 𝟙_ X.Modules)
    (eC : (pullback f).obj C ≅ 𝟙_ X.Modules) :
    (pullbackComp g f).hom.app L ≫ (pullback (g ≫ f)).map l ≫
        Functor.OplaxMonoidal.δ (pullback (g ≫ f)) D ((ihom C).obj (𝟙_ W.Modules)) ≫
          ((pullbackFrameRestrict g f eD).hom ⊗ₘ
            (((pullback (g ≫ f)).ihomComparison C).app (𝟙_ W.Modules) ≫
              (ihom ((pullback (g ≫ f)).obj C)).map (pullbackObjUnitIso (g ≫ f)).hom ≫
                (MonoidalClosed.pre (pullbackFrameRestrict g f eC).inv).app (𝟙_ X'.Modules))) =
      (pullback g).map ((pullback f).map l ≫
          Functor.OplaxMonoidal.δ (pullback f) D ((ihom C).obj (𝟙_ W.Modules)) ≫
          (eD.hom ⊗ₘ (((pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((pullback f).obj C)).map (pullbackObjUnitIso f).hom ≫
              (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules)))) ≫
        (pullbackTargetComparison g).hom := by
  rw [pullbackTargetComparison_hom]
  exact detFrame_chase (pullback g) _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((pullbackComp g f).hom.naturality l).symm (pullbackComp_hom_comp_δ g f _ _)
    (pullbackComp_comp_frameRestrict g f eD) (dualFrame_pullback g f eC)

/-- The affine local determinant identification is compatible with restriction along a map of
schemes. -/
theorem affineLocalDeterminantIdentification_pullback
    {S W P X X' : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d p) (hd : 1 ≤ d)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    (hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    (f : X ⟶ W) [Flat f] (g : X' ⟶ X) [Flat (g ≫ f)] :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)
    let C := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj
    ∀ [D.IsQuasicoherent] (eD : (Scheme.Modules.pullback f).obj D ≅ 𝟙_ X.Modules)
      (eC : (Scheme.Modules.pullback f).obj C ≅ 𝟙_ X.Modules),
      let eD' := pullbackFrameRestrict g f eD
      let eC' := pullbackFrameRestrict g f eC
      ((pullbackComp g f).app
          (HodgeAtoms.localDeterminantLine p i d hsmooth hd hi hconormalRank)) ≪≫
        HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hconormalRank
          (g ≫ f) (𝟙_ X'.Modules) (𝟙_ X'.Modules) eD' eC' =
      (Scheme.Modules.pullback g).mapIso
          (HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hconormalRank
            f (𝟙_ X.Modules) (𝟙_ X.Modules) eD eC) ≪≫
        pullbackTargetComparison g := by
  intro α Ω D C _ eD eC eD' eC'
  have : C.IsFinitePresentation := by
    classical
    choose U hmem hbasis using hconormalRank
    have hcover : (Opens.grothendieckTopology W).CoversTop U := by
      rw [Opens.coversTop_iff, TopologicalSpace.IsOpenCover]
      exact top_unique fun w _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨w, hmem w⟩
    have hlocal (w : W) : (C.over (U w)).IsFinitePresentation := by
      let e := SheafOfModules.overExteriorPowerIso (d - 1)
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj) (U w) ≪≫
        (SheafOfModules.exteriorPower (W.sheaf.over (U w)) (d - 1)).mapIso
          (hbasis w).some.symm ≪≫
        SheafOfModules.exteriorPowerFreeIso (R := W.sheaf.over (U w))
          (ULift.{u} (Fin (d - 1))) (d - 1)
      exact (SheafOfModules.isFinitePresentation (W.ringCatSheaf.over (U w))).prop_of_iso
        e.symm (TauCeti.SheafOfModules.isFinitePresentation_free
          (R := W.ringCatSheaf.over (U w)) (Set.powersetCard (ULift.{u} (Fin (d - 1))) (d - 1)))
    exact SheafOfModules.IsFinitePresentation.of_coversTop C U hcover
  have : C.IsQuasicoherent := SheafOfModules.instIsQuasicoherentOfIsFinitePresentation C
  letI : Closed (show W.Modules from C) := inferInstance
  have h1 := affineLocalDeterminantIdentification_eq p i d hsmooth hd hi hconormalRank
    f (𝟙_ X.Modules) (𝟙_ X.Modules) eD eC
  have h2 := affineLocalDeterminantIdentification_eq p i d hsmooth hd hi hconormalRank
    (g ≫ f) (𝟙_ X'.Modules) (𝟙_ X'.Modules) eD' eC'
  apply Iso.ext
  refine (congrArg (fun z => (pullbackComp g f).hom.app
    (localDeterminantLine p i d hsmooth hd hi hconormalRank) ≫ Iso.hom z) h2).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => (pullback g).map (Iso.hom z) ≫
    (pullbackTargetComparison g).hom) h1).symm
  exact detFrame_pullback g f
    (eqToHom (localDeterminantLine_eq p i d hsmooth hd hi hconormalRank)) eD eC

end HodgeAtoms
