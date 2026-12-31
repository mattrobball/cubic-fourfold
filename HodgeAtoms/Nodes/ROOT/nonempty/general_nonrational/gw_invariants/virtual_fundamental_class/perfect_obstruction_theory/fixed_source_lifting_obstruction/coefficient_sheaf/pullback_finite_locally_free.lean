module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.quasi_coherent_pullback_public.quasiCoherentPullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleImageSections
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import Mathlib.Algebra.Category.ModuleCat.Ulift
import StacksFrontier.Cotangent.SurjectionSiteAugmentationSymmetricPower
import StacksFrontier.AlgebraicGeometry.Spaces.ChartIdealPowerFactorIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationChartPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleRealizationCoverCoversTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.generatingSectionsLocalDataOfIso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_restriction_comparison
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Quasicoherent.FinitePresentationDescent
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fibre_products
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeOfIntRank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u vR vS vI vM vN vLift

/-- The adjunction map for a pullback along `hk` sends a global section to the
pullback-composition identification applied to the pullback of the section along `hk`. -/
private theorem adjMap_app_eq_pullbackSections {S T U : Scheme.{u}} (hk : S ⟶ T) (p : T ⟶ U)
    (p' : S ⟶ U) (hb : hk ≫ p = p') (NV : U.Modules)
    (s : Γ((Scheme.Modules.pullback p).obj NV, ⊤)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction hk).unit.app _ ≫
        (Scheme.Modules.pushforward hk).map
          ((Scheme.Modules.pullbackComp hk p).app NV ≪≫
            (Scheme.Modules.pullbackCongr hb).app NV).hom).app ⊤ s) =
      (((Scheme.Modules.pullbackComp hk p).app NV ≪≫
          (Scheme.Modules.pullbackCongr hb).app NV).hom.app ⊤
        (hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤ s)) := by
  set compW : (Scheme.Modules.pullback hk).obj ((Scheme.Modules.pullback p).obj NV) ≅
      (Scheme.Modules.pullback p').obj NV :=
    (Scheme.Modules.pullbackComp hk p).app NV ≪≫ (Scheme.Modules.pullbackCongr hb).app NV
      with hcompW
  rw [Scheme.Modules.Hom.comp_app]
  show Scheme.Modules.Hom.app ((Scheme.Modules.pushforward hk).map compW.hom) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction hk).unit.app _) ⊤
      s) = _
  rw [Scheme.Modules.pushforward_map_app]
  exact congrArg (fun t => compW.hom.app (hk ⁻¹ᵁ ⊤) t)
    (Scheme.Hom.pullbackSections_apply hk _ ⊤ s).symm

/-- The global sections of a free module on a scheme have a basis given by the standard
basis sections. -/
private theorem schemeFreeTopBasis_exists {T : Scheme.{u}} {I : Type u} [Finite I] :
    ∃ b : Module.Basis I ↑(T.ringCatSheaf.obj.obj (Opposite.op ⊤))
        ↥((SheafOfModules.free (R := T.ringCatSheaf) I).val.obj (Opposite.op ⊤)),
      ∀ j, b j = (SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
        (Opposite.op ⊤) :=
  ⟨TauCeti.SheafOfModules.freeBasis (R := (Stacks.AlgebraicGeometry.Scheme.zariskiCommRingSheaf T)) I (Opposite.op ⊤),
    fun j => TauCeti.SheafOfModules.freeBasis_apply
      (R := (Stacks.AlgebraicGeometry.Scheme.zariskiCommRingSheaf T)) I (Opposite.op ⊤) j⟩

/-- The canonical identification of the pullback of a free sheaf with the free sheaf sends
pulled-back basis sections to basis sections. -/
private theorem pullbackObjFreeIso_hom_pullbackSections_freeSection {S T : Scheme.{u}}
    (f : S ⟶ T) {I : Type u} (j : I) :
    Scheme.Modules.Hom.app (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom ⊤
      (f.pullbackSections (SheafOfModules.free I) ⊤
        ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval (Opposite.op ⊤))) =
      (SheafOfModules.freeSection (R := S.ringCatSheaf) j).eval (Opposite.op ⊤) := by
  have hfree : ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval (Opposite.op ⊤)) =
      Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := T.ringCatSheaf) j) ⊤
        (1 : T.ringCatSheaf.obj.obj (Opposite.op ⊤)) := by
    show ((SheafOfModules.free I).unitHomEquiv
      (SheafOfModules.ιFree (R := T.ringCatSheaf) j ≫ 𝟙 _)).val (Opposite.op ⊤) = _
    rw [Category.comp_id, SheafOfModules.unitHomEquiv_apply_coe]
    rfl
  have hunit : (f.pullbackSections (SheafOfModules.free I) ⊤
        ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval (Opposite.op ⊤))) =
      ((SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom).unit.app
        (SheafOfModules.free I)).val.app (Opposite.op ⊤)
        ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval (Opposite.op ⊤)) :=
    Scheme.Hom.pullbackSections_apply f _ ⊤ _
  rw [hunit, hfree]
  have h1 : SheafOfModules.ιFree j ≫
      (SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom).unit.app
        (SheafOfModules.free I) ≫
      (SheafOfModules.pushforward f.toRingCatSheafHom).map
        (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom I).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
        (SheafOfModules.pushforward f.toRingCatSheafHom).map (SheafOfModules.ιFree j) := by
    rw [← (SheafOfModules.pullbackPushforwardAdjunction
      f.toRingCatSheafHom).unit_naturality_assoc, ← Functor.map_comp,
      SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom, Functor.map_comp,
      ← Category.assoc]
    congr 1
    have hu := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
    rw [Adjunction.homEquiv_unit] at hu
    exact hu
  have h2 := ConcreteCategory.congr_hom (congrArg (fun α => α.val.app (Opposite.op ⊤)) h1)
    (show (SheafOfModules.unit T.ringCatSheaf).val.obj (Opposite.op ⊤) from
      (1 : T.ringCatSheaf.obj.obj (Opposite.op ⊤)))
  simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply] at h2 ⊢
  refine h2.trans ?_
  change (SheafOfModules.ιFree (R := S.ringCatSheaf) j).val.app (Opposite.op ⊤)
    (f.toRingCatSheafHom.hom.app (Opposite.op ⊤) 1) = _
  rw [map_one]
  rfl

/-- Single-arrow basis calculation: the pullback-composition identification of the
pullback of a trivialized module along `hk`, followed by the trivialization pulled back
along `hk` and the free identification, sends the pullback of a transported basis
section to the standard basis section. -/
private theorem compW_symm_mapIso_pullbackSections_basis {S T U : Scheme.{u}}
    (hk : S ⟶ T) (p : T ⟶ U) (p' : S ⟶ U) (hb : hk ≫ p = p')
    (NV : U.Modules) {I : Type u}
    (e : (Scheme.Modules.pullback p).obj NV ≅ SheafOfModules.free I) (j : I) :
    Scheme.Modules.Hom.app
      ((((Scheme.Modules.pullbackComp hk p).app NV ≪≫
          (Scheme.Modules.pullbackCongr hb).app NV).symm ≪≫
        (Scheme.Modules.pullback hk).mapIso e ≪≫
        SheafOfModules.pullbackObjFreeIso hk.toRingCatSheafHom I).hom) ⊤
      ((((Scheme.Modules.pullbackComp hk p).app NV ≪≫
          (Scheme.Modules.pullbackCongr hb).app NV).hom).app ⊤
        (hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤
          (e.inv.app ⊤
            ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
              (Opposite.op ⊤))))) =
    (SheafOfModules.freeSection (R := S.ringCatSheaf) j).eval (Opposite.op ⊤) := by
  set compW : (Scheme.Modules.pullback hk).obj ((Scheme.Modules.pullback p).obj NV) ≅
      (Scheme.Modules.pullback p').obj NV :=
    (Scheme.Modules.pullbackComp hk p).app NV ≪≫ (Scheme.Modules.pullbackCongr hb).app NV with hcompW
  set F : (Scheme.Modules.pullback hk).obj ((Scheme.Modules.pullback p).obj NV) ≅
      SheafOfModules.free (R := S.ringCatSheaf) I :=
    (Scheme.Modules.pullback hk).mapIso e ≪≫
      SheafOfModules.pullbackObjFreeIso hk.toRingCatSheafHom I with hF
  have hbasisT : e.hom.app ⊤
      (e.inv.app ⊤ ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
        (Opposite.op ⊤))) =
      (SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval (Opposite.op ⊤) := by
    have h := ConcreteCategory.congr_hom
      (congrArg (fun φ : SheafOfModules.free (R := T.ringCatSheaf) I ⟶
          SheafOfModules.free (R := T.ringCatSheaf) I =>
        φ.val.app (Opposite.op ⊤)) e.inv_hom_id)
      ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval (Opposite.op ⊤))
    exact h
  have h1 : F.hom.app ⊤
      (hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤
        (e.inv.app ⊤
          ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
            (Opposite.op ⊤)))) =
      (SheafOfModules.freeSection (R := S.ringCatSheaf) j).eval (Opposite.op ⊤) := by
    rw [hF]
    change Scheme.Modules.Hom.app
        (SheafOfModules.pullbackObjFreeIso hk.toRingCatSheafHom I).hom ⊤
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullback hk).map e.hom) ⊤ _) = _
    have hnat : ((Scheme.Modules.pullback hk).map e.hom).app ⊤
        (hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤
          (e.inv.app ⊤
            ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
              (Opposite.op ⊤)))) =
        hk.pullbackSections (SheafOfModules.free (R := T.ringCatSheaf) I) ⊤
          ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
            (Opposite.op ⊤)) :=
      (Scheme.Hom.pullbackSections_naturality hk
        ((Scheme.Modules.pullback p).obj NV) (⊤ : T.Opens) e.hom
        (e.inv.app ⊤ ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
          (Opposite.op ⊤)))).trans (congrArg _ hbasisT)
    rw [hnat]
    exact pullbackObjFreeIso_hom_pullbackSections_freeSection hk j
  have hcan : (compW.symm ≪≫ F).hom.app ⊤
      (compW.hom.app ⊤
        (hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤
          (e.inv.app ⊤
            ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
              (Opposite.op ⊤))))) =
      F.hom.app ⊤
        (hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤
          (e.inv.app ⊤
            ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
              (Opposite.op ⊤)))) := by
    have hcancel : compW.inv.app ⊤
        (compW.hom.app ⊤
          (hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤
            (e.inv.app ⊤
              ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
                (Opposite.op ⊤))))) =
        hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤
          (e.inv.app ⊤
            ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
              (Opposite.op ⊤))) := by
      change ((compW.hom.app ⊤ ≫ compW.inv.app ⊤)
        (hk.pullbackSections ((Scheme.Modules.pullback p).obj NV) ⊤
          (e.inv.app ⊤
            ((SheafOfModules.freeSection (R := T.ringCatSheaf) j).eval
              (Opposite.op ⊤))))) = _
      rw [← Scheme.Modules.Hom.comp_app, compW.hom_inv_id, Scheme.Modules.Hom.id_app]
      rfl
    change F.hom.app ⊤ (compW.inv.app ⊤ (compW.hom.app ⊤ _)) = _
    rw [hcancel]
  exact hcan.trans h1

/-- The key basis computation at a single object over a trivializing piece, from the
restriction formula applied to the single arrow `Z.hom ≫ q`. -/
private theorem pieceKeyZ {Y : Scheme.{u}}
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Y) (E : Y.Modules)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : ∀ i, W i ⟶ V) (I : 𝒰.I₀ → Type u) (i : 𝒰.I₀)
    (NVs : SheafOfModules.{u + 1}
      (CategoryTheory.Sheaf.over
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat,
          chartRealizationStructureRingPresheaf_isSheaf X⟩ V))
    (eW : ∀ (W₀ : Over V), NVs.val.obj (Opposite.op W₀) ≅
      (ModuleCat.uliftFunctor.{u + 1, u}
        ((CategoryTheory.Sheaf.over
            ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat,
              chartRealizationStructureRingPresheaf_isSheaf X⟩ V).obj.obj
            (Opposite.op W₀))).obj
        ((ModuleCat.restrictScalars
          ((representedGlobalSectionsEvaluation W₀.left.U).toRingHom.comp
            (globalFunctionsMap W₀.left.chart.inv.hom))).obj
          (((Scheme.Modules.pullback
            (AlgSpace.ofScheme.preimage
              (W₀.left.chart.inv ≫ W₀.hom.hom.φ ≫ V.chart.hom))).obj
            ((Scheme.Modules.pullback
              (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E)).val.obj
              (Opposite.op ⊤))))
    (hrestr : ∀ {W' W₀ : Over V} (k : W' ⟶ W₀),
      ∃ hb : (AlgSpace.ofScheme.preimage
          (W'.left.chart.inv ≫ k.left.hom.φ ≫ W₀.left.chart.hom)) ≫
          (AlgSpace.ofScheme.preimage
            (W₀.left.chart.inv ≫ W₀.hom.hom.φ ≫ V.chart.hom)) =
        (AlgSpace.ofScheme.preimage
          (W'.left.chart.inv ≫ W'.hom.hom.φ ≫ V.chart.hom)),
      ∀ s : NVs.val.obj (Opposite.op W₀),
        ((eW W').hom.hom (NVs.val.map k.op s)).down =
          ((((Scheme.Modules.pullbackPushforwardAdjunction
              (AlgSpace.ofScheme.preimage
                (W'.left.chart.inv ≫ k.left.hom.φ ≫ W₀.left.chart.hom))).unit.app _ ≫
            (Scheme.Modules.pushforward
              (AlgSpace.ofScheme.preimage
                (W'.left.chart.inv ≫ k.left.hom.φ ≫ W₀.left.chart.hom))).map
              (((Scheme.Modules.pullbackComp
                  (AlgSpace.ofScheme.preimage
                    (W'.left.chart.inv ≫ k.left.hom.φ ≫ W₀.left.chart.hom))
                  (AlgSpace.ofScheme.preimage
                    (W₀.left.chart.inv ≫ W₀.hom.hom.φ ≫ V.chart.hom))).app
                ((Scheme.Modules.pullback
                  (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ≪≫
                (Scheme.Modules.pullbackCongr hb).app
                  ((Scheme.Modules.pullback
                    (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E)).hom)).app ⊤)
            (((eW W₀).hom.hom s).down)))
    (x : I i → NVs.val.obj (Opposite.op (Over.mk (a i))))
    (eA : (Scheme.Modules.pullback
      (AlgSpace.ofScheme.preimage ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom))).obj
        ((Scheme.Modules.pullback
          (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ≅
      SheafOfModules.free (I i))
    (hx : ∀ j, x j = (eW (Over.mk (a i))).inv.hom (ULift.up (eA.inv.app ⊤
      ((SheafOfModules.freeSection (R := (W i).U.ringCatSheaf) j).eval
        (Opposite.op ⊤)))))
    (Y' : Over V) (q : Y' ⟶ Over.mk (a i)) (Z : Over Y') :
    ∃ Φ : (Scheme.Modules.pullback
        (AlgSpace.ofScheme.preimage
          (Z.left.left.chart.inv ≫ Z.left.hom.hom.φ ≫ V.chart.hom))).obj
          ((Scheme.Modules.pullback
            (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ≅
        SheafOfModules.free (R := Z.left.left.U.ringCatSheaf) (I i),
      (∀ j, Φ.hom.app ⊤
        (((eW Z.left).hom.hom (NVs.val.map (Z.hom ≫ q).op (x j))).down) =
          (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
            (Opposite.op ⊤)) ∧
      (∀ j, Φ.hom.app ⊤ (Φ.inv.app ⊤
        ((SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
          (Opposite.op ⊤))) =
          (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
            (Opposite.op ⊤)) ∧
      Function.Injective (Φ.hom.app ⊤) := by
  have stepW : ∀ (W₀ : Over V) (z), (eW W₀).hom.hom ((eW W₀).inv.hom z) = z :=
    fun W₀ z => ConcreteCategory.congr_hom (Iso.inv_hom_id (eW W₀)) z
  let A : Over V := Over.mk (a i)
  let kZ : Z.left ⟶ A := Z.hom ≫ q
  let hkZ : Z.left.left.U ⟶ (W i).U :=
    AlgSpace.ofScheme.preimage (Z.left.left.chart.inv ≫ kZ.left.hom.φ ≫ (W i).chart.hom)
  let pA : (W i).U ⟶ V.U :=
    AlgSpace.ofScheme.preimage ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom)
  let pZ : Z.left.left.U ⟶ V.U :=
    AlgSpace.ofScheme.preimage (Z.left.left.chart.inv ≫ Z.left.hom.hom.φ ≫ V.chart.hom)
  obtain ⟨hbZ, hformZ⟩ := hrestr kZ
  have hbZ' : hkZ ≫ pA = pZ := hbZ
  let compWZ : (Scheme.Modules.pullback hkZ).obj ((Scheme.Modules.pullback pA).obj
      ((Scheme.Modules.pullback
        (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E)) ≅
      (Scheme.Modules.pullback pZ).obj
        ((Scheme.Modules.pullback
          (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) :=
    (Scheme.Modules.pullbackComp hkZ pA).app _ ≪≫ (Scheme.Modules.pullbackCongr hbZ').app _
  let ΦZ : (Scheme.Modules.pullback pZ).obj
      ((Scheme.Modules.pullback
        (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ≅
      SheafOfModules.free (R := Z.left.left.U.ringCatSheaf) (I i) :=
    compWZ.symm ≪≫ (Scheme.Modules.pullback hkZ).mapIso eA ≪≫
      SheafOfModules.pullbackObjFreeIso hkZ.toRingCatSheafHom (I i)
  have hΦbasis : ∀ j, ΦZ.hom.app ⊤
      (compWZ.hom.app ⊤ (hkZ.pullbackSections _ ⊤ (eA.inv.app ⊤
        ((SheafOfModules.freeSection (R := (W i).U.ringCatSheaf) j).eval
          (Opposite.op ⊤))))) =
      (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
        (Opposite.op ⊤) :=
    fun j => compW_symm_mapIso_pullbackSections_basis hkZ pA pZ hbZ' _ eA j
  have hΦinv : ∀ j, ΦZ.hom.app ⊤ (ΦZ.inv.app ⊤
      ((SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
        (Opposite.op ⊤))) =
      (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
        (Opposite.op ⊤) := by
    intro j
    have h := ConcreteCategory.congr_hom
      (congrArg (fun φ : SheafOfModules.free (R := Z.left.left.U.ringCatSheaf) (I i) ⟶
          SheafOfModules.free (R := Z.left.left.U.ringCatSheaf) (I i) =>
        φ.val.app (Opposite.op ⊤)) ΦZ.inv_hom_id)
      ((SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
        (Opposite.op ⊤))
    exact h
  have hinjΦ : Function.Injective (ΦZ.hom.app ⊤) := by
    refine Function.LeftInverse.injective (g := ΦZ.inv.app ⊤) ?_
    intro y
    have h := ConcreteCategory.congr_hom
      (congrArg (fun φ : (Scheme.Modules.pullback pZ).obj
            ((Scheme.Modules.pullback
              (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ⟶
          (Scheme.Modules.pullback pZ).obj
            ((Scheme.Modules.pullback
              (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) =>
        φ.val.app (Opposite.op ⊤)) ΦZ.hom_inv_id) y
    exact h
  have hkeyZ : ∀ j, ΦZ.hom.app ⊤
      (((eW Z.left).hom.hom (NVs.val.map kZ.op (x j))).down) =
      (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
        (Opposite.op ⊤) := by
    intro j
    have h1 := hformZ (x j)
    have h2 : ((eW A).hom.hom (x j)).down =
        eA.inv.app ⊤ ((SheafOfModules.freeSection (R := (W i).U.ringCatSheaf) j).eval
          (Opposite.op ⊤)) := by
      rw [hx j]
      show ((eW A).hom.hom ((eW A).inv.hom (ULift.up (eA.inv.app ⊤
        ((SheafOfModules.freeSection (R := (W i).U.ringCatSheaf) j).eval
          (Opposite.op ⊤)))))).down = _
      rw [stepW A (ULift.up (eA.inv.app ⊤
        ((SheafOfModules.freeSection (R := (W i).U.ringCatSheaf) j).eval
          (Opposite.op ⊤))))]
    rw [h2] at h1
    refine (congrArg (ΦZ.hom.app ⊤) h1).trans ?_
    show ΦZ.hom.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction hkZ).unit.app _ ≫
      (Scheme.Modules.pushforward hkZ).map
        (((Scheme.Modules.pullbackComp hkZ pA).app _ ≪≫
          (Scheme.Modules.pullbackCongr hbZ').app _).hom)).app ⊤ _) = _
    rw [adjMap_app_eq_pullbackSections hkZ pA pZ hbZ' _ _]
    exact hΦbasis j
  exact ⟨ΦZ, hkeyZ, hΦinv, hinjΦ⟩

/-- The family of trivializations of the chart pullback of `E` over the pieces of a cover:
for each piece `i`, an isomorphism from the pullback of the chart pullback of `E` along the
cover piece map to a free sheaf on `I i`. -/
private noncomputable def pieceTrivializationFamily {Y : Scheme.{u}}
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Y) (E : Y.Modules)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hU : ∀ i, (W i).U = 𝒰.X i) (I : 𝒰.I₀ → Type u) : Type u :=
  ∀ i, (Scheme.Modules.pullback ((hU i) ▸ (𝒰.f i))).obj
    ((Scheme.Modules.pullback
      (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ≅
    SheafOfModules.free (I i)

/-- Transport a trivialization of a pulled-back module along an equality of morphisms:
the pullback congruence at the module, composed with the trivialization of the pullback
along the equal morphism. -/
private noncomputable def transportedFreeIso {S T : Scheme.{u}} {I : Type u} {f f' : S ⟶ T}
    (h : f = f') (NV : T.Modules)
    (e : (Scheme.Modules.pullback f').obj NV ≅
      SheafOfModules.free I) :
    (Scheme.Modules.pullback f).obj NV ≅
      SheafOfModules.free I :=
  (Scheme.Modules.pullbackCongr h).app NV ≪≫ e

/-- The conclusion package of `pieceIso_key`, as a standalone proposition: comparison
data `NVs`, `eV` and `eW` at `V`, the transported basis family `x` at `Over.mk (a i)`
(each `x j` is the inverse of `eW` at `Over.mk (a i)` applied to the universe lift of
the transported trivialization inverse applied to the standard basis section at `j`),
the hom-after-inv identity and injectivity for `eW`, and the basis isomorphisms `Phi`
at every object over `Y'`. -/
private def pieceIsoConclusion {Y : Scheme.{u}}
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Y)
    (E : Y.Modules) (hE : E.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : ∀ i, W i ⟶ V) (hU : ∀ i, (W i).U = 𝒰.X i)
    (hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom) = (hU i) ▸ (𝒰.f i))
    (hbase : ∀ i, schemeChartToBase (W i) (HodgeAtoms.Stack.ofPresheafHom g.hom) =
      ((hU i) ▸ (𝒰.f i)) ≫ schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))
    (I : 𝒰.I₀ → Type u) (hIfin : ∀ i, Finite (I i))
    (eI : pieceTrivializationFamily X g E V 𝒰 W hU I)
    (i : 𝒰.I₀) (Y' : Over V) (q : Y' ⟶ Over.mk (a i)) : Prop :=
    ∃ (NVs : SheafOfModules.{u + 1}
        (CategoryTheory.Sheaf.over
          ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
              forget₂ CommRingCat RingCat,
            chartRealizationStructureRingPresheaf_isSheaf X⟩ V))
      (eV : ((etaleModuleRealization X Y g E hE).over V) ≅ NVs)
      (eW : ∀ (W₀ : Over V), NVs.val.obj (Opposite.op W₀) ≅
        (ModuleCat.uliftFunctor.{u + 1, u}
          ((CategoryTheory.Sheaf.over
              ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
                  forget₂ CommRingCat RingCat,
                chartRealizationStructureRingPresheaf_isSheaf X⟩ V).obj.obj
              (Opposite.op W₀))).obj
          ((ModuleCat.restrictScalars
            ((representedGlobalSectionsEvaluation W₀.left.U).toRingHom.comp
              (globalFunctionsMap W₀.left.chart.inv.hom))).obj
            (((Scheme.Modules.pullback
              (AlgSpace.ofScheme.preimage
                (W₀.left.chart.inv ≫ W₀.hom.hom.φ ≫ V.chart.hom))).obj
              ((Scheme.Modules.pullback
                (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E)).val.obj
                (Opposite.op ⊤))))
      (x : I i → NVs.val.obj (Opposite.op (Over.mk (a i)))),
      (∀ j, x j = (eW (Over.mk (a i))).inv.hom (ULift.up
        ((transportedFreeIso (hpre i) _ (eI i)).inv.app ⊤
          ((SheafOfModules.freeSection (R := (W i).U.ringCatSheaf) j).eval
            (Opposite.op ⊤))))) ∧
      (∀ (W₀ : Over V) (z), (eW W₀).hom.hom ((eW W₀).inv.hom z) = z) ∧
      (∀ W₀ : Over V, Function.Injective ((eW W₀).hom.hom)) ∧
      ∀ Z : Over Y', ∃ Φ : (Scheme.Modules.pullback
          (AlgSpace.ofScheme.preimage
            (Z.left.left.chart.inv ≫ Z.left.hom.hom.φ ≫ V.chart.hom))).obj
            ((Scheme.Modules.pullback
              (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ≅
          SheafOfModules.free (R := Z.left.left.U.ringCatSheaf) (I i),
        (∀ j, Φ.hom.app ⊤
          (((eW Z.left).hom.hom (NVs.val.map (Z.hom ≫ q).op (x j))).down) =
            (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
              (Opposite.op ⊤)) ∧
        (∀ j, Φ.hom.app ⊤ (Φ.inv.app ⊤
          ((SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
            (Opposite.op ⊤))) =
            (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
              (Opposite.op ⊤)) ∧
        Function.Injective (Φ.hom.app ⊤)

/-- The comparison package for a trivializing piece, with the key basis computation at
every object over the piece: the transported basis sections, chosen once on
`Over.mk (a i)`, are sent by the comparison identification at any object over the piece
to the standard basis sections. -/
private theorem pieceIso_key {Y : Scheme.{u}}
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Y)
    (E : Y.Modules) (hE : E.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : ∀ i, W i ⟶ V) (hU : ∀ i, (W i).U = 𝒰.X i)
    (hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom) = (hU i) ▸ (𝒰.f i))
    (hbase : ∀ i, schemeChartToBase (W i) (HodgeAtoms.Stack.ofPresheafHom g.hom) =
      ((hU i) ▸ (𝒰.f i)) ≫ schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))
    (I : 𝒰.I₀ → Type u) (hIfin : ∀ i, Finite (I i))
    (eI : pieceTrivializationFamily X g E V 𝒰 W hU I)
    (i : 𝒰.I₀) (Y' : Over V) (q : Y' ⟶ Over.mk (a i))
    (hcmp : let S := (ofAlgSpace X).toSchPseudofunctor
      let gT : S.StrongTrans (schemeStack Y).toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom g.hom
      let R_sheaf : Sheaf (schemeObjectSite S) RingCat.{u + 1} :=
        ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
      let M := etaleModuleRealization X Y g E hE
      ∀ (V₁ : InducedCategory (AlgebraicSpaceEtaleObject S)
        (fun A : SchemeChartEtaleObjectData S => A.object)),
        let fV := schemeChartToBase V₁ gT
        let NV := (Scheme.Modules.pullback fV).obj E
        let hW (W₀ : Over V₁) : W₀.left.U ⟶ V₁.U :=
          AlgSpace.ofScheme.preimage (W₀.left.chart.inv ≫ W₀.hom.hom.φ ≫ V₁.chart.hom)
        let NW (W₀ : Over V₁) : W₀.left.U.Modules :=
          (Scheme.Modules.pullback (hW W₀)).obj NV
        let NV_mod (W₀ : Over V₁) :
            ModuleCat.{u} (((R_sheaf.over V₁).obj).obj (Opposite.op W₀)) :=
          (ModuleCat.restrictScalars
            ((representedGlobalSectionsEvaluation W₀.left.U).toRingHom.comp
              (globalFunctionsMap W₀.left.chart.inv.hom))).obj
            ((NW W₀).val.obj (Opposite.op ⊤))
        ∃ (hNV : NV.IsQuasicoherent)
          (NVs : SheafOfModules.{u + 1} (R_sheaf.over V₁))
          (eV : M.over V₁ ≅ NVs)
          (eW : ∀ (W₀ : Over V₁),
            NVs.val.obj (Opposite.op W₀) ≅
              (ModuleCat.uliftFunctor.{u + 1, u}
                (((R_sheaf.over V₁).obj).obj (Opposite.op W₀))).obj (NV_mod W₀)),
          (SheafOfModules.isQuasicoherent (R_sheaf.over V₁)) (M.over V₁) ∧
          (∀ {W' W₀ : Over V₁} (k : W' ⟶ W₀),
            let hk : W'.left.U ⟶ W₀.left.U :=
              AlgSpace.ofScheme.preimage (W'.left.chart.inv ≫ k.left.hom.φ ≫ W₀.left.chart.hom)
            ∃ (hbase : hk ≫ hW W₀ = hW W'),
              let compW : (Scheme.Modules.pullback hk).obj (NW W₀) ≅ NW W' :=
                (Scheme.Modules.pullbackComp hk (hW W₀)).app NV ≪≫
                  (Scheme.Modules.pullbackCongr hbase).app NV
              let adjMap :=
                (Scheme.Modules.pullbackPushforwardAdjunction hk).unit.app (NW W₀) ≫
                  (Scheme.Modules.pushforward hk).map compW.hom
              ∀ (s : NVs.val.obj (Opposite.op W₀)),
                ((eW W').hom.hom (NVs.val.map k.op s)).down =
                  (adjMap.app ⊤) (((eW W₀).hom.hom s).down)) ∧
          (∀ (W₀ : Over V₁) (m : (M.over V₁).val.obj (Opposite.op W₀)),
            let compIso :
                NW W₀ ≅ (Scheme.Modules.pullback (schemeChartToBase W₀.left gT)).obj E :=
              (Scheme.Modules.pullbackComp (hW W₀) fV).app E ≪≫
                (Scheme.Modules.pullbackCongr
                  (chartRealizationRestrictionBaseCompatibility S Y
                    (Opposite.op V₁) (Opposite.op W₀.left) W₀.hom.op gT)).app E
            ((eW W₀).hom.hom ((eV.hom.val.app (Opposite.op W₀)).hom m)).down =
              (compIso.inv.app ⊤) m.down)) :
    pieceIsoConclusion X g E hE V 𝒰 W a hU hpre hbase I hIfin eI i Y' q := by
  obtain ⟨hNVc, NVs, eV, eW, hqc, hrestr, hsec⟩ := hcmp V
  let A : Over V := Over.mk (a i)
  let eA : (Scheme.Modules.pullback
      (AlgSpace.ofScheme.preimage ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom))).obj
        ((Scheme.Modules.pullback
          (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ≅
      SheafOfModules.free (I i) :=
    transportedFreeIso (hpre i) _ (eI i)
  let x : I i → NVs.val.obj (Opposite.op A) := fun j =>
    (eW A).inv.hom (ULift.up (eA.inv.app ⊤
      ((SheafOfModules.freeSection (R := (W i).U.ringCatSheaf) j).eval
        (Opposite.op ⊤))))
  have stepW : ∀ (W₀ : Over V) (z), (eW W₀).hom.hom ((eW W₀).inv.hom z) = z :=
    fun W₀ z => ConcreteCategory.congr_hom (Iso.inv_hom_id (eW W₀)) z
  have hinj_eW_all : ∀ W₀ : Over V, Function.Injective ((eW W₀).hom.hom) := by
    intro W₀
    refine Function.LeftInverse.injective (g := (eW W₀).inv.hom) ?_
    intro z
    exact ConcreteCategory.congr_hom (Iso.hom_inv_id (eW W₀)) z
  exact ⟨NVs, eV, eW, x, fun j => rfl, stepW, hinj_eW_all, fun Z =>
    pieceKeyZ X g E V 𝒰 W a I i NVs eW hrestr x eA (fun j => rfl) Y' q Z⟩

/-- A bundled-module basis criterion through restriction of scalars along a bijective
ring homomorphism and a universe lift: if a morphism and an identification with the
lifted restricted module send a basis (indexed by the lift of `I`) to a basis over the
target ring, index by index after lowering the lift, then the morphism is bijective. -/
private theorem bijective_of_restrictScalars_basis
    {R : Type vR} [CommRing R] {S : Type vS} [Ring S] {I : Type vI}
    {P Q : ModuleCat.{max vN vLift} R} {N : ModuleCat.{vN} S}
    (ρ : R →+* S) (hρ : Function.Bijective ρ) (f : P ⟶ Q)
    (e : Q ≅ (ModuleCat.uliftFunctor.{vLift, vN} R).obj
      ((ModuleCat.restrictScalars ρ).obj N))
    (bP : Module.Basis (ULift.{vLift} I) R P)
    (bN : Module.Basis I S N)
    (hbasis : ∀ j, ((e.hom.hom (f.hom (bP (ULift.up j)))).down) = bN j) :
    Function.Bijective f.hom := by
  let D : ModuleCat.{vN} R := (ModuleCat.restrictScalars ρ).obj N
  let bS : Module.Basis I S D := bN
  have hsmul : ∀ (c : S) (x : D),
      ((RingEquiv.ofBijective ρ hρ).symm c) • x = c • x := by
    intro c x
    rw [ModuleCat.restrictScalars.smul_def]
    have hcc : ρ ((RingEquiv.ofBijective ρ hρ).symm c) = c :=
      (RingEquiv.ofBijective_apply ρ hρ _).symm.trans
        (RingEquiv.apply_symm_apply _ c)
    rw [hcc]
    rfl
  have key : ∀ j,
      ((ULift.moduleEquiv (R := R) (M := D)).toLinearMap.comp (f ≫ e.hom).hom)
          ((bP.reindex Equiv.ulift) j) =
        (bS.mapCoeffs (RingEquiv.ofBijective ρ hρ).symm hsmul) j := by
    intro j
    rw [show (bP.reindex Equiv.ulift) j = bP (ULift.up j) by
      simp [Module.Basis.reindex_apply],
      show (bS.mapCoeffs (RingEquiv.ofBijective ρ hρ).symm hsmul) j = bN j by
        rw [Module.Basis.mapCoeffs_apply]
        rfl]
    show ((e.hom.hom (f.hom (bP (ULift.up j)))).down) = bN j
    exact hbasis j
  have hG : Function.Bijective
      ((ULift.moduleEquiv (R := R) (M := D)).toLinearMap.comp (f ≫ e.hom).hom) :=
    Stacks.bijective_of_basis_eq (bP.reindex Equiv.ulift)
      (bS.mapCoeffs (RingEquiv.ofBijective ρ hρ).symm hsmul) _ key
  have hcomp : Function.Bijective (ULift.down ∘ ⇑(f ≫ e.hom).hom) := hG
  have hfe : Function.Bijective ⇑(f ≫ e.hom).hom :=
    Function.Bijective.of_comp_left hcomp ULift.down_injective
  have hcomp2 : Function.Bijective (⇑e.hom.hom ∘ ⇑f.hom) := hfe
  have hinj_e : Function.Injective ⇑e.hom.hom :=
    e.toLinearEquiv.bijective.injective
  exact Function.Bijective.of_comp_left hcomp2 hinj_e

/-- The free morphism determined by the transported basis sections on a trivializing
piece is an isomorphism: at every object over the piece it carries the free basis to the
transported scheme basis, transported across the chart ring equivalence, the universe
lift and the comparison identification. -/
private theorem piIso_of_key {Y : Scheme.{u}}
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Y) (E : Y.Modules)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : ∀ i, W i ⟶ V) (I : 𝒰.I₀ → Type u) (hIfin : ∀ i, Finite (I i)) (i : 𝒰.I₀)
    (Y' : Over V) (q : Y' ⟶ Over.mk (a i))
    (NVs : SheafOfModules.{u + 1}
      (CategoryTheory.Sheaf.over
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat,
          chartRealizationStructureRingPresheaf_isSheaf X⟩ V))
    (eW : ∀ (W₀ : Over V), NVs.val.obj (Opposite.op W₀) ≅
      (ModuleCat.uliftFunctor.{u + 1, u}
        ((CategoryTheory.Sheaf.over
            ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
                forget₂ CommRingCat RingCat,
              chartRealizationStructureRingPresheaf_isSheaf X⟩ V).obj.obj
            (Opposite.op W₀))).obj
        ((ModuleCat.restrictScalars
          ((representedGlobalSectionsEvaluation W₀.left.U).toRingHom.comp
            (globalFunctionsMap W₀.left.chart.inv.hom))).obj
          (((Scheme.Modules.pullback
            (AlgSpace.ofScheme.preimage
              (W₀.left.chart.inv ≫ W₀.hom.hom.φ ≫ V.chart.hom))).obj
            ((Scheme.Modules.pullback
              (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E)).val.obj
              (Opposite.op ⊤))))
    (x : I i → NVs.val.obj (Opposite.op (Over.mk (a i))))
    (stepW : ∀ (W₀ : Over V) (z), (eW W₀).hom.hom ((eW W₀).inv.hom z) = z)
    (hinj_eW_all : ∀ W₀ : Over V, Function.Injective ((eW W₀).hom.hom))
    (hΦpkg : ∀ Z : Over Y', ∃ Φ : (Scheme.Modules.pullback
        (AlgSpace.ofScheme.preimage
          (Z.left.left.chart.inv ≫ Z.left.hom.hom.φ ≫ V.chart.hom))).obj
          ((Scheme.Modules.pullback
            (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) ≅
        SheafOfModules.free (R := Z.left.left.U.ringCatSheaf) (I i),
      (∀ j, Φ.hom.app ⊤
        (((eW Z.left).hom.hom (NVs.val.map (Z.hom ≫ q).op (x j))).down) =
          (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
            (Opposite.op ⊤)) ∧
      (∀ j, Φ.hom.app ⊤ (Φ.inv.app ⊤
        ((SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
          (Opposite.op ⊤))) =
          (SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
            (Opposite.op ⊤)) ∧
      Function.Injective (Φ.hom.app ⊤))
    (τ : ULift.{u+1} (I i) → (NVs.over Y').sections)
    (πN : SheafOfModules.free (ULift.{u+1} (I i)) ⟶ NVs.over Y')
    (hπN : πN = (NVs.over Y').freeHomEquiv.symm τ)
    (hτval : ∀ (Z : Over Y') (j : I i),
      (τ (ULift.up j)).eval (Opposite.op Z) =
        NVs.val.map (Z.hom ≫ q).op (x j)) :
    IsIso πN := by
  classical
  haveI := hIfin i
  let S := (ofAlgSpace X).toSchPseudofunctor
  let Rc : CategoryTheory.Sheaf (schemeObjectSite S) CommRingCat.{u+1} :=
    ⟨chartRealizationStructureRingPresheaf S,
      (Presheaf.isSheaf_iff_isSheaf_forget (J := schemeObjectSite S)
        (P' := chartRealizationStructureRingPresheaf S)
        (forget CommRingCat.{u+1})).mpr
        ((Presheaf.isSheaf_iff_isSheaf_forget (J := schemeObjectSite S)
          (P' := chartRealizationStructureRingPresheaf S ⋙ forget₂ CommRingCat RingCat)
          (forget RingCat.{u+1})).mp
          (chartRealizationStructureRingPresheaf_isSheaf X))⟩
  apply Stacks.SheafOfModules.isIso_of_bijective_val_app πN
  intro Zop
  obtain ⟨Z⟩ := Zop
  let kZ : Z.left ⟶ Over.mk (a i) := Z.hom ≫ q
  obtain ⟨ΦZ, hkeyZ, hΦinv, hinjΦ⟩ := hΦpkg Z
  let pZ : Z.left.left.U ⟶ V.U :=
    AlgSpace.ofScheme.preimage (Z.left.left.chart.inv ≫ Z.left.hom.hom.φ ≫ V.chart.hom)
  let pZiso : Z.left.left.object.V.obj ≅ yoneda.obj Z.left.left.U :=
    { hom := Z.left.left.chart.hom.hom
      inv := Z.left.left.chart.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom Z.left.left.chart.hom_inv_id
      inv_hom_id := by
        change Z.left.left.chart.inv.hom ≫ Z.left.left.chart.hom.hom = 𝟙 _
        exact congrArg InducedCategory.Hom.hom Z.left.left.chart.inv_hom_id }
  let σZ : globalFunctions Z.left.left.object.V.obj ≃+* Γ(Z.left.left.U, ⊤) :=
    globalFunctionsEquivOfIso pZiso
  haveI : IsIso (ΦZ.inv.val.app (Opposite.op ⊤)) :=
    Stacks.Root.SheafOfModules.isIso_val_app_of_isIso ΦZ.inv ΦZ.isIso_inv _
  obtain ⟨b_scheme, hb_scheme⟩ :=
    schemeFreeTopBasis_exists (T := Z.left.left.U) (I := I i)
  set bN := b_scheme.map (asIso (ΦZ.inv.val.app (Opposite.op ⊤))).toLinearEquiv with hbN
  haveI : Finite (ULift.{u+1} (I i)) := Finite.of_equiv _ Equiv.ulift.symm
  let bdom := TauCeti.SheafOfModules.freeBasis (R := (Rc.over V).over Y')
    (ULift.{u+1} (I i)) (Opposite.op Z)
  have h1 : ∀ j, πN.val.app (Opposite.op Z) (bdom (ULift.up j)) =
      NVs.val.map kZ.op (x j) := by
    intro j
    have hsec := congrArg (fun s => s.eval (Opposite.op Z))
      (SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection τ (ULift.up j))
    rw [hπN]
    exact (congrArg (((NVs.over Y').freeHomEquiv.symm τ).val.app (Opposite.op Z))
      (TauCeti.SheafOfModules.freeBasis_apply (R := (Rc.over V).over Y')
        (ULift.{u+1} (I i)) (Opposite.op Z) (ULift.up j))).trans
      (hsec.trans (hτval Z j))
  have h1' : ∀ j, (πN.val.app (Opposite.op Z)).hom (bdom (ULift.up j)) =
      NVs.val.map kZ.op (x j) := h1
  let ρZ : ↑(((Rc.over V).over Y').obj.obj (Opposite.op Z)) →+* Γ(Z.left.left.U, ⊤) :=
    (representedGlobalSectionsEvaluation Z.left.left.U).toRingHom.comp
      (globalFunctionsMap Z.left.left.chart.inv.hom)
  have hρZ : Function.Bijective ρZ := by
    have heq : ∀ s, ρZ s = σZ s :=
      fun s => (globalFunctionsEquivOfIso_apply pZiso s).symm
    have hfun : ⇑ρZ = ⇑σZ := funext heq
    rw [hfun]
    exact (globalFunctionsEquivOfIso pZiso).bijective
  have hbasis : ∀ j, (((eW Z.left).hom.hom
      ((πN.val.app (Opposite.op Z)).hom (bdom (ULift.up j)))).down) = bN j := by
    intro j
    have hbNj : bN j = ΦZ.inv.app ⊤
        ((SheafOfModules.freeSection (R := Z.left.left.U.ringCatSheaf) j).eval
          (Opposite.op ⊤)) := by
      simp only [hbN, Module.Basis.map_apply, CategoryTheory.Iso.toLinearEquiv_apply,
        hb_scheme]
      rfl
    rw [h1' j, hbNj]
    show (((eW Z.left).hom.hom (NVs.val.map (Z.hom ≫ q).op (x j))).down) = _
    refine hinjΦ ?_
    exact (hkeyZ j).trans (hΦinv j).symm
  exact bijective_of_restrictScalars_basis ρZ hρZ (πN.val.app (Opposite.op Z))
    (eW Z.left) bdom bN hbasis

/-- On a trivializing piece of the chart pullback, the restricted étale realization admits
a finite family of generating sections, indexed by the lift of `I i` to the universe of the
site, whose induced morphism from the free module is an isomorphism: the basis sections of
the free trivialization, pulled back along the chart maps, generate the restricted
realization freely. -/
private theorem pieceGeneratingSectionsIso
    {Y : Scheme.{u}}
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Y)
    (E : Y.Modules) (hE : E.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : ∀ i, W i ⟶ V) (hU : ∀ i, (W i).U = 𝒰.X i)
    (hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom) = (hU i) ▸ (𝒰.f i))
    (hbase : ∀ i, schemeChartToBase (W i) (HodgeAtoms.Stack.ofPresheafHom g.hom) =
      ((hU i) ▸ (𝒰.f i)) ≫ schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))
    (I : 𝒰.I₀ → Type u) (hIfin : ∀ i, Finite (I i))
    (eI : pieceTrivializationFamily X g E V 𝒰 W hU I)
    (i : 𝒰.I₀) (Y' : Over V) (q : Y' ⟶ Over.mk (a i)) :
    ∃ G : (((etaleModuleRealization X Y g E hE).over V).over Y').GeneratingSections,
      IsIso G.π ∧ Finite G.I ∧ G.I = ULift.{u+1} (I i) := by
  classical
  let S := (ofAlgSpace X).toSchPseudofunctor
  let gT : S.StrongTrans (schemeStack Y).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom g.hom
  have hPk := pieceIso_key X g E hE V 𝒰 W a hU hpre hbase I hIfin eI i Y' q
    (etaleModuleRestrictionComparison X Y g E hE)
  unfold pieceIsoConclusion at hPk
  obtain ⟨NVs, eV, eW, x, _hx, stepW, hinj_eW_all, hΦpkg⟩ := hPk
  haveI := hIfin i
  let τ : ULift.{u+1} (I i) → (NVs.over Y').sections := fun j =>
    (SheafOfModules.overSectionsEquiv NVs Y').symm
      (NVs.val.map q.op (x j.down))
  let πN : SheafOfModules.free (ULift.{u+1} (I i)) ⟶ NVs.over Y' :=
    (NVs.over Y').freeHomEquiv.symm τ
  have hτval : ∀ (Z : Over Y') (j : I i),
      (τ (ULift.up j)).eval (Opposite.op Z) =
        NVs.val.map (Z.hom ≫ q).op (x j) := by
    intro Z j
    show PresheafOfModules.sections.eval
        ((SheafOfModules.overSectionsEquiv NVs Y').symm
          (NVs.val.map q.op (x j))) (Opposite.op Z) = _
    refine (SheafOfModules.overSectionsEquiv_symm_apply_eval (M := NVs) (X := Y')
      (NVs.val.map q.op (x j)) Z).trans ?_
    rw [← PresheafOfModules.map_comp_apply, ← op_comp]
  have hπiso : IsIso πN := by
    exact piIso_of_key X g E V 𝒰 W a I hIfin i Y' q NVs eW x stepW hinj_eW_all
      hΦpkg τ πN rfl hτval
  haveI := hπiso
  let eFree : SheafOfModules.free (ULift.{u+1} (I i)) ≅
      (((etaleModuleRealization X Y g E hE).over V).over Y') :=
    asIso πN ≪≫ ((SheafOfModules.overFunctor _ Y').mapIso eV).symm
  refine ⟨Stacks.SheafOfModules.GeneratingSections.ofIsoFree eFree, ?_, ?_, rfl⟩
  · rw [Stacks.SheafOfModules.GeneratingSections.ofIsoFree_π]
    exact eFree.isIso_hom
  · show Finite (ULift.{u+1} (I i))
    infer_instance

/-- The small étale pullback of a finite locally free scheme module is finite locally free. -/
@[blueprint "fixed_source_quasi_coherent_pullback_finite_locally_free"]
theorem quasiCoherentPullback_isFiniteLocallyFree {Y : Scheme.{u}}
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Y)
    (E : Y.Modules) (hE : E.IsQuasicoherent) (h : Scheme.Modules.isFiniteLocallyFree Y E) :
    SheafOfModules.isFiniteLocallyFree ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
      (quasiCoherentPullback X Y g E hE) := by
  refine ⟨?_, ?_⟩
  · exact etaleModuleRealization_isLocallyFree X Y g E hE h
  · have hOver : ∀ (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)),
        ((etaleModuleRealization X Y g E hE).over V).IsFinitePresentation := by
      intro V
      have hV : Scheme.Modules.isFiniteLocallyFree V.U
          ((Scheme.Modules.pullback
            (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj E) :=
        etaleRealizationChartPullback_isFiniteLocallyFree X Y g E h V
      obtain ⟨𝒰, h𝒰⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover _).mp hV
      classical
      let S := (ofAlgSpace X).toSchPseudofunctor
      let gT : S.StrongTrans (schemeStack Y).toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom g.hom
      choose I hIfin eINonempty using h𝒰
      let eI := fun i => Classical.choice (eINonempty i)
      have hiso : ∀ {A B : AlgSpace.{u}} (e : A ≅ B), IsEtaleSpaceHom e.hom := by
        intro A B e
        refine isEtaleSpaceHom_of_isPullback e.hom (fun T t => ?_)
        refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, t ≫ e.inv.hom,
          yoneda.map (𝟙 T), ?_, ?_⟩
        · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
        · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
            (inferInstance : Etale (𝟙 T))
      have htoX : IsRepresentableWith (HoldsViaSome @Etale) V.toX := by
        have h1 : IsRepresentableWith (HoldsViaSome @Etale)
            (HodgeAtoms.Stack.ofPresheafHom V.chart.inv.hom) :=
          (isEtaleSpaceHom_iff _).mp (hiso V.chart.symm)
        exact compositionRepresentableEtale _ _ h1 V.object.isEtale
      let objW : 𝒰.I₀ → AlgebraicSpaceEtaleObject S := fun i =>
        { V := AlgSpace.ofScheme.obj (𝒰.X i)
          v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝒰.f i))).vcomp V.toX
          isEtale := compositionRepresentableEtale _ _
            ((isEtaleSpaceHom_iff _).mp
              ((schemeYoneda_morphism_isEtale_iff V.U (𝒰.X i) (𝒰.f i)).1 inferInstance)) htoX }
      let W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject S)
          (fun A : SchemeChartEtaleObjectData S => A.object) := fun i =>
        ⟨objW i, 𝒰.X i, Iso.refl _⟩
      let a : ∀ i, W i ⟶ V := fun i => InducedCategory.homMk
        (EtaleSiteHom.ofComponents (U := objW i) (V := V.object)
          (AlgSpace.ofScheme.map (𝒰.f i) ≫ V.chart.inv)
          (fun T x => Iso.refl _) (by intros T T' u x; exact Subsingleton.elim _ _))
      have hφ : ∀ i, (a i).hom.φ = AlgSpace.ofScheme.map (𝒰.f i) ≫ V.chart.inv :=
        fun _ => rfl
      have hbase : ∀ i, schemeChartToBase (W i) gT =
          (𝒰.f i) ≫ schemeChartToBase V gT := by
        intro i
        have hmap : yoneda.map (schemeChartToBase (W i) gT) =
            yoneda.map ((𝒰.f i) ≫ schemeChartToBase V gT) := by
          simp only [schemeChartToBase, Functor.map_preimage, yoneda.map_comp]
          ext c x
          rfl
        exact yoneda.map_injective hmap
      have hU : ∀ i, (W i).U = 𝒰.X i := fun i => rfl
      have hpre : ∀ i, AlgSpace.ofScheme.preimage
          ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom) = (hU i) ▸ (𝒰.f i) := by
        intro i
        have hchart : (W i).chart = Iso.refl _ := rfl
        simp only [hφ i, hchart, Iso.refl_inv, Category.comp_id,
          Iso.inv_hom_id, Category.assoc, AlgSpace.ofScheme.preimage_comp]
        change AlgSpace.ofScheme.preimage (𝟙 (AlgSpace.ofScheme.obj (𝒰.X i))) ≫
            AlgSpace.ofScheme.preimage (AlgSpace.ofScheme.map (𝒰.f i)) = (hU i) ▸ (𝒰.f i)
        rw [Functor.preimage_id, Functor.preimage_map, Category.id_comp]
      have hB := etaleRealizationCover_coversTop X V 𝒰 W a hU hpre
      haveI : ∀ (p : Σ (i : 𝒰.I₀) (Y' : Over V), Y' ⟶ Over.mk (a i)),
          (((etaleModuleRealization X Y g E hE).over V).over p.2.1).IsFinitePresentation := by
        rintro ⟨i, Y', q⟩
        haveI : Limits.HasPullbacks (InducedCategory (AlgebraicSpaceEtaleObject S)
            (fun A : SchemeChartEtaleObjectData S => A.object)) :=
          schemeObjectSite_hasPullbacks X
        haveI : Limits.HasBinaryProducts (Over Y') :=
          hasBinaryProducts_of_hasTerminal_and_pullbacks (Over Y')
        obtain ⟨G, hIso, hFin, _hGI⟩ :=
          pieceGeneratingSectionsIso X g E hE V 𝒰 W a hU hpre hbase I hIfin eI i Y' q
        obtain ⟨qq, hq1, hq2⟩ := generatingSectionsLocalDataOfIso G hIso hFin
        haveI := hq1
        haveI := hq2
        exact qq.isFinitePresentation
      exact SheafOfModules.IsFinitePresentation.of_coversTop
        ((etaleModuleRealization X Y g E hE).over V)
        (fun (p : Σ (i : 𝒰.I₀) (Y' : Over V), Y' ⟶ Over.mk (a i)) => p.2.1) hB
    haveI := hOver
    exact SheafOfModules.IsFinitePresentation.of_coversTop
      (etaleModuleRealization X Y g E hE)
      (fun V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) => V)
      (fun W => GrothendieckTopology.covering_of_eq_top _ (Sieve.ofObjects_id W))

end HodgeAtoms.Stack
