module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.qc_derived_subcategory_public.qcDerivedSubcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.quasicoherent_transport
public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.homology_commute
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_module_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_derived_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.etale_zariski_exact_pullback
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

private theorem auxP4 (T : Scheme.{u}) (U : T.Opens) (x : Γ(T, U)) :
    (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.hom.hom.app
        (Opposite.op ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).functor.obj U))
        (ULift.up x) =
      (toSheafify ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology
          (Opens.grothendieckTopology T))
        ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.op ⋙ T.ringCatSheaf.obj ⋙
          ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
             map := fun f => RingCat.ofHom
               (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
             map_id := by intro R; ext y; rfl
             map_comp := by intro R S T' f g; ext y; rfl } : RingCat.{u} ⥤ RingCat.{u + 1}))).app
        (Opposite.op ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).functor.obj U))
        (ULift.up x) := by
  let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
  let J := e.inverse.inducedTopology (Opens.grothendieckTopology T)
  let Q : (AsSmall.{u + 1} T.Opens)ᵒᵖ ⥤ RingCat.{u + 1} :=
    e.inverse.op ⋙ T.ringCatSheaf.obj ⋙
      ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
         map := fun f => RingCat.ofHom
           (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
         map_id := by intro R; ext y; rfl
         map_comp := by intro R S T' f g; ext y; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})
  let Rlift : Sheaf J CommRingCat.{max u (u + 1)} :=
    (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
  let compIso : (Rlift.obj ⋙ forget₂ CommRingCat RingCat.{max u (u + 1)}) ≅ Q :=
    NatIso.ofComponents (fun V => by
      let A := T.sheaf.obj.obj ((e.inverse.op).obj V)
      exact ((ULift.ringEquiv : ULift.{max u (u + 1)} A ≃+* A).trans
        (ULift.ringEquiv : ULift.{u + 1} A ≃+* A).symm).toRingCatIso) (by
      intro V W f
      ext y
      cases y
      rfl)
  have hnat : (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.hom.hom =
      (isoSheafify J
        ((sheafCompose J (forget₂ CommRingCat RingCat.{max u (u + 1)})).obj Rlift).property).hom ≫
      ((presheafToSheaf J RingCat.{max u (u + 1)}).map compIso.hom).hom := by
    simp only [zariskiLiftedCommRingSheaf]
    rfl
  have hcomp : compIso.hom.app (Opposite.op (e.functor.obj U)) (ULift.up x) =
      ULift.up x := rfl
  have hnatT := congrFun (congrArg
    (fun f => f.app (Opposite.op (e.functor.obj U))) (toSheafify_naturality (J := J) compIso.hom))
    (ULift.up x)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnatT
  rw [hcomp] at hnatT
  rw [hnat]
  simp only [NatTrans.comp_app, isoSheafify_hom]
  exact hnatT.symm

private theorem auxP6 (T : Scheme.{u}) (U : T.Opens) (x : Γ(T, U)) :
    (structureSheafComparison (schemeStack T)).inv.hom.app
        (Opposite.op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
            ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
            ((schemeEtaleComparisonFunctor T).obj
              (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj U))
        ((toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
          (structurePresheaf (schemeStack T).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat.{u + 1})).app
            (Opposite.op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
                ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
                ((schemeEtaleComparisonFunctor T).obj
                  (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj U))
            ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation U.toScheme).symm
              (T.restrictFunctorΓ.inv.app (Opposite.op U) x))) =
      (toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
        (structurePresheaf (schemeStack T).toSchPseudofunctor)).app
        (Opposite.op ((zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
            ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
            ((schemeEtaleComparisonFunctor T).obj
              (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj U))
        ((HodgeAtoms.Stack.representedGlobalSectionsEvaluation U.toScheme).symm
          (T.restrictFunctorΓ.inv.app (Opposite.op U) x)) := by
  let Y := (schemeStack T).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
  let G := zariskiRestrictionSiteFunctor Y T chart.v chart.isEtale
  let γ := (HodgeAtoms.Stack.representedGlobalSectionsEvaluation U.toScheme).symm
    (T.restrictFunctorΓ.inv.app (Opposite.op U) x)
  let K := etaleTopology Y
  have hT : IsDeligneMumford (schemeStack T) :=
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
  have hRing : Presheaf.IsSheaf K
      (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat.{u + 1}) :=
    structurePresheaf_isSheaf (schemeStack T)
  have hComm : Presheaf.IsSheaf K (structurePresheaf Y) :=
    Presheaf.isSheaf_of_isSheaf_comp K _ (forget₂ CommRingCat RingCat.{u + 1}) hRing
  have hAPI := structureSheafComparison_inv_inv_app_apply hT hRing hComm (G.obj U)
    ((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat.{u + 1})).app
      (Opposite.op (G.obj U)) γ)
  have keyR : (isoSheafify K hRing).inv.app (Opposite.op (G.obj U))
      ((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat.{u + 1})).app
        (Opposite.op (G.obj U)) γ) = γ := by
    rw [isoSheafify_inv]
    exact congrFun (congrArg (fun f => f.app (Opposite.op (G.obj U)))
      (toSheafify_sheafifyLift K (𝟙 (structurePresheaf Y ⋙
        forget₂ CommRingCat RingCat.{u + 1})) hRing)) γ
  have keyC : (isoSheafify K hComm).inv.app (Opposite.op (G.obj U))
      ((toSheafify K (structurePresheaf Y)).app (Opposite.op (G.obj U)) γ) = γ := by
    rw [isoSheafify_inv]
    exact congrFun (congrArg (fun f => f.app (Opposite.op (G.obj U)))
      (toSheafify_sheafifyLift K (𝟙 (structurePresheaf Y)) hComm)) γ
  have hinj : (isoSheafify K hComm).inv.app (Opposite.op (G.obj U))
      ((structureSheafComparison (schemeStack T)).inv.hom.app (Opposite.op (G.obj U))
        ((toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat.{u + 1})).app
          (Opposite.op (G.obj U)) γ)) =
    (isoSheafify K hComm).inv.app (Opposite.op (G.obj U))
      ((toSheafify K (structurePresheaf Y)).app (Opposite.op (G.obj U)) γ) := by
    rw [hAPI, keyR, keyC]
  have hinj2 : Function.Injective ((isoSheafify K hComm).inv.app (Opposite.op (G.obj U))) := by
    apply Function.LeftInverse.injective
      (g := (isoSheafify K hComm).hom.app (Opposite.op (G.obj U)))
    intro z
    have h := congrFun (congrArg (fun f => f.app (Opposite.op (G.obj U)))
      (isoSheafify K hComm).inv_hom_id) z
    simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
      ConcreteCategory.id_apply] using h
  exact hinj2 hinj

private theorem auxHid (T : Scheme.{u}) :
    let Y := (schemeStack T).toSchPseudofunctor
    let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    let J := e.inverse.inducedTopology (Opens.grothendieckTopology T)
    let K := etaleTopology Y
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let G := zariskiRestrictionSiteFunctor Y T chart.v chart.isEtale
    let F := e.inverse ⋙ G
    let φ := etaleZariskiRingedToposMorphism T
    let eiso := (ringedDirectImage_precomposition F φ.geometric rfl).choose
    let isoRing : (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
        ((F.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj
          (structureSheafCommRing Y)) ≅
      ringCatSheaf ((ringedDirectImage φ.geometric).obj (structureSheafCommRing Y)) :=
      (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso
        (eiso.app (structureSheafCommRing Y))
    ∀ (W : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (s : (structureSheafCommRing Y).obj.obj (Opposite.op (F.obj W.unop))),
      isoRing.hom.hom.app W s = s := by
  intro Y e J K chart G F φ eiso isoRing W s
  have hspec := (ringedDirectImage_precomposition F φ.geometric rfl).choose_spec
    (structureSheafCommRing Y)
  exact ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hspec) W) s

private theorem auxRingNat (T : Scheme.{u}) :
    let Y := (schemeStack T).toSchPseudofunctor
    let e : T.Opens ≌ AsSmall.{u + 1} T.Opens := AsSmall.equiv
    let J := e.inverse.inducedTopology (Opens.grothendieckTopology T)
    let K := etaleTopology Y
    let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
    let G := zariskiRestrictionSiteFunctor Y T chart.v chart.isEtale
    let F := e.inverse ⋙ G
    let φ := etaleZariskiRingedToposMorphism T
    let ρ := (RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).1 (structureSheafCommRing Y) φ.structureMap
    let eiso := (ringedDirectImage_precomposition F φ.geometric rfl).choose
    let isoRing : (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).obj
        ((F.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj
          (structureSheafCommRing Y)) ≅
      ringCatSheaf ((ringedDirectImage φ.geometric).obj (structureSheafCommRing Y)) :=
      (sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).mapIso
        (eiso.app (structureSheafCommRing Y))
    (etaleZariskiRingMap T).hom ≫
        Functor.whiskerLeft F.op (structureSheafComparison (schemeStack T)).inv.hom ≫
        isoRing.hom.hom =
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom ≫
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map ρ).hom := by
  intro Y e J K chart G F φ ρ eiso isoRing
  apply sheafify_hom_ext J _ _
    (ringCatSheaf ((ringedDirectImage φ.geometric).obj (structureSheafCommRing Y))).property
  ext W y
  obtain ⟨W0⟩ := W
  obtain ⟨x⟩ := y
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerLeft_app]
  set Uopen := e.inverse.obj W0 with hUopen
  let γ :=
    (HodgeAtoms.Stack.representedGlobalSectionsEvaluation Uopen.toScheme).symm
      (T.restrictFunctorΓ.inv.app (Opposite.op Uopen) x)
  let ηC : (ringCatSheaf ((ringedDirectImage φ.geometric).obj
      (structureSheafCommRing Y))).obj.obj (Opposite.op W0) :=
    (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (Opposite.op (G.obj Uopen)) γ
  have hP4 := auxP4 T Uopen x
  have hP4inv :
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app
          (Opposite.op (e.functor.obj Uopen))
          ((toSheafify J (e.inverse.op ⋙ T.ringCatSheaf.obj ⋙
            ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
               map := fun f => RingCat.ofHom
                 (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
               map_id := by intro R; ext y; rfl
               map_comp := by intro R S T' f g; ext y; rfl } :
                RingCat.{u} ⥤ RingCat.{u + 1}))).app
            (Opposite.op (e.functor.obj Uopen)) (ULift.up x)) =
        ULift.up x := by
    have hleft : Function.LeftInverse
        ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app
          (Opposite.op (e.functor.obj Uopen)))
        ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.hom.hom.app
          (Opposite.op (e.functor.obj Uopen))) := by
      intro z
      have h := ConcreteCategory.congr_hom (congrArg
        (fun f => f.hom.app (Opposite.op (e.functor.obj Uopen)))
          (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.hom_inv_id) z
      exact h
    have hinv := hleft (ULift.up x)
    rw [hP4] at hinv
    exact hinv
  have hP6 := auxP6 T Uopen x
  have hψ0 := etaleZariskiRingMap_app T Uopen x
  have hOnOpens := etaleZariskiStructureMapOnOpens T Uopen x
  have hspec := (ringedDirectImage_precomposition F φ.geometric rfl).choose_spec
    (structureSheafCommRing Y)
  have hidηC : isoRing.hom.hom.app (Opposite.op W0) ηC = ηC :=
    ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hspec) (Opposite.op W0)) ηC
  refine Eq.trans (b := ηC) ?_ ?_
  · exact ((congrArg (fun s => isoRing.hom.hom.app (Opposite.op W0)
        ((structureSheafComparison (schemeStack T)).inv.hom.app
          (F.op.obj (Opposite.op W0)) s)) hψ0).trans
      (congrArg (fun s => isoRing.hom.hom.app (Opposite.op W0) s) hP6)).trans hidηC
  · exact ((congrArg (fun s => ((sheafCompose J (forget₂ CommRingCat.{u + 1}
        RingCat.{u + 1})).map ρ).hom.app (Opposite.op W0) s) hP4inv).trans hOnOpens).symm

private theorem auxHsmulRB (T : Scheme.{u}) (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) (W : (AsSmall.{u + 1} T.Opens)ᵒᵖ) (r : (zariskiLiftedStructureSheaf.{u, u + 1} T).obj.obj W)
    (x : (((moduleDirectImage (etaleZariskiRingedToposMorphism T)) ⋙
      SheafOfModules.restrictScalars (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv).obj
      M).val.obj W) :
    r • x =
  (show (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)).obj.obj
        (Opposite.op (((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙
          zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
            ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
            ((schemeEtaleComparisonFunctor T).obj
              (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop)) from
    (((sheafCompose
        ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology
          (Opens.grothendieckTopology T))
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      ((RingedToposMorphism.ringedInverseDirectAdjunction
          (etaleZariskiRingedToposMorphism T).geometric).homEquiv
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T).structureMap)).hom.app W
      ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r))) •
    (show M.val.obj (Opposite.op (((AsSmall.equiv : T.Opens ≌
        AsSmall.{u + 1} T.Opens).inverse ⋙
      zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
        ((schemeEtaleComparisonFunctor T).obj
          (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop)) from x) := by
  have h1 : r • x =
      ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r) •
        (show ((moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj M).val.obj W
          from x) := rfl
  have h2 := moduleDirectImage_smul_app (etaleZariskiRingedToposMorphism T) M W
    ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r)
    (show ((moduleDirectImage (etaleZariskiRingedToposMorphism T)).obj M).val.obj W
      from x)
  refine h1.trans (h2.trans ?_)
  have h3 := moduleDirectImageOverDirectImageRing_smul_app
    (etaleZariskiRingedToposMorphism T) M W
    (((sheafCompose
        ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology
          (Opens.grothendieckTopology T))
        (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      ((RingedToposMorphism.ringedInverseDirectAdjunction
          (etaleZariskiRingedToposMorphism T).geometric).homEquiv
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T).structureMap)).hom.app W
      ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r))
    (show (moduleDirectImageOverDirectImageRing (etaleZariskiRingedToposMorphism T)
        M).val.obj W from x)
  refine h3.trans ?_
  dsimp only
  simp [moduleSheafScalarAction, Functor.Monoidal.μ_fst, Functor.Monoidal.μ_snd]
  haveI : Limits.PreservesLimitsOfSize.{0, 0}
      (etaleZariskiRingedToposMorphism T).geometric.R :=
    (etaleZariskiRingedToposMorphism T).geometric.adj.rightAdjoint_preservesLimits
  haveI : Limits.PreservesFiniteProducts
      (etaleZariskiRingedToposMorphism T).geometric.R := inferInstance
  letI : (etaleZariskiRingedToposMorphism T).geometric.R.Monoidal :=
    @Functor.Monoidal.ofChosenFiniteProducts _ _ _ _ _ _
      (etaleZariskiRingedToposMorphism T).geometric.R inferInstance
  have hf2 : ((Functor.LaxMonoidal.μ (etaleZariskiRingedToposMorphism T).geometric.R
        ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
          (forget CommRingCat.{u + 1})).obj
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
        ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).obj
            M))).hom.app W
      (((RingedToposMorphism.ringedInverseDirectAdjunction
          (etaleZariskiRingedToposMorphism T).geometric).homEquiv
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T).structureMap).hom.app W
        ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r), x)).1 =
    ((RingedToposMorphism.ringedInverseDirectAdjunction
        (etaleZariskiRingedToposMorphism T).geometric).homEquiv
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism T).structureMap).hom.app W
      ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r) :=
    ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (Functor.Monoidal.μ_fst (etaleZariskiRingedToposMorphism T).geometric.R
          ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
            (forget CommRingCat.{u + 1})).obj
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
          ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})).obj
            ((SheafOfModules.toSheaf
              (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).obj
              M)))) W)
      (((RingedToposMorphism.ringedInverseDirectAdjunction
          (etaleZariskiRingedToposMorphism T).geometric).homEquiv
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T).structureMap).hom.app W
        ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r), x)
  have hs2 : ((Functor.LaxMonoidal.μ (etaleZariskiRingedToposMorphism T).geometric.R
        ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
          (forget CommRingCat.{u + 1})).obj
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
        ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).obj
            M))).hom.app W
      (((RingedToposMorphism.ringedInverseDirectAdjunction
          (etaleZariskiRingedToposMorphism T).geometric).homEquiv
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T).structureMap).hom.app W
        ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r), x)).2 = x :=
    ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
        (Functor.Monoidal.μ_snd (etaleZariskiRingedToposMorphism T).geometric.R
          ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
            (forget CommRingCat.{u + 1})).obj
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
          ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})).obj
            ((SheafOfModules.toSheaf
              (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).obj
              M)))) W)
      (((RingedToposMorphism.ringedInverseDirectAdjunction
          (etaleZariskiRingedToposMorphism T).geometric).homEquiv
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T).structureMap).hom.app W
        ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r), x)
  have hμpair2 : (Functor.LaxMonoidal.μ (etaleZariskiRingedToposMorphism T).geometric.R
        ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
          (forget CommRingCat.{u + 1})).obj
          (structureSheafCommRing (schemeStack T).toSchPseudofunctor))
        ((sheafCompose (etaleTopology (schemeStack T).toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))).obj
            M))).hom.app W
      (((RingedToposMorphism.ringedInverseDirectAdjunction
          (etaleZariskiRingedToposMorphism T).geometric).homEquiv
        (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (etaleZariskiRingedToposMorphism T).structureMap).hom.app W
        ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r), x) =
    (((RingedToposMorphism.ringedInverseDirectAdjunction
        (etaleZariskiRingedToposMorphism T).geometric).homEquiv
      (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (etaleZariskiRingedToposMorphism T).structureMap).hom.app W
      ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W r), x) :=
    Prod.ext hf2 hs2
  exact (congrArg (fun p => ConcreteCategory.hom
    (((etaleZariskiRingedToposMorphism T).geometric.R.map
      (moduleSheafScalarAction
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor) M)).hom.app W) p)
    hμpair2).trans rfl

private def auxIsoR (T : Scheme.{u})
    (hαβ : ∀ (W : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
      (a : (zariskiLiftedStructureSheaf.{u, u + 1} T).obj.obj W),
      (structureSheafComparison (schemeStack T)).inv.hom.app
          (Opposite.op (((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙
            zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
              ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
              ((schemeEtaleComparisonFunctor T).obj
                (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop))
          ((etaleZariskiRingMap T).hom.app W a) =
        ((sheafCompose
            ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology
              (Opens.grothendieckTopology T))
            (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction
              (etaleZariskiRingedToposMorphism T).geometric).homEquiv
            (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
            (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
            (etaleZariskiRingedToposMorphism T).structureMap)).hom.app W
          ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W a)) :
    ((SheafOfModules.restrictScalars (structureSheafComparison (schemeStack T)).inv) ⋙
      SheafOfModules.pushforward (etaleZariskiRingMap T)) ≅
    ((moduleDirectImage (etaleZariskiRingedToposMorphism T)) ⋙
      SheafOfModules.restrictScalars (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv) := by
  have haddRA : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) (W : (AsSmall.{u + 1} T.Opens)ᵒᵖ) (x y : (((SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack T)).inv) ⋙
      SheafOfModules.pushforward (etaleZariskiRingMap T)).obj M).val.obj W), x + y =
    (show M.val.obj (Opposite.op (((AsSmall.equiv : T.Opens ≌
          AsSmall.{u + 1} T.Opens).inverse ⋙
        zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
          ((schemeEtaleComparisonFunctor T).obj
            (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop)) from x) +
    (show M.val.obj (Opposite.op (((AsSmall.equiv : T.Opens ≌
          AsSmall.{u + 1} T.Opens).inverse ⋙
        zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
          ((schemeEtaleComparisonFunctor T).obj
            (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop)) from y) :=
    fun M W x y => rfl
  have hsmulRA : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor))) (W : (AsSmall.{u + 1} T.Opens)ᵒᵖ) (r : (zariskiLiftedStructureSheaf.{u, u + 1} T).obj.obj W)
      (x : (((SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack T)).inv) ⋙
      SheafOfModules.pushforward (etaleZariskiRingMap T)).obj M).val.obj W),
      r • x =
    ((structureSheafComparison (schemeStack T)).inv.hom.app
        (Opposite.op (((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙
          zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
            ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
            ((schemeEtaleComparisonFunctor T).obj
              (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop))
        ((etaleZariskiRingMap T).hom.app W r)) •
      (show M.val.obj (Opposite.op (((AsSmall.equiv : T.Opens ≌
          AsSmall.{u + 1} T.Opens).inverse ⋙
        zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
          ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
          ((schemeEtaleComparisonFunctor T).obj
            (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop)) from x) :=
    fun M W r x => rfl
  exact NatIso.ofComponents (fun M => (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W =>
      ⟨ModuleCat.ofHom
          (X := (((SheafOfModules.restrictScalars
              (structureSheafComparison (schemeStack T)).inv) ⋙
            SheafOfModules.pushforward (etaleZariskiRingMap T)).obj M).val.obj W)
          (Y := (((moduleDirectImage (etaleZariskiRingedToposMorphism T)) ⋙
              SheafOfModules.restrictScalars
                (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv).obj M).val.obj W)
          { toFun := id,
            map_add' := fun x y => (haddRA M W x y).trans (etaleZariskiDirectImage_add T M W x y).symm,
            map_smul' := fun r x => (hsmulRA M W r x).trans
              ((congrArg (fun s => s • (show M.val.obj (Opposite.op ((((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙ zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop))) from x)) (hαβ W r)).trans (auxHsmulRB T M W r x).symm) },
       ModuleCat.ofHom
          (X := (((moduleDirectImage (etaleZariskiRingedToposMorphism T)) ⋙
              SheafOfModules.restrictScalars
                (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv).obj M).val.obj W)
          (Y := (((SheafOfModules.restrictScalars
              (structureSheafComparison (schemeStack T)).inv) ⋙
            SheafOfModules.pushforward (etaleZariskiRingMap T)).obj M).val.obj W)
          { toFun := id,
            map_add' := fun x y => (etaleZariskiDirectImage_add T M W x y).trans (haddRA M W x y).symm,
            map_smul' := fun r x => (auxHsmulRB T M W r x).trans
              ((congrArg (fun s => s • (show M.val.obj (Opposite.op ((((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙ zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop))) from x)) (hαβ W r)).symm.trans (hsmulRA M W r x).symm) },
       by ext x; rfl, by ext x; rfl⟩)
    (by intro X Y f; ext x; rfl)))
    (by intro M N f; ext W x; rfl)



/-- The ring-sheaf and localization comparisons identify the change-of-topology
pullback with the total left derived functor of module pullback along its canonical
ringed-topos morphism. -/
@[blueprint "scheme_etale_zariski_derived_coefficient_transport"]
theorem schemeEtaleZariskiDerivedCoefficientTransport (T : Scheme.{u}) :
    let Y := (schemeStack T).toSchPseudofunctor
    let hT : IsDeligneMumford (schemeStack T) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
    let Z := (zariskiLiftedCommRingSheaf.{u,u + 1} T).1
    let E := structureSheafCommRing Y
    let MZ := SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u,u + 1} T)
    let ME := SheafOfModules.{u + 1} (structureSheaf Y)
    let NZ := SheafOfModules.{u + 1} (ringCatSheaf Z)
    let NE := SheafOfModules.{u + 1} (ringCatSheaf E)
    letI : HasDerivedCategory MZ := HasDerivedCategory.standard MZ
    letI : HasDerivedCategory ME := HasDerivedCategory.standard ME
    letI : HasDerivedCategory.{u + 1} NZ := inferInstance
    letI : HasDerivedCategory.{u + 1} NE := inferInstance
    let rZ := SheafOfModules.restrictScalars.{u + 1} (zariskiLiftedCommRingSheaf.{u,u + 1} T).2.hom
    let rE := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison (schemeStack T)).hom
    ∃ (eZ : DerivedCategory MZ ≌ DerivedCategory NZ)
      (eE : DerivedCategory ME ≌ DerivedCategory NE),
      Nonempty (DerivedCategory.Q ⋙ eZ.functor ≅
        rZ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ∧
      Nonempty (DerivedCategory.Q ⋙ eE.functor ≅
        rE.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ∧
      (∀ K : DerivedCategory MZ,
        (∀ i, SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u,u + 1} T)
          ((DerivedCategory.homologyFunctor MZ i).obj K)) ↔
        (∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf Z)
          ((DerivedCategory.homologyFunctor NZ i).obj (eZ.functor.obj K)))) ∧
      (∀ K : DerivedCategory ME, qcDerivedSubcategory Y K ↔
        (∀ i, SheafOfModules.isQuasicoherent (ringCatSheaf E)
          ((DerivedCategory.homologyFunctor NE i).obj (eE.functor.obj K)))) ∧
      Nonempty ((etaleZariskiDerivedAdjunction T).1 ⋙ eE.functor ≅
        eZ.functor ⋙ ringedToposTotalLeftPullback Z E (etaleZariskiRingedToposMorphism T)) := by
  intro Y hT Z E MZ ME NZ NE rZ rE
  obtain ⟨hlimE, hcolE⟩ :=
    (sheafRestrictEquivalence (structureSheafComparison (schemeStack T))).2
  have hlimZ : Limits.PreservesFiniteLimits rZ :=
    (sheafRestrictEquivalence (zariskiLiftedCommRingSheaf.{u, u + 1} T).2).2.1
  have hcolZ : Limits.PreservesFiniteColimits rZ :=
    (sheafRestrictEquivalence (zariskiLiftedCommRingSheaf.{u, u + 1} T).2).2.2
  haveI : Limits.PreservesFiniteLimits rZ := hlimZ
  haveI : Limits.PreservesFiniteColimits rZ := hcolZ
  haveI hlimE' : Limits.PreservesFiniteLimits rE := hlimE
  haveI hcolE' : Limits.PreservesFiniteColimits rE := hcolE
  letI : HasDerivedCategory MZ := HasDerivedCategory.standard MZ
  letI : HasDerivedCategory ME := HasDerivedCategory.standard ME
  letI : HasDerivedCategory NZ := zariskiHasDerivedCategory T
  letI : HasDerivedCategory NE := etaleHasDerivedCategory T
  let sheafEquivZ : MZ ≌ NZ := sheafRestrictEquiv (zariskiLiftedCommRingSheaf.{u, u + 1} T).2
  haveI : sheafEquivZ.functor.Additive :=
    inferInstanceAs (rZ.Additive)
  let eZ : DerivedCategory MZ ≌ DerivedCategory NZ := sheafEquivZ.mapDerivedCategory
  have hZF : eZ.functor = rZ.mapDerivedCategory := by
    rw [CategoryTheory.Equivalence.mapDerivedCategory_functor]
    rfl
  let sheafEquivE : ME ≌ NE := sheafRestrictEquiv (structureSheafComparison (schemeStack T))
  haveI : sheafEquivE.functor.Additive :=
    inferInstanceAs (rE.Additive)
  let eE : DerivedCategory ME ≌ DerivedCategory NE := sheafEquivE.mapDerivedCategory
  have hEF : eE.functor = rE.mapDerivedCategory := by
    rw [CategoryTheory.Equivalence.mapDerivedCategory_functor]
    rfl
  refine ⟨eZ, eE, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hZF]
    exact ⟨rZ.mapDerivedCategoryFactors⟩
  · rw [hEF]
    exact ⟨rE.mapDerivedCategoryFactors⟩
  · intro K
    have hHomology (i : ℤ) :
        (DerivedCategory.homologyFunctor NZ i).obj (eZ.functor.obj K) ≅
          rZ.obj ((DerivedCategory.homologyFunctor MZ i).obj K) := by
      let comparison := Classical.choose (homology_mapDerivedCategory rZ i)
      rw [hZF]
      exact comparison.app K
    have qcTransport {M : MZ} :
        (SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} T) M) ↔
          (SheafOfModules.isQuasicoherent (ringCatSheaf Z)
            ((SheafOfModules.restrictScalars (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.hom).obj M)) := by
      let e := (zariskiLiftedCommRingSheaf.{u, u + 1} T).2
      have transport {R S : Sheaf ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology (Opens.grothendieckTopology T)) RingCat.{u + 1}} (i : R ≅ S)
          (N : SheafOfModules.{u + 1} S) (hN : N.IsQuasicoherent) :
          ((SheafOfModules.restrictScalars i.hom).obj N).IsQuasicoherent := by
        obtain ⟨⟨q⟩⟩ := hN
        have restricted : SheafOfModules.QuasicoherentData.{u + 1, u + 1, u + 1, u + 1}
            ((SheafOfModules.restrictScalars i.hom).obj N) := by
          refine { I := q.I, X := q.X, coversTop := q.coversTop, presentation := ?_ }
          intro a
          let U := q.X a
          let iU : R.over U ≅ S.over U :=
            ((Over.forget U).sheafPushforwardContinuous RingCat _ _).mapIso i
          let E' : SheafOfModules.{u + 1} (S.over U) ≌ SheafOfModules.{u + 1} (R.over U) :=
            sheafRestrictEquiv iU
          letI : E'.functor.IsEquivalence := E'.isEquivalence_functor
          have η : SheafOfModules.unit (R.over U) ≅ E'.functor.obj (SheafOfModules.unit (S.over U)) := by
            let f := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 (Over U))
              (S := R.over U) (R := S.over U) iU.hom
            refine (SheafOfModules.fullyFaithfulForget _).preimageIso
              (PresheafOfModules.isoMk
                (fun V => (ModuleCat.restrictScalarsIsoOfEquiv (ringEquivAt ((sheafToPresheaf _ RingCat).mapIso iU) V)).symm) ?_)
            intro V W g
            exact f.val.naturality g
          exact (q.presentation a).map E'.functor η
        exact restricted.isQuasicoherent
      refine ⟨fun h => transport e M h, fun h => ?_⟩
      have h' := transport e.symm ((SheafOfModules.restrictScalars e.hom).obj M) h
      obtain ⟨⟨q⟩⟩ := h'
      have iso : M ≅ (SheafOfModules.restrictScalars e.inv).obj
          ((SheafOfModules.restrictScalars e.hom).obj M) :=
        (sheafRestrictEquiv e).unitIso.app M
      exact (q.ofIsIso iso.inv).isQuasicoherent
    constructor
    · intro h i
      have hQcM : (SheafOfModules.isQuasicoherent (zariskiLiftedStructureSheaf.{u, u + 1} T))
          ((DerivedCategory.homologyFunctor MZ i).obj K) := h i
      have hQcN : (SheafOfModules.isQuasicoherent (ringCatSheaf Z))
          ((SheafOfModules.restrictScalars (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.hom).obj
            ((DerivedCategory.homologyFunctor MZ i).obj K)) :=
        qcTransport.mp hQcM
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf Z)).prop_of_iso (hHomology i).symm hQcN
    · intro h i
      have hQcN : (SheafOfModules.isQuasicoherent (ringCatSheaf Z))
          ((DerivedCategory.homologyFunctor NZ i).obj (eZ.functor.obj K)) := h i
      have hQcN' : (SheafOfModules.isQuasicoherent (ringCatSheaf Z))
          ((SheafOfModules.restrictScalars (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.hom).obj
            ((DerivedCategory.homologyFunctor MZ i).obj K)) :=
        (SheafOfModules.isQuasicoherent (ringCatSheaf Z)).prop_of_iso (hHomology i) hQcN
      exact qcTransport.mpr hQcN'
  · intro K
    have hHomologyE (i : ℤ) :
        (DerivedCategory.homologyFunctor NE i).obj (eE.functor.obj K) ≅
          rE.obj ((DerivedCategory.homologyFunctor ME i).obj K) := by
      let comparison := Classical.choose (homology_mapDerivedCategory rE i)
      rw [hEF]
      exact comparison.app K
    constructor
    · intro h i
      have hQcM : (SheafOfModules.isQuasicoherent (structureSheaf Y))
          ((DerivedCategory.homologyFunctor ME i).obj K) := h i
      have hQcN : (SheafOfModules.isQuasicoherent (ringCatSheaf E))
          (rE.obj ((DerivedCategory.homologyFunctor ME i).obj K)) :=
        (quasicoherent_restrict_of_isIso (schemeStack T) hT).mp hQcM
      exact (SheafOfModules.isQuasicoherent (ringCatSheaf E)).prop_of_iso (hHomologyE i).symm hQcN
    · intro h i
      have hQcN : (SheafOfModules.isQuasicoherent (ringCatSheaf E))
          ((DerivedCategory.homologyFunctor NE i).obj (eE.functor.obj K)) := h i
      have hQcN' : (SheafOfModules.isQuasicoherent (ringCatSheaf E))
          (rE.obj ((DerivedCategory.homologyFunctor ME i).obj K)) :=
        (SheafOfModules.isQuasicoherent (ringCatSheaf E)).prop_of_iso (hHomologyE i) hQcN
      exact (quasicoherent_restrict_of_isIso (schemeStack T) hT).mpr hQcN'
  · haveI : Limits.PreservesFiniteLimits (etaleZariskiModuleAdjunction T).1 :=
      etaleZariskiExactPullback T
    haveI : Limits.PreservesColimitsOfSize.{0, 0} (etaleZariskiModuleAdjunction T).1 :=
      (etaleZariskiModuleAdjunction T).2.2.leftAdjoint_preservesColimits
    haveI : (etaleZariskiModuleAdjunction T).1.Additive :=
      preservesFiniteLimits_le_additiveFunctor _ _ _ inferInstance
    have hαβnat := auxRingNat T
    have hαβ : ∀ (W : (AsSmall.{u + 1} T.Opens)ᵒᵖ)
        (a : (zariskiLiftedStructureSheaf.{u, u + 1} T).obj.obj W),
        (structureSheafComparison (schemeStack T)).inv.hom.app
            (Opposite.op (((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse ⋙
              zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
                ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object.v
                ((schemeEtaleComparisonFunctor T).obj
                  (Scheme.Etale.mk (𝟙 T))).object.isEtale).obj W.unop))
            ((etaleZariskiRingMap T).hom.app W a) =
          ((sheafCompose
              ((AsSmall.equiv : T.Opens ≌ AsSmall.{u + 1} T.Opens).inverse.inducedTopology
                (Opens.grothendieckTopology T))
              (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
            ((RingedToposMorphism.ringedInverseDirectAdjunction
                (etaleZariskiRingedToposMorphism T).geometric).homEquiv
              (zariskiLiftedCommRingSheaf.{u, u + 1} T).1
              (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
              (etaleZariskiRingedToposMorphism T).structureMap)).hom.app W
            ((zariskiLiftedCommRingSheaf.{u, u + 1} T).2.inv.hom.app W a) := by
      intro W a
      have h1 := congrFun (congrArg (fun f => f.app W) hαβnat) a
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h1
      exact (auxHid T W _).symm.trans h1
    have isoR := auxIsoR T hαβ
    have adjA := (etaleZariskiModuleAdjunction T).2.2.comp sheafEquivE.toAdjunction
    have adjB := sheafEquivZ.toAdjunction.comp
      (modulePullbackDirectImageAdjunction Z E (etaleZariskiRingedToposMorphism T))
    have isoR' : sheafEquivE.inverse ⋙ (etaleZariskiModuleAdjunction T).2.1 ≅
        (moduleDirectImage (etaleZariskiRingedToposMorphism T)) ⋙ sheafEquivZ.inverse := by
      rw [etaleZariskiModuleAdjunction_snd_fst]
      exact isoR
    have ladj := Adjunction.leftAdjointUniq (adjA.ofNatIsoRight isoR') adjB
    haveI : (modulePullback Z E (etaleZariskiRingedToposMorphism T)).Additive :=
      Classical.choose (modulePullback_preserves_kflat_and_quasi_iso Z E
        (etaleZariskiRingedToposMorphism T))
    haveI : Limits.PreservesFiniteLimits sheafEquivZ.inverse :=
      (sheafRestrictEquivalence (zariskiLiftedCommRingSheaf.{u, u + 1} T).2.symm).2.1
    haveI : Limits.PreservesFiniteLimits sheafEquivE.functor := hlimE'
    have isoMP : modulePullback Z E (etaleZariskiRingedToposMorphism T) ≅
        sheafEquivZ.inverse ⋙ ((etaleZariskiModuleAdjunction T).1 ⋙ sheafEquivE.functor) :=
      Functor.isoWhiskerRight sheafEquivZ.counitIso.symm
        (modulePullback Z E (etaleZariskiRingedToposMorphism T)) ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ladj.symm
    haveI : Limits.PreservesFiniteLimits
        (modulePullback Z E (etaleZariskiRingedToposMorphism T)) :=
      ⟨fun {J} _ => Limits.preservesLimitsOfShape_of_natIso isoMP.symm⟩
    haveI : Limits.PreservesColimitsOfSize.{0, 0}
        (modulePullback Z E (etaleZariskiRingedToposMorphism T)) :=
      (modulePullbackDirectImageAdjunction Z E
        (etaleZariskiRingedToposMorphism T)).leftAdjoint_preservesColimits
    haveI : Limits.PreservesFiniteColimits
        (modulePullback Z E (etaleZariskiRingedToposMorphism T)) := inferInstance
    have hstruct := ringedToposTotalLeftPullback_structures Z E
      (etaleZariskiRingedToposMorphism T)
    obtain ⟨_, _, hexact⟩ := hstruct
    obtain ⟨hIso, -⟩ := hexact
    haveI : Limits.PreservesFiniteLimits sheafEquivZ.functor := hlimZ
    haveI : Limits.PreservesFiniteColimits sheafEquivZ.functor := hcolZ
    haveI : Limits.PreservesFiniteColimits sheafEquivE.functor := hcolE'
    rw [etaleZariskiDerivedAdjunction_fst, hEF, hZF]
    exact ⟨Functor.mapDerivedCategoryCompIso (etaleZariskiModuleAdjunction T).1 rE ≪≫
      NatIso.mapDerivedCategory ladj ≪≫
      (Functor.mapDerivedCategoryCompIso rZ
        (modulePullback Z E (etaleZariskiRingedToposMorphism T))).symm ≪≫
      Functor.isoWhiskerLeft _ (@asIso _ _ _ _ _ hIso)⟩

end HodgeAtoms.SchemeEtaleZariski
