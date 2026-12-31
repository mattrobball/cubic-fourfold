module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.ring_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

instance (priority := 100) etaleZariskiRingMap_isContinuous (X : Scheme.{u}) :
    ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse ⋙
        zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
          ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v
          ((schemeEtaleComparisonFunctor X).obj
            (Scheme.Etale.mk (𝟙 X))).object.isEtale).IsContinuous
      ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
        (Opens.grothendieckTopology X))
      (etaleTopology (schemeStack X).toSchPseudofunctor) := by
  haveI : (zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
        ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v
        ((schemeEtaleComparisonFunctor X).obj
          (Scheme.Etale.mk (𝟙 X))).object.isEtale).IsContinuous
      (Opens.grothendieckTopology X)
      (etaleTopology (schemeStack X).toSchPseudofunctor) :=
    openRestriction_isContinuous _ X _
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  exact Functor.isContinuous_comp _ _ _ (Opens.grothendieckTopology X) _

/-- The structure ring map for the canonical change of topology from the Zariski site of a
scheme to its small étale site. -/
def etaleZariskiRingMap (X : Scheme.{u}) :
    zariskiLiftedStructureSheaf.{u, u + 1} X ⟶
      (((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse ⋙
          zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
            ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v
            ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.isEtale).sheafPushforwardContinuous
        RingCat.{u + 1}
        ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
          (Opens.grothendieckTopology X))
        (etaleTopology (schemeStack X).toSchPseudofunctor)).obj
        (structureSheaf (schemeStack X).toSchPseudofunctor) := by
  let Y := (schemeStack X).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let J := e.inverse.inducedTopology (Opens.grothendieckTopology X)
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  letI : F.IsContinuous J K := etaleZariskiRingMap_isContinuous X
  let C := X.restrictFunctor ⋙ Over.forget X
  let γ : ∀ W : X.Opens, X.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj (C.obj W)) := fun W =>
    (representedGlobalSectionsEvaluation (C.obj W)).symm.toRingHom.comp
      (X.restrictFunctorΓ.inv.app (op W)).hom
  let η := toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)
  let sections (W : X.Opens) : X.ringCatSheaf.obj.obj (op W) →+*
      (structureSheaf Y).obj.obj (op (G.obj W)) :=
    (η.app (op (G.obj W))).hom.comp (γ W)
  let target := (F.sheafPushforwardContinuous RingCat J K).obj (structureSheaf Y)
  exact ⟨sheafifyLift J
    { app := fun W => RingCat.ofHom
        ((sections (e.inverse.obj W.unop)).comp ULift.ringEquiv.toRingHom)
      naturality := by
        intro W V i
        ext a
        exact (openRestriction_ringNaturality Y X G (fun _ => rfl)
          (fun _ => HEq.rfl) γ (fun _ _ _ _ => rfl)
          (e.inverse.map i.unop) a.down).symm }
    target.property⟩


/-- The structure ring map sends a sheafified lifted section to the sheafified
section of the étale object obtained from its represented global function. -/
theorem etaleZariskiRingMap_toSheafify_apply (X : Scheme.{u}) {U : AsSmall.{u + 1} X.Opens}
    (a : (((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.op ⋙ X.ringCatSheaf.obj ⋙
      ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
         map := fun f => RingCat.ofHom
           (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
         map_id := by intro R; ext x; rfl
         map_comp := by intro R S T f g; ext x; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})).obj
      (op U))) :
    (etaleZariskiRingMap X).hom.app (op U)
        ((toSheafify ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
          (Opens.grothendieckTopology X))
          (((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.op ⋙ X.ringCatSheaf.obj ⋙
            ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
               map := fun f => RingCat.ofHom
                 (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
               map_id := by intro R; ext x; rfl
               map_comp := by intro R S T f g; ext x; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})))).app
          (op U) a) =
      ((toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
        (structurePresheaf (schemeStack X).toSchPseudofunctor ⋙
          forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app
        (op (((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse ⋙
          zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
            ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object.v
            ((schemeEtaleComparisonFunctor X).obj
              (Scheme.Etale.mk (𝟙 X))).object.isEtale).obj U))).hom
        ((representedGlobalSectionsEvaluation
          ((X.restrictFunctor ⋙ Over.forget X).obj
            ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.obj U))).symm
          ((X.restrictFunctorΓ.inv.app
            (op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.obj U))).hom
            (ULift.ringEquiv a))) := by
  let Y := (schemeStack X).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
  let G := zariskiRestrictionSiteFunctor Y X chart.v chart.isEtale
  let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let J := e.inverse.inducedTopology (Opens.grothendieckTopology X)
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  let P : (AsSmall.{u + 1} X.Opens)ᵒᵖ ⥤ RingCat.{u + 1} :=
    e.inverse.op ⋙ X.ringCatSheaf.obj ⋙
      ({ obj := fun R => RingCat.of (ULift.{u + 1} R)
         map := fun f => RingCat.ofHom
           (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom))
         map_id := by intro R; ext x; rfl
         map_comp := by intro R S T f g; ext x; rfl } : RingCat.{u} ⥤ RingCat.{u + 1})
  letI : F.IsContinuous J K := etaleZariskiRingMap_isContinuous X
  let C := X.restrictFunctor ⋙ Over.forget X
  let γ : ∀ W : X.Opens, X.ringCatSheaf.obj.obj (op W) →+*
      globalFunctions (yoneda.obj (C.obj W)) := fun W =>
    (representedGlobalSectionsEvaluation (C.obj W)).symm.toRingHom.comp
      (X.restrictFunctorΓ.inv.app (op W)).hom
  let η := toSheafify K (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)
  let sections (W : X.Opens) : X.ringCatSheaf.obj.obj (op W) →+*
      (structureSheaf Y).obj.obj (op (G.obj W)) :=
    (η.app (op (G.obj W))).hom.comp (γ W)
  let target := (F.sheafPushforwardContinuous RingCat J K).obj (structureSheaf Y)
  let s : P ⟶ target.obj :=
    { app := fun W => RingCat.ofHom
        ((sections (e.inverse.obj W.unop)).comp ULift.ringEquiv.toRingHom)
      naturality := by
        intro W V i
        ext b
        exact (openRestriction_ringNaturality Y X G (fun _ => rfl)
          (fun _ => HEq.rfl) γ (fun _ _ _ _ => rfl)
          (e.inverse.map i.unop) b.down).symm }
  have h : toSheafify J P ≫ sheafifyLift J s target.property = s :=
    toSheafify_sheafifyLift J s target.property
  exact DFunLike.congr_fun (congrArg (fun φ => φ.hom) (NatTrans.congr_app h (op U))) a

instance (priority := 100) etaleZariskiRingMap_pushforward_isRightAdjoint (X : Scheme.{u}) :
    (SheafOfModules.pushforward.{u + 1} (etaleZariskiRingMap X)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u + 1}
      (etaleZariskiRingMap X).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  exact (SheafOfModules.PullbackConstruction.adjunction _).isRightAdjoint

/-- The module pullback and direct image along the canonical change of topology, together
with their adjunction. The continuous functor takes an open to its étale object over X. -/
@[blueprint "etale_zariski_module_adjunction"]
def etaleZariskiModuleAdjunction (X : Scheme.{u}) :
    Σ (L : SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X) ⥤
          SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor)),
      Σ (R : SheafOfModules.{u + 1} (structureSheaf (schemeStack X).toSchPseudofunctor) ⥤
            SheafOfModules.{u + 1} (zariskiLiftedStructureSheaf.{u, u + 1} X)), L ⊣ R := by
  let φ := etaleZariskiRingMap X
  exact ⟨SheafOfModules.pullback φ, SheafOfModules.pushforward φ,
    SheafOfModules.pullbackPushforwardAdjunction φ⟩

/-- The first component of `etaleZariskiModuleAdjunction X` is the pullback of sheaves of
modules along `etaleZariskiRingMap X`. -/
theorem etaleZariskiModuleAdjunction_fst (X : Scheme.{u}) :
    (etaleZariskiModuleAdjunction X).1 =
      SheafOfModules.pullback (etaleZariskiRingMap X) := by
  rfl

/-- The second component of `etaleZariskiModuleAdjunction X` is the pushforward of sheaves of
modules along `etaleZariskiRingMap X`. -/
theorem etaleZariskiModuleAdjunction_snd_fst (X : Scheme.{u}) :
    (etaleZariskiModuleAdjunction X).2.1 =
      SheafOfModules.pushforward (etaleZariskiRingMap X) := by
  rfl

end HodgeAtoms.SchemeEtaleZariski
