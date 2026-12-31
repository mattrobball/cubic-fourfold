module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_generator_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_generator_descent

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

theorem chartPullback_eq_of_mapped_generators {P X Y : Scheme.{u}} (i : X ⟶ P)
    (h : Y ⟶ X) (I : P.Modules)
    {A : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))}
    {B : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor))}
    (rX : uliftModulePresheaf.{u+1} X.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj I).val ≅
      schemeEtaleZariskiModulePresheaf X A)
    {N : Y.Modules} (θ : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj I) ⟶ N)
    (rY : uliftModulePresheaf.{u+1} Y.ringCatSheaf.obj
      N.val ≅
      schemeEtaleZariskiModulePresheaf Y B)
    (k : (moduleDirectImage (etaleZariskiRingedToposMorphism X)).obj A ⟶
      (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} h)).obj
        ((moduleDirectImage (etaleZariskiRingedToposMorphism Y)).obj B))
    (hk : ∀ (V : P.Opens) (s : I.val.obj (op V)),
      rY.hom.app (op (h ⁻¹ᵁ (i ⁻¹ᵁ V))) (ULift.up (θ.val.app _ (h.pullbackSections ((Scheme.Modules.pullback i).obj I)
        (i ⁻¹ᵁ V) (i.pullbackSections I V s)))) =
      k.val.app (op (AsSmall.equiv.functor.obj (i ⁻¹ᵁ V)))
        (rX.hom.app (op (i ⁻¹ᵁ V)) (ULift.up (i.pullbackSections I V s)))) :
    ∀ (W : X.Opens) (s : ((Scheme.Modules.pullback i).obj I).val.obj (op W)),
      rY.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (θ.val.app _ (h.pullbackSections ((Scheme.Modules.pullback i).obj I) W s))) =
      k.val.app (op (AsSmall.equiv.functor.obj W)) (rX.hom.app (op W) (ULift.up s)) := by
  obtain ⟨a, ha⟩ := exists_chartModuleLift_hom rX.hom
  obtain ⟨b, hb⟩ := exists_chartModuleLift_inv rY.inv
  let t := a ≫ k ≫ (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} h)).map b
  have ht (W : X.Opens) (s : ((Scheme.Modules.pullback i).obj I).val.obj (op W)) :
      t.val.app (op (AsSmall.equiv.functor.obj W)) (ULift.up s) =
      rY.inv.app (op (h ⁻¹ᵁ W))
        (k.val.app (op (AsSmall.equiv.functor.obj W)) (rX.hom.app (op W) (ULift.up s))) := by
    let W' := op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u+1} X.Opens).functor.obj W)
    exact (congrArg (fun z => b.val.app (op (AsSmall.equiv.functor.obj (h ⁻¹ᵁ W)))
      (k.val.app W' z)) (ha W s)).trans (hb (h ⁻¹ᵁ W) _)
  have gen : ∀ (V : P.Opens) (s : I.val.obj (op V)),
      ULift.up.{u+1} (θ.val.app _ (h.pullbackSections ((Scheme.Modules.pullback i).obj I)
        (i ⁻¹ᵁ V) (i.pullbackSections I V s))) =
      t.val.app (op (AsSmall.equiv.functor.obj (i ⁻¹ᵁ V))) (ULift.up (i.pullbackSections I V s)) := by
    intro V s
    let U := op (h ⁻¹ᵁ (i ⁻¹ᵁ V))
    let e := (PresheafOfModules.evaluation _ U).mapIso rY
    exact (e.hom_inv_id_apply _).symm.trans
      ((congrArg (fun z => rY.inv.app U z) (hk V s)).trans (ht _ _).symm)
  obtain ⟨f, hf⟩ := exists_nativeMap_of_liftedPushforward h t
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
      ((Scheme.Modules.pullback i).obj I) ≫ (Scheme.Modules.pushforward h).map θ = f := by
    apply Scheme.Modules.pullback_hom_ext
    intro V s
    have he := (gen V s).trans (hf (i ⁻¹ᵁ V) (i.pullbackSections I V s)).symm
    rw [Scheme.Hom.pullbackSections_apply h] at he
    exact congrArg ULift.down he
  rw [← hu] at hf
  intro W s
  have he := (congrArg (fun z => ULift.up.{u+1} (θ.val.app (op (h ⁻¹ᵁ W)) z))
    (h.pullbackSections_apply ((Scheme.Modules.pullback i).obj I) W s)).trans
    ((hf W s).trans (ht W s))
  let e := (PresheafOfModules.evaluation _ (op (h ⁻¹ᵁ W))).mapIso rY
  exact (congrArg (fun z => rY.hom.app (op (h ⁻¹ᵁ W)) z) he).trans (e.inv_hom_id_apply _)

end HodgeAtoms.Stack
