module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift_pushforward_inv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

universe u

theorem exists_nativeMap_of_liftedPushforward {X Y : Scheme.{u}} (h : Y ⟶ X)
    {M : X.Modules} {N : Y.Modules}
    (k : (nativeZariskiSheafLift X).obj M ⟶
      (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} h)).obj
        ((nativeZariskiSheafLift Y).obj N)) :
    ∃ f : M ⟶ (Scheme.Modules.pushforward h).obj N,
      ∀ (W : X.Opens) (s : M.val.obj (op W)),
        ULift.up.{u+1} (f.val.app (op W) s) =
          k.val.app (op (AsSmall.equiv.functor.obj W)) (ULift.up s) := by
  let i : nativeZariskiModuleLift X ≅ nativeZariskiSheafLift X :=
    Functor.isoWhiskerLeft (nativeZariskiSheafLift X)
      (asIso (PresheafOfModules.sheafificationAdjunction
        (𝟙 (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} X).1).obj)).counit)
  let := (nativeZariskiModuleLift_full_and_faithful X).1
  let := Functor.Full.of_iso i
  obtain ⟨δ, hδ⟩ := nativeZariskiSheafLift_pushforward_inv h
  obtain ⟨f, hf⟩ := (nativeZariskiSheafLift X).map_surjective
    (X := M) (Y := (Scheme.Modules.pushforward h).obj N) (k ≫ δ.app N)
  refine ⟨f, fun W s => ?_⟩
  let V := op ((AsSmall.equiv : X.Opens ≌ AsSmall.{u+1} X.Opens).functor.obj W)
  have he := congrArg (fun t => t.app V) (congrArg SheafOfModules.Hom.val hf)
  exact (ConcreteCategory.congr_hom he (ULift.up s)).trans
    (eq_of_heq (hδ N V (k.val.app V (ULift.up s))))

theorem liftedPushforward_eq_unit_of_generators {P X Y : Scheme.{u}} (i : X ⟶ P)
    (h : Y ⟶ X) (I : P.Modules)
    (k : (nativeZariskiSheafLift X).obj ((Scheme.Modules.pullback i).obj I) ⟶
      (moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} h)).obj
        ((nativeZariskiSheafLift Y).obj
          ((Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj I))))
    (hk : ∀ (V : P.Opens) (s : I.val.obj (op V)),
      ULift.up.{u+1} (h.pullbackSections ((Scheme.Modules.pullback i).obj I)
        (i ⁻¹ᵁ V) (i.pullbackSections I V s)) =
      k.val.app (op (AsSmall.equiv.functor.obj (i ⁻¹ᵁ V))) (ULift.up (i.pullbackSections I V s))) :
    ∀ (W : X.Opens) (s : ((Scheme.Modules.pullback i).obj I).val.obj (op W)),
      ULift.up.{u+1} (h.pullbackSections ((Scheme.Modules.pullback i).obj I) W s) =
      k.val.app (op (AsSmall.equiv.functor.obj W)) (ULift.up s) := by
  obtain ⟨f, hf⟩ := exists_nativeMap_of_liftedPushforward h k
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
      ((Scheme.Modules.pullback i).obj I) = f := by
    apply Scheme.Modules.pullback_hom_ext
    intro V s
    have he := (hk V s).trans (hf (i ⁻¹ᵁ V) (i.pullbackSections I V s)).symm
    rw [Scheme.Hom.pullbackSections_apply h] at he
    exact congrArg ULift.down he
  rw [← hu] at hf
  intro W s
  exact (congrArg ULift.up.{u+1} (h.pullbackSections_apply ((Scheme.Modules.pullback i).obj I) W s)).trans
    (hf W s)

end HodgeAtoms.Stack
