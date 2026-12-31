module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.EdgeMapBaseChange

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The identification of sections with sections of the native lift commutes with
pullback followed by a map of modules. On the lifted site we use the adjoint map. -/
theorem nativeZariskiLift_topSections :
    let V := fun T : Scheme.{u} => op (AsSmall.equiv.{u,u,u+1}.functor.obj (⊤ : T.Opens))
    let R := fun T : Scheme.{u} => ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} T).1
    ∃ e : ∀ (T : Scheme.{u}) (M : T.Modules),
        Γ(M, ⊤) ≃+ ((nativeZariskiModuleLift T).obj M).val.obj (V T),
      (∀ (T : Scheme.{u}) (M : T.Modules) (ρ : Γ(T, ⊤)) (s : Γ(M, ⊤)), e T M (ρ • s) =
        (show (R T).obj.obj (V T) from ULift.up ρ) • e T M s) ∧
      (∀ {S T : Scheme.{u}} (g : S ⟶ T) (M : T.Modules) (N : S.Modules)
        (c : (Scheme.Modules.pullback g).obj M ⟶ N) (s : Γ(M, ⊤)),
        let adj := Sheaf.modulePullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u,u+1} g)
        let d := (nativeZariskiLift_pullback g).app M ≫ (nativeZariskiModuleLift S).map c
        ((adj.homEquiv _ _ d).val.app (V T)) (e T M s) =
          e S N (c.app ⊤ (g.pullbackSections M ⊤ s))) := by
  intro V R
  let η (T : Scheme.{u}) (M : T.Modules) :=
    ((PresheafOfModules.sheafificationAdjunction (𝟙 (R T).obj)).unit.app
      ((nativeZariskiPresheafLift T).obj M)).app (V T)
  have hη (T : Scheme.{u}) (M : T.Modules) : Function.Bijective (η T M) := by
    let Q : SheafOfModules.{u+1} (R T) :=
      ⟨(nativeZariskiPresheafLift T).obj M, nativeZariskiPresheafLift_isSheaf T M⟩
    let i := TauCeti.SheafOfModules.sheafificationIso (R T) Q
    have h := TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (R := R T) (M := Q) (𝟙 Q.val)
    erw [CategoryTheory.Functor.map_id, Category.id_comp] at h
    have he : ∀ x, i.hom.val.app (V T) (η T M x) = x :=
      fun x => congrArg (fun f => f.app (V T) x) h
    have hb := Stacks.SheafOfModules.bijective_val_app_of_isIso i.hom (V T)
    exact ⟨fun x y hxy => (he x).symm.trans
        ((congrArg (fun z => i.hom.val.app (V T) z) hxy).trans (he y)),
      fun y => ⟨i.hom.val.app (V T) y, hb.1 (he _)⟩⟩
  let e (T : Scheme.{u}) (M : T.Modules) :
      Γ(M, ⊤) ≃+ ((nativeZariskiModuleLift T).obj M).val.obj (V T) :=
    AddEquiv.mk' (Equiv.ulift.{u+1}.symm.trans (Equiv.ofBijective _ (hη T M)))
      (fun x y => (η T M).hom.map_add (ULift.up x) (ULift.up y))
  refine ⟨e, ?_, ?_⟩
  · intro T M ρ s
    exact (η T M).hom.map_smul (ULift.up ρ) (ULift.up s)
  intro S T g M N c s adj d
  let adj₀ := Scheme.Modules.pullbackPushforwardAdjunction g
  let b := adj₀.homEquiv M N c
  have hm := Stacks.CategoryTheory.map_homEquiv_comp_mateEquiv_app adj₀ adj
    (TwoSquare.mk _ _ _ _ (nativeZariskiLift_pullback g)) c
  rw [nativeZariskiLift_pullback_mateEquiv g] at hm
  have hb : ((nativeZariskiModuleLift T).map b).val.app (V T) (e T M s) =
      e T ((Scheme.Modules.pushforward g).obj N) (b.app ⊤ s) :=
    Stacks.PresheafOfModules.unit_naturality_apply (R := R T) (α := 𝟙 (R T).obj)
      ((nativeZariskiPresheafLift T).map b) (V T) (ULift.up s)
  let t : ((nativeZariskiPresheafLift T).obj ((Scheme.Modules.pushforward g).obj N)).obj (V T) :=
    ULift.up (b.app ⊤ s)
  have hp := (nativeZariskiModuleLift_pushforward g).choose_spec N (V T) t
  have ht := (nativeZariskiPresheafLift_pushforward g).choose_spec N (V T) t
  have hd : b.app ⊤ s = c.app ⊤ (g.pullbackSections M ⊤ s) := by
    dsimp only [b, adj₀]
    rw [Adjunction.homEquiv_unit, Scheme.Hom.pullbackSections_apply]
    rfl
  refine (Stacks.SheafOfModules.val_app_val_app_eq_of_comp_eq hm (V T) (e T M s)).symm.trans ?_
  rw [hb]
  exact (eq_of_heq hp).trans ((congrArg (fun z => η S N z) (eq_of_heq ht)).trans
    (congrArg (fun z => e S N z) hd))

end HodgeAtoms.Stack
