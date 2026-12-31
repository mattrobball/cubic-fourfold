module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift_pushforward_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift_pushforward_inv

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The direct-image comparison for the sheaf lift, with the same sectionwise
characterisation by the presheaf comparison. -/
@[blueprint "native_zariski_sheaf_lift_pushforward"]
theorem nativeZariskiSheafLift_pushforward {X S : Scheme.{u}} (f : X ⟶ S) :
    let α := (nativeZariskiPresheafLift_pushforward f).choose
    ∃ γ : Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S ≅
        nativeZariskiSheafLift X ⋙
          moduleDirectImage (zariskiLiftedRingedToposMorphism.{u,u+1} f),
      ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
        (s : ((nativeZariskiSheafLift S).obj ((Scheme.Modules.pushforward f).obj M)).val.obj U),
        HEq ((γ.hom.app M).val.app U s) ((α.hom.app M).app U s) := by
  dsimp only
  have hα := Classical.choose_spec (nativeZariskiPresheafLift_pushforward f)
  obtain ⟨γ, hγ⟩ := nativeZariskiSheafLift_pushforward_hom f
  obtain ⟨δ, hδ⟩ := nativeZariskiSheafLift_pushforward_inv f
  refine ⟨NatIso.ofComponents (fun M =>
    { hom := γ.app M
      inv := δ.app M
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        ext U s
        exact eq_of_heq ((hδ M U ((γ.app M).val.app U s)).trans (hγ M U s))
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        ext U t
        exact eq_of_heq ((hγ M U ((δ.app M).val.app U t)).trans (hδ M U t)) })
    ?_, ?_⟩
  · intro M N g
    apply SheafOfModules.hom_ext
    exact congrArg (fun h => h.val) (γ.naturality g)
  · intro M U s
    exact (hγ M U s).trans (hα M U s).symm

end HodgeAtoms.SchemeEtaleZariski
