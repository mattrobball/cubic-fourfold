module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.direct_restrict.api

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w
set_option backward.isDefEq.respectTransparency false

/-- On an unchanged site, restriction of scalars and direct image along a map of
structure sheaves are naturally isomorphic, by the identity on sections. -/
theorem traceKernel_direct_restrict_natural
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    {B R : Sheaf J CommRingCat.{w}} (g : B ⟶ R) :
    ∃ i : SheafOfModules.restrictScalars.{w}
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map g) ≅
        moduleDirectImage (ringedToposMorphismOfRingMap g),
      ∀ (M : SheafOfModules.{w} (ringCatSheaf R)) (T : Cᵒᵖ) (x : M.val.obj T),
        ((i.inv.app M).val.app T).hom x = x := by
  choose c hc using traceKernel_direct_restrict g
  refine ⟨NatIso.ofComponents c fun {M M'} f => ?_, fun M T x => ?_⟩
  · apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro T
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    exact (hc M' (T) ((f.val.app T).hom x)).trans
      (congrArg (fun y => (f.val.app T).hom y) (hc M T x)).symm
  · exact (hc M T (((c M).inv.val.app T).hom x)).symm.trans
      (congrArg (fun f => (f.val.app T).hom x) (c M).inv_hom_id)

end HodgeAtoms.Stack
