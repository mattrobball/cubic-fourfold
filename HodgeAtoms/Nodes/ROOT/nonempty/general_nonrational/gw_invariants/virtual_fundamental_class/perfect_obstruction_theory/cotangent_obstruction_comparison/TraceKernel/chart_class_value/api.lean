module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
public section
open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The conormal comparison sends the transported class of a difference to
the difference of the transported functions. -/
theorem traceKernel_chart_class_value
{C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (ha : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    (ψ : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ⟶
        cotangentKernelInQuotientRing φ')
    (hψ : isConormalSectionMap φ φ' g a ψ)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))] (hs : Sheaf.IsLocallySurjective φ') (hz : cotangentStructureKernelSquareZero φ')
    {M : SheafOfModules.{u+1} (ringCatSheaf B)} (l : M ⟶ cotangentKernelInQuotientRing φ)
    {V : C} {W : D} (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W))
    (x y : A.obj.obj (op V)) (z : M.val.obj (op V))
    (he : φ.hom.app (op V) x = φ.hom.app (op V) y)
    (h : ∀ s : (cotangentKernelInSourceRing φ).val.obj (op V),
      x - y = cotangentKernelSectionValue φ s →
      cotangentKernelSectionClass φ s = l.val.app (op V) z) :
    let inclusion := (cotangentSquareZeroKernel_existsUnique φ' hs hz).exists.choose
    inclusion.val.app (op W)
      (((modulePullback B B' g).map l ≫ ψ).val.app (op W) (modulePullbackPointValue g M p z)) =
        cotangentPulledBackRingSections g.geometric a p x -
        cotangentPulledBackRingSections g.geometric a p y := by
  intro inclusion
  obtain ⟨s,hs₀⟩ := exists_kernelSection_of_eq_zero φ (x - y) (by
    rw [map_sub, he, sub_self])
  let r := cotangentPulledBackRingSections g.geometric a p
  have hr : φ'.hom.app (op W) (r (cotangentKernelSectionValue φ s)) = 0 := by
    have hsq := cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap ha p
    refine (congrArg (fun f => f (cotangentKernelSectionValue φ s)) hsq).trans ?_
    rw [RingHom.comp_apply, map_cotangentKernelSectionValue, map_zero]
  obtain ⟨s',hs'⟩ := exists_kernelSection_of_eq_zero φ' _ hr
  have hv := hψ V W p s s' hs'
  rw [h s hs₀.symm] at hv
  have hn := modulePullbackPointValue_naturality g l p z
  have hv' := (congrArg (ψ.val.app (op W)).hom hn).trans hv
  refine (congrArg (fun v => inclusion.val.app (op W) v) hv').trans ?_
  refine ((cotangentSquareZeroKernel_existsUnique φ' hs hz).exists.choose_spec.1 W s').trans ?_
  exact hs'.trans ((congrArg r hs₀).trans (map_sub r x y))

end HodgeAtoms.Stack
