module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.projection_section.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.id_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison

public section
open CategoryTheory CategoryTheory.Sheaf Opposite Stacks.Deformation
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- Under the adjunction, the projection of conormals followed by the
second coefficient map is the first coefficient map with scalars restricted. -/
theorem traceKernel_projection_adjunct
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A B R : Sheaf J CommRingCat.{u+1}} (a : A ⟶ B) (g : B ⟶ R)
    {M : SheafOfModules.{u+1} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj R)}
    (P : AlgebraExtension (a ≫ g) M)
    (Q : AlgebraExtension a ((SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M))
    (h : Q.extension ⟶ P.extension)
    (hinc : ∀ (U : Cᵒᵖ) (m : M.val.obj U), h.hom.app U (Q.incl (U := U) m) = P.incl m)
    (θ : cotangentKernelInQuotientRing Q.reduction ⟶
      (SheafOfModules.restrictScalars ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M)
    (ht : ∀ (V : C) (s : (cotangentKernelInSourceRing Q.reduction).val.obj (op V)),
      Q.incl (U := op V) (θ.val.app (op V) (cotangentKernelSectionClass Q.reduction s)) =
        cotangentKernelSectionValue Q.reduction s)
    (θ' : cotangentKernelInQuotientRing P.reduction ⟶ M)
    (ht' : ∀ (V : C) (s : (cotangentKernelInSourceRing P.reduction).val.obj (op V)),
      P.incl (U := op V) (θ'.val.app (op V) (cotangentKernelSectionClass P.reduction s)) =
        cotangentKernelSectionValue P.reduction s) :
    let f := ringedToposMorphismOfRingMap g
    let b := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app Q.extension ≫ h
    ∀ (c : (modulePullback B R f).obj (cotangentKernelInQuotientRing Q.reduction) ⟶
        cotangentKernelInQuotientRing P.reduction),
      isConormalSectionMap Q.reduction P.reduction f b c →
      ∀ (w : (SheafOfModules.restrictScalars
        ((sheafCompose J (forget₂ CommRingCat RingCat)).map g)).obj M ⟶ (moduleDirectImage f).obj M),
      (∀ (V : C) (m : M.val.obj (op V)), (w.val.app (op V)).hom m = m) →
      (modulePullbackDirectImageAdjunction B R f).homEquiv _ _ (c ≫ θ') = θ ≫ w := by
  intro f b c hc w hw
  refine kernelInQuotient_hom_ext Q.reduction _ _ fun V s => ?_
  let pt : (f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op V) :=
        ((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)
  obtain ⟨s', hs', he⟩ := traceKernel_projection_section a g P Q h hinc θ ht c hc V s
  let F := (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{u+1})).obj M
  let y := cotangentKernelSectionClass Q.reduction s
  let x := (((modulePullbackDirectImageAdjunction B R f).homEquiv _ M
    (c ≫ θ')).val.app (op V)).hom y
  refine (evaluateDirectImageSection_id_self R F V x).symm.trans ?_
  refine (evaluateDirectImageSection_homEquiv f _ M (c ≫ θ') pt y).trans ?_
  change (θ'.val.app (op V)).hom ((c.val.app (op V)).hom (modulePullbackPointValue f _ pt y)) =
    (w.val.app (op V)).hom ((θ.val.app (op V)).hom y)
  refine Eq.trans (congrArg (θ'.val.app (op V)).hom he) ?_
  refine Eq.trans ?_ (hw V ((θ.val.app (op V)).hom y)).symm
  exact P.incl_injective (U := op V) ((ht' V s').trans hs')

end HodgeAtoms.Stack
