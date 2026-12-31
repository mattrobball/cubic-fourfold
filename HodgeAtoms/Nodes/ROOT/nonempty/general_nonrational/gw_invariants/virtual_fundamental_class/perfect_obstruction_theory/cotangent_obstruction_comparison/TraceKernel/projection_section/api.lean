module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_conormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restriction

public section
open CategoryTheory CategoryTheory.Sheaf Opposite Stacks.Deformation
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- The projected coefficient on a kernel generator represents the
original coefficient of the extension, evaluated at the identity point. -/
theorem traceKernel_projection_section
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
        cotangentKernelSectionValue Q.reduction s) :
    let f := ringedToposMorphismOfRingMap g
    let b := (RingedToposMorphism.inverseImageIdentityComparison J).hom.app Q.extension ≫ h
    ∀ (c : (modulePullback B R f).obj (cotangentKernelInQuotientRing Q.reduction) ⟶
        cotangentKernelInQuotientRing P.reduction),
      isConormalSectionMap Q.reduction P.reduction f b c →
      ∀ (V : C) (s : (cotangentKernelInSourceRing Q.reduction).val.obj (op V)),
      let pt : (f.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op V) :=
        ((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)
      ∃ s' : (cotangentKernelInSourceRing P.reduction).val.obj (op V),
        cotangentKernelSectionValue P.reduction s' =
          P.incl (U := op V) (θ.val.app (op V) (cotangentKernelSectionClass Q.reduction s)) ∧
        (c.val.app (op V)).hom (modulePullbackPointValue f _ pt
          (cotangentKernelSectionClass Q.reduction s)) = cotangentKernelSectionClass P.reduction s' := by
  intro f b c hc V s pt
  let m : M.val.obj (op V) := θ.val.app (op V) (cotangentKernelSectionClass Q.reduction s)
  obtain ⟨s', hs'⟩ := exists_kernelSection_of_eq_zero P.reduction
    (P.incl (U := op V) m) (P.reduction_incl m)
  refine ⟨s', hs', hc V V pt s s' ?_⟩
  let H := RingedToposMorphism.id B
  let η := RingedToposMorphism.Iso.refl H
  obtain ⟨_, hb, _⟩ := affineObstruction_transfer_base_fixed Q.reduction H η
  have he := hb b V
  have hk : RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso =
      Iso.refl (ringedInverseImage H.geometric) :=
    RingedToposMorphism.twoMorphismComparisonFunctoriality.1 H.geometric
  let l := RingedToposMorphism.inverseImageIdentityComparison J
  have hl : (RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso ≪≫ l).inv.app
      Q.extension ≫ b = h := by
    rw [hk]
    erw [Iso.refl_trans l]
    exact l.inv_hom_id_app_assoc _ _
  change cotangentPulledBackRingSections f.geometric b pt =
    (((RingedToposMorphism.inverseImageTwoMorphismComparison η.toGeometricIso ≪≫ l).inv.app
      Q.extension ≫ b).hom.app (op V)).hom at he
  rw [hl] at he
  rw [hs', he, ← ht V s]
  exact (hinc (op V) m).symm

end HodgeAtoms.Stack
