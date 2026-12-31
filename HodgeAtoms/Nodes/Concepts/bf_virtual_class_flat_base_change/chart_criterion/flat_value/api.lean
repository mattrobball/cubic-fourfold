module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.cone_value
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.scalar_restriction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a realized conormal section against the dual point induced
by a normal cone point gives the pulled back normal cone coefficient. -/
theorem isChartFlatDualPoint.normalCone_value {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    {P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] :
    let N := i.conormal
    let O := site.structureSheafAsSmall.{0,1,1}
    let R := O.over q
    let real := flatSlice_vectorModuleRealization F site q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      sameScheme ▸ real.choose_spec.choose
    let project := Over.post (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj q).base
    letI := TauCeti.SheafOfModules.monoidalClosed R
    ∀ (V V' : Over q) (f : V' ⟶ V) (openImmersion : IsOpenImmersion (project.obj V).hom)
      (range : HEq (project.obj V).hom.opensRange (⊤ : U.Opens)) (w : N.obj.val.obj (op ⊤))
      (t : (toFlat.obj N).val.obj (op V))
      (_ : (real.choose_spec.choose_spec.2.choose.hom.app (sameScheme.symm ▸ N)).app (op V)
          ((eqToHom (congrArg (fun M => M.val.obj (op V))
            (chartTransportModuleObj sameScheme real.choose_spec.choose N))) t) =
        ULift.up (chartNativeFlatOpenSection sameScheme (project.obj V) N ⊤ openImmersion range w))
      (A : Over q) (κ : V' ⟶ A)
      (T : Scheme.{0}) (hT : (AsSmall.down.obj A.left).base.left = T) (u : T ⟶ U)
      (ν : Over.mk u ⟶ Over.mk i.normalConeToBase)
      (j : Over.mk i.normalConeToBase ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
      (_h : let ν' : Over.mk u ⟶ (MorphismProperty.Over.forget _ _ U).obj i.normalConeOver := ν
            relativeSpecSymmetricAlgebraPullbackHomEquiv N (Over.mk u) (ν ≫ j) =
              ((Scheme.Modules.pullbackPushforwardAdjunction u).homEquiv
                N.obj (𝟙_ T.Modules)).symm
                  (relativeSpecSymmetricAlgebraHomAddEquiv N (Over.mk u)
                    (ν' ≫ (MorphismProperty.Over.forget _ _ U).map i.normalConeToNormalSheafOver)))
      (g : (normalSheafChartTests F q sameScheme).obj V' ⟶ Over.mk u)
      (_ : g.left = (AsSmall.down.map κ.left).base.left ≫ eqToHom hT)
      (ξ : (SheafOfModules.dual (toFlat.obj N)).val.obj (op V'))
      (_ : isChartFlatDualPoint F site q sameScheme N V' (g ≫ ν ≫ j) ξ)
      (hΓ : O.obj.obj (op A.left) = CommRingCat.of (ULift.{1}
        (Scheme.Γ.obj (op T)))),
      evaluateSheafDualSection R (toFlat.obj N) V' ((toFlat.obj N).val.map f.op t) ξ =
        (ringCatSheaf O).obj.map κ.left.op (show (ringCatSheaf O).obj.obj (op A.left) from
          (eqToHom hΓ.symm : CommRingCat.of (ULift.{1} (Scheme.Γ.obj
            (op T))) ⟶ _)
              (ULift.up (normalConeSectionValue i (Over.mk u) ν w))) := by
  refine fun V V' f oi range w t ht A κ T hT u ν j hj g hg ξ hξ hΓ => ?_
  subst T
  rw [eqToHom_refl, Category.comp_id] at hg
  refine flatSlice_scalar_eq_of_value F site q κ (normalConeSectionValue i (Over.mk u) ν w) hΓ _ ?_
  refine (isChartFlatDualPoint.evaluate_eq F site q sameScheme i.conormal V V' f oi range w t ht
    (g ≫ ν ≫ j) ξ hξ).trans ?_
  refine (conePointSectionValue_comp i.conormal g (ν ≫ j) w).trans ?_
  exact (congrArg (fun a => g.left.appTop a)
    (normalConeSectionValue_of_chart_embedding i (Over.mk u) ν j hj w)).trans
    (congrArg (fun r => Scheme.Hom.appTop r (normalConeSectionValue i (Over.mk u) ν w)) hg)

end HodgeAtoms.Stack
