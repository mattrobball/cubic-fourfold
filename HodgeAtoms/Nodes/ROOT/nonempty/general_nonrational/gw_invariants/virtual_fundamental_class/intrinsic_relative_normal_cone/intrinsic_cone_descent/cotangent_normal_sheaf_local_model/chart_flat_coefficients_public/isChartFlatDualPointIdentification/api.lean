module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartTransportModuleObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.chartNativeFlatOpenSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point.api

/-!
# The flat dual section of a point pairs with a section by its value at the point
-/

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- Pullback of functions along a map equal to the identity does nothing. -/
private theorem appTop_of_eq_id {Z : Scheme.{u}} (h : Z ⟶ Z) (hh : h = 𝟙 Z) (a : Γ(Z, ⊤)) : h.appTop a = a := by
  subst hh
  simp

set_option backward.isDefEq.respectTransparency false in
/-- Let the section `ξ` of the dual of the flat realization of `N` be the one given by a point `x` of the
relative spectrum of the symmetric algebra. Evaluated on the restriction of the flat section of a global section
`w` of `N`, it gives the value of `w` at `x`. -/
theorem isChartFlatDualPoint.evaluate_eq {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    (N : QuasicoherentSheaf U) :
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
      (x : (normalSheafChartTests F q sameScheme).obj V' ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
      (ξ : (SheafOfModules.dual (toFlat.obj N)).val.obj (op V'))
      (_ : isChartFlatDualPoint F site q sameScheme N V' x ξ),
      (real.choose.hom.app (op V') (evaluateSheafDualSection R (toFlat.obj N) V'
        ((toFlat.obj N).val.map f.op t) ξ)).down =
        conePointSectionValue N ((normalSheafChartTests F q sameScheme).obj V') x w := by
  subst U
  refine fun V V' f oi range w t ht x ξ hx => ?_
  let project := Over.post (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙
      Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
      Over.iteratedSliceForward ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj q).base
  let real := flatSlice_vectorModuleRealization F site q
  let ev := real.choose_spec.choose_spec.2.choose
  let R := site.structureSheafAsSmall.{0,1,1}.over q
  let M := real.choose_spec.choose.obj N
  have h₀ := hx V' (𝟙 V') (M.val.map f.op t)
  have h₁ : (SheafOfModules.dual M).val.map (𝟙 V').op ξ = ξ :=
    ConcreteCategory.congr_hom ((SheafOfModules.dual M).val.presheaf.map_id (op V')) ξ
  have h₂ : (((ev.hom.app N).app (op V')) (M.val.map f.op t)).down =
      (project.obj V').hom.pullbackSections N.obj ⊤ w := by
    have h₃ : ((ev.hom.app N).app (op V)) t = ULift.up (Scheme.Hom.pullbackSectionsLE (project.obj V).hom N.obj ⊤ ⊤
        (project.obj V).hom.preimage_top.ge w) :=
      ht.trans (congrArg ULift.up (chartNativeFlatOpenSection_rfl _ N ⊤ oi range w _))
    have h₄ := ConcreteCategory.congr_hom ((ev.hom.app N).naturality f.op) t
    have h₅ := congrArg (fun a => (ULift.down ((((SheafOfModules.isQuasicoherent _).ι ⋙ Scheme.bigPresheafFunctor _ ⋙
          PresheafOfModules.toPresheaf _ ⋙
          (Functor.whiskeringLeft _ _ _).obj project.op ⋙
          (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{1, 0}).obj N).map f.op a))) h₃
    refine (congrArg ULift.down h₄).trans (h₅.trans ?_)
    refine (Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE N.obj (project.map f) ⊤
      (project.obj V).hom.preimage_top.ge (project.obj V').hom.preimage_top.ge w).trans ?_
    exact Scheme.Hom.pullbackSectionsLE_top _ _ _
  have h₆ := pulledFunctional_pullbackSections N.obj (project.map (𝟙 V')).left
    ((normalSheafChartTests F q rfl).obj V').hom (project.obj V').hom
    (by
      change (project.map (𝟙 V')).left ≫ ((project.obj V').hom ≫ 𝟙 _) = (project.obj V').hom
      rw [Category.comp_id, Over.w])
    (relativeSpecSymmetricAlgebraPullbackHomEquiv N _ x) w
  refine (congrArg (fun a => (real.choose.hom.app (op V') (evaluateSheafDualSection R M V'
    (M.val.map f.op t) a)).down) h₁.symm).trans (h₀.trans ?_)
  refine (congrArg _ h₂).trans (h₆.trans ?_)
  exact (appTop_of_eq_id _ (congrArg CommaMorphism.left (project.map_id V')) _).trans
    (conePointSectionValue_eq N _ x w).symm

/-- Specialize the identification of flat dual points to a single test and point. -/
theorem isChartFlatDualPointIdentification.apply {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U) (N : QuasicoherentSheaf U) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let R := O.over q
    let realization := flatSlice_vectorModuleRealization F site q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      sameScheme ▸ realization.choose_spec.choose
    let M := toFlat.obj N
    letI := TauCeti.SheafOfModules.monoidalClosed R
    ∀ identify : (∀ V : Over q, ((normalSheafChartTests F q sameScheme).obj V ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X) →
      (SheafOfModules.dual M).val.obj (op V)),
      isChartFlatDualPointIdentification F site q sameScheme N identify →
        ∀ V x, isChartFlatDualPoint F site q sameScheme N V x (identify V x) := by
  intro O R realization toFlat M identify h
  exact h

end HodgeAtoms.Stack
