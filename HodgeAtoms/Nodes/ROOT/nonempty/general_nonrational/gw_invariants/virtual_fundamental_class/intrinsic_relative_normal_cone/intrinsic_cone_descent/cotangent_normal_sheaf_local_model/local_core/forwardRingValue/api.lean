module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.site_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.chosen_scalar

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPoint
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

variable {S : Scheme.{0}} (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
  [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)
  (Y : AsSmall.{1} F.CoGrothendieck) (A : Over Y)

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardScalarValue :
    let e := cotangentBigFlatSiteEquivalence F
    let C := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}
    let b := (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse) ⋙ e.functor
    let B := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ totalProj F
    let j : b ≅ C := Functor.isoWhiskerLeft C e.counitIso
    let θ := Functor.isoWhiskerRight j B ≪≫ sliceExtensionTotalComparisonProjection F
    let real := flatSlice_vectorModuleRealization F site Y
    let ρ := cotangentBigFlatSiteEquivalence_ringIso F site
    let T := site.structureSheafAsSmall.{0,1,1}
    ∀ (z : ((F.comp catULift.{1}).comp catObjectULift.{2}).CoGrothendieck)
      (a : A.left ⟶ e.functor.obj z) (x : (sliceExtension F).CoGrothendieck)
      (k : e.functor.obj z = b.obj x) (p : B.obj A.left ⟶ x.base),
      B.map a ≫ B.map (eqToHom k) ≫ θ.hom.app x = p →
      ∀ (s : (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf S)).obj.obj
        (op z.base)) (r : Γ(x.base, ⊤)), HEq s.down r →
      (real.choose.hom.app (op A) (T.obj.map a.op (ρ.hom.app (op z) s))).down =
        p.appTop r := by
  intro e C b B j θ real ρ T z a x k p hp s r hs
  have he : z.base.left = x.base := (congrArg B.obj k).trans x.fiber.2
  have ht : B.map (eqToHom k) ≫ θ.hom.app x = eqToHom he := by
    change B.map (eqToHom k) ≫ B.map (𝟙 _) ≫ eqToHom x.fiber.2 = _
    rw [B.map_id, Category.id_comp, eqToHom_map, eqToHom_trans]
  have hval : ∀ v, (real.choose.hom.app (op A)
      (ρ.hom.app (op (e.inverse.obj A.left)) v)).down = v.down := by
    intro s
    let lift : CommRingCat.{0} → CommRingCat.{1} := fun X => CommRingCat.of (ULift.{1} X)
    let h := congrFun (congrArg Functor.obj site.carrierSheaf_eq) (op (AsSmall.down.obj A.left))
    refine flatSlice_chosen_ringIso_value F site Y A s.down (congrArg lift h) _ ?_
    have hh : ∀ {X Z : CommRingCat.{0}} (p : X = Z) (t : ULift.{1} Z),
        (eqToHom (congrArg lift p)).hom
          (ULift.up ((eqToIso p.symm).hom t.down)) = t := by
      intro X Z p t
      subst Z
      rfl
    exact hh h s
  rw [← hp, ht]
  have hn := ConcreteCategory.congr_hom (ρ.hom.naturality (e.inverse.map a).op) s
  have ev : (real.choose.hom.app (op A) (T.obj.map a.op (ρ.hom.app (op z) s))).down =
      (B.map a).appTop s.down := by
    refine Eq.trans (congrArg (fun t : T.obj.obj (op A.left) =>
      (real.choose.hom.app (op A) t).down) hn.symm) ?_
    exact hval _
  rw [ev]
  suffices ∀ {Z W V : Scheme.{0}} (f : Z ⟶ W) (h : W = V)
      (s : Γ(W, ⊤)) (t : Γ(V, ⊤)), HEq s t → f.appTop s = (f ≫ eqToHom h).appTop t by
    exact this _ he _ _ hs
  intro Z W V f h s t hst
  subst V
  rw [eqToHom_refl, Category.comp_id, eq_of_heq hst]

end HodgeAtoms.Stack.CotangentLocal
