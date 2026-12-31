module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.liftChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.transport_units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import Mathlib.AlgebraicGeometry.EffectiveEpi
import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj CartesianMonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack.CotangentLocal
open Pseudofunctor.CoGrothendieck

variable {U V : Scheme.{0}} {A' C' : Over V} {A C : Over U}
    [GrpObj A'] [ModObj A' C'] [GrpObj A] [ModObj A C]
    {h : V ⟶ U} {a : A'.left ⟶ A.left} {c : C'.left ⟶ C.left}

set_option backward.isDefEq.respectTransparency false in
theorem normalQuotientPushforward_over {D : Type*} [Category* D]
    {P : D ⥤ (quotientSlice A' C').CoGrothendieck}
    {R : D ⥤ (quotientSlice A C).CoGrothendieck}
    (p : NormalQuotientPushforward h a c P R) {x y : D} (f : x ⟶ y) :
    (R.map f).base.left ≫ eqToHom (p.overTest y) =
      eqToHom (p.overTest x) ≫ (P.map f).base.left := by
  have := (P.obj x).fiber.isTorsor.isFlat
  have := (P.obj x).fiber.isTorsor.isSurjective
  have := (P.obj x).fiber.isTorsor.locallyOfFinitePresentation
  have l : (normalQuotientCarrierMap (R.map f)).left ≫ (R.obj y).fiber.π.left =
      (R.obj x).fiber.π.left ≫ (R.map f).base.left :=
    congrArg Over.Hom.left (normalQuotientCarrierMap_laws (R.map f)).1
  have r : (normalQuotientCarrierMap (P.map f)).left ≫ (P.obj y).fiber.π.left =
      (P.obj x).fiber.π.left ≫ (P.map f).base.left :=
    congrArg Over.Hom.left (normalQuotientCarrierMap_laws (P.map f)).1
  apply (cancel_epi (eqToHom (p.overTest x).symm)).mp
  apply (cancel_epi (P.obj x).fiber.π.left).mp
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
    ← p.overProjection, Category.assoc, ← Category.assoc (R.obj x).fiber.π.left,
    ← l, Category.assoc, ← Category.assoc (p.unit x) (normalQuotientCarrierMap (R.map f)).left,
    ← p.naturality f, Category.assoc, ← Category.assoc (p.unit y),
    p.overProjection, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id, r]

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_lift_push
    {P : (quotientSlice A' C').CoGrothendieck ⥤ (quotientSlice A C).CoGrothendieck}
    (p : NormalQuotientPushforward h a c (𝟭 _) P) :
    ∃ g : sliceExtension (quotientSlice A' C') ⟶ sliceExtension (quotientSlice A C),
      Nonempty (NormalQuotientPushforward h a c (sliceExtensionTotalComparison (quotientSlice A' C'))
        (Pseudofunctor.CoGrothendieck.map g ⋙ sliceExtensionTotalComparison (quotientSlice A C))) := by
  let F := quotientSlice A' C'
  let H := quotientSlice A C
  let S := sliceExtensionTotalComparison F
  let Q := sliceExtensionTotalComparison H
  let B := forget H ⋙ Over.forget U
  have : Q.IsEquivalence := sliceExtensionTotalComparison_isEquivalence H
  let u : NormalQuotientPushforward h a c S (S ⋙ P) :=
    { unit := fun x => p.unit (S.obj x)
      overTest := fun x => p.overTest (S.obj x)
      overChart := fun x => p.overChart (S.obj x)
      overProjection := fun x => p.overProjection (S.obj x)
      overCone := fun x => p.overCone (S.obj x)
      equivariant := fun x => p.equivariant (S.obj x)
      naturality := fun f => p.naturality (S.map f) }
  let q : Q ⋙ B ≅ forget (sliceExtension H) :=
    NatIso.ofComponents (fun x => eqToIso x.fiber.2) (by
      intro x y f
      change (Q.map f).base.left ≫ eqToHom y.fiber.2 = eqToHom x.fiber.2 ≫ f.base
      rw [← HodgeAtoms.sliceExtensionTotalComparison_map_base_left H f, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp])
  let t : (S ⋙ P) ⋙ B ≅ forget (sliceExtension F) :=
    NatIso.ofComponents (fun x => eqToIso ((u.overTest x).trans x.fiber.2)) (by
      intro x y f
      change ((S ⋙ P).map f).base.left ≫ eqToHom ((u.overTest y).trans y.fiber.2) =
        eqToHom ((u.overTest x).trans x.fiber.2) ≫ f.base
      rw [← eqToHom_trans (u.overTest y) y.fiber.2, ← eqToHom_trans (u.overTest x) x.fiber.2, ← Category.assoc, normalQuotientPushforward_over u,
        Category.assoc, Category.assoc]
      apply congrArg (eqToHom (u.overTest x) ≫ ·)
      rw [← HodgeAtoms.sliceExtensionTotalComparison_map_base_left F f, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp])
  have hH : ∀ W : Scheme.{0}ᵒᵖ, IsGroupoid ((sliceExtension H).obj ⟨W⟩) := by
    intro W
    exact sliceExtension_isGroupoid (F := H) (fun X => inferInstanceAs
      (IsGroupoid (QuotientStackObj A C X.unop))) W.unop
  obtain ⟨g,e,he⟩ := strongTrans_of_comparison hH B Q (S ⋙ P) q t
  let m := Pseudofunctor.CoGrothendieck.map g
  refine ⟨g, normalQuotientPushforward_postcomp u e.hom
    (fun x => (m.obj x).fiber.2.trans x.fiber.2.symm) ?_⟩
  intro x
  apply (cancel_mono (eqToHom (m.obj x).fiber.2)).mp
  rw [eqToHom_trans]
  exact he x

end HodgeAtoms.Stack.CotangentLocal
