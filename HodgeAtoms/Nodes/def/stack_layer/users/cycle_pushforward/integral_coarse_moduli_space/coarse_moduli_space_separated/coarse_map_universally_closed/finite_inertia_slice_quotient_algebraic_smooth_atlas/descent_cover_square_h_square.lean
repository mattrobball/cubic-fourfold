module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import StacksFrontier.AlgebraicGeometry.Spaces.Representable.Bootstrap.SeparatedQuasiFiniteDescent
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentableProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothMorphismProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.schemePresheafTwoFibrePresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverPointIso
import StacksFrontier.CategoryTheory.TwoFibreProductOverRetarget
import StacksFrontier.CategoryTheory.FiberedCategory.ElementsSection
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverComparison

/-!
# The `H` side of the cover square and its equivalence

Step of
`finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover_square`:
there is a presheaf `H` on the big fppf site of the point's scheme with maps from the
restriction of `W` and to the functor of points of the point's scheme making the cover
square cartesian, with `H` a sheaf, and the first projection of the 2-fibre product of
the restriction of `pOver` with the point `y` equivalent over that site to the category
of elements of the pullback of the bottom map along the identity.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma coverSquare_mid_comm_iff
    {F : SchPseudofunctor.{u}} {Ua U₀ W W' : Scheme.{u}}
    (pU : (schemeStack Ua).toSchPseudofunctor.StrongTrans F)
    (τ : (schemeStack U₀).toSchPseudofunctor.StrongTrans F)
    (f : W ⟶ W')
    (x : (schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U₀) pU τ).obj (op W))
    (x' : (schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U₀) pU τ).obj (op W'))
    (s : W ⟶ U₀) (s' : W' ⟶ U₀)
    (hs : x.snd.as = s) (hs' : x'.snd.as = s') (hsw : s = f ≫ s')
    (hfst : x.fst.as = f ≫ x'.fst.as) :
    let hfst_u : (ULift.up x.fst : ULift.{u + 1} (Discrete (W ⟶ Ua))) =
        ((Pseudofunctor.ofPresheaf (yoneda.obj Ua)).map f.op.toLoc).toFunctor.obj ⟨x'.fst⟩ :=
      congrArg (fun z => ULift.up (Discrete.mk z)) (hfst.trans
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
          (P := yoneda.obj Ua) f.op.toLoc ⟨x'.fst⟩).symm)
    let hsnd_u : (ULift.up x.snd : ULift.{u + 1} (Discrete (W ⟶ U₀))) = ⟨⟨s⟩⟩ :=
      congrArg (fun w => ULift.up (Discrete.mk w)) hs
    let hsnd_u' : (ULift.up x'.snd : ULift.{u + 1} (Discrete (W' ⟶ U₀))) = ⟨⟨s'⟩⟩ :=
      congrArg (fun w => ULift.up (Discrete.mk w)) hs'
    let hsw_u : (⟨⟨s⟩⟩ : ULift.{u + 1} (Discrete (W ⟶ U₀))) =
        ((Pseudofunctor.ofPresheaf (yoneda.obj U₀)).map f.op.toLoc).toFunctor.obj ⟨⟨s'⟩⟩ :=
      congrArg (fun z => ULift.up (Discrete.mk z)) (hsw.trans
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
          (P := yoneda.obj U₀) f.op.toLoc ⟨⟨s'⟩⟩).symm)
    let mid_x := x.iso.hom ≫
      eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsnd_u) ≫
      (F.mapId ⟨op W⟩).inv.toNatTrans.app ((τ.app ⟨op W⟩).toFunctor.obj ⟨⟨s⟩⟩)
    let mid_x' := x'.iso.hom ≫
      eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u') ≫
      (F.mapId ⟨op W'⟩).inv.toNatTrans.app ((τ.app ⟨op W'⟩).toFunctor.obj ⟨⟨s'⟩⟩)
    let fp_fib := (pU.app ⟨op W⟩).toFunctor.map (eqToHom hfst_u) ≫
      (Cat.Hom.toNatIso (pU.naturality f.op.toLoc)).hom.app ⟨x'.fst⟩
    let pt_fib := (τ.app ⟨op W⟩).toFunctor.map (eqToHom hsw_u) ≫
      (Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).hom.app ⟨⟨s'⟩⟩
    (fp_fib ≫ (F.map f.op.toLoc).toFunctor.map mid_x' ≫
      (Cat.Hom.toNatIso (F.mapComp (𝟙 W').op.toLoc f.op.toLoc)).inv.app
        ((τ.app ⟨op W'⟩).toFunctor.obj ⟨⟨s'⟩⟩) =
     mid_x ≫ (F.map (𝟙 W).op.toLoc).toFunctor.map pt_fib ≫
      (Cat.Hom.toNatIso (F.mapComp f.op.toLoc (𝟙 W).op.toLoc)).inv.app
        ((τ.app ⟨op W'⟩).toFunctor.obj ⟨⟨s'⟩⟩)) ↔
    x.iso.hom =
      eqToHom (congrArg (pU.app ⟨op W⟩).toFunctor.obj hfst_u) ≫
      ((schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U₀) pU τ).map f.op x').iso.hom ≫
      eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj
        (congrArg (fun z => ULift.up (Discrete.mk z))
          ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
            (P := yoneda.obj U₀) f.op.toLoc ⟨x'.snd⟩).trans
            ((congrArg (f ≫ ·) hs').trans (hsw.symm.trans hs.symm))))) := by
  intro hfst_u hsnd_u hsnd_u' hsw_u mid_x mid_x' fp_fib pt_fib
  have hsub : ∀ {A : Type u} {u v : ULift.{u + 1, u} (Discrete A)} (m₁ m₂ : u ⟶ v), m₁ = m₂ := by
    intro A u v m₁ m₂; exact Subsingleton.elim m₁ m₂
  have h_map₂_id_app : ∀ {X₀ Y₀ : LocallyDiscrete Schemeᵒᵖ} (u : X₀ ⟶ Y₀) (z : F.obj X₀),
      (F.map₂ (𝟙 u)).toNatTrans.app z = 𝟙 _ := by
    intro X₀ Y₀ u z
    exact congrArg (fun (φ : F.map u ⟶ F.map u) => φ.toNatTrans.app z) (F.map₂_id u)
  have h_inv_eq : ∀ {C : Type (u + 1)} [Category.{u} C] {A₀ B₀ : C}
      (a : A₀ ≅ B₀) (b : B₀ ≅ A₀), a.hom ≫ b.hom = 𝟙 A₀ → b.inv ≫ a.inv = 𝟙 A₀ := by
    intro _ _ A₀ B₀ a b hab
    exact congrArg Iso.inv (show a ≪≫ b = Iso.refl A₀ from Iso.ext hab)
  have h_lhs_unit : ∀ (y : F.obj ⟨op W'⟩),
      (F.map f.op.toLoc).toFunctor.map ((F.mapId ⟨op W'⟩).inv.toNatTrans.app y) ≫
        (Cat.Hom.toNatIso (F.mapComp (𝟙 W').op.toLoc f.op.toLoc)).inv.app y = 𝟙 _ := by
    intro y
    have hu := CategoryTheory.Pseudofunctor.mapComp'_hom_app_comp_map_mapId'_hom_app F
      (𝟙 (⟨op W'⟩ : LocallyDiscrete Schemeᵒᵖ)) rfl f.op.toLoc (Category.id_comp _) y
    have h2 : (F.mapId' (𝟙 (⟨op W'⟩ : LocallyDiscrete Schemeᵒᵖ)) rfl).hom.toNatTrans.app y =
        (F.mapId ⟨op W'⟩).hom.toNatTrans.app y := by
      change (F.map₂ (𝟙 _)).toNatTrans.app y ≫ (F.mapId ⟨op W'⟩).hom.toNatTrans.app y = _
      rw [h_map₂_id_app]; exact Category.id_comp _
    rw [h2] at hu
    let h_a := (Cat.Hom.toNatIso (F.mapComp' (𝟙 (⟨op W'⟩ : LocallyDiscrete Schemeᵒᵖ)) f.op.toLoc f.op.toLoc (Category.id_comp _))).app y
    let h_b := (F.map f.op.toLoc).toFunctor.mapIso ((Cat.Hom.toNatIso (F.mapId ⟨op W'⟩)).app y)
    have h_eq := h_inv_eq h_a h_b hu
    have h_inv_a : h_a.inv = (Cat.Hom.toNatIso (F.mapComp (𝟙 W').op.toLoc f.op.toLoc)).inv.app y := by
      change (F.mapComp (𝟙 _) f.op.toLoc).inv.toNatTrans.app y ≫ (F.map₂ (eqToHom (Category.id_comp _))).toNatTrans.app y = _
      rw [show eqToHom (Category.id_comp _) = 𝟙 _ from eqToHom_refl _ _]
      exact (congrArg (_ ≫ ·) (h_map₂_id_app _ y)).trans (Category.comp_id _)
    have h_inv_b : h_b.inv = (F.map f.op.toLoc).toFunctor.map ((F.mapId ⟨op W'⟩).inv.toNatTrans.app y) := rfl
    rw [h_inv_a, h_inv_b] at h_eq
    exact h_eq
  have h_rhs_unit : ∀ (y : F.obj ⟨op W'⟩),
      (F.mapId ⟨op W⟩).inv.toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj y) ≫
        (Cat.Hom.toNatIso (F.mapComp f.op.toLoc (𝟙 W).op.toLoc)).inv.app y = 𝟙 _ := by
    intro y
    have hu := CategoryTheory.Pseudofunctor.mapComp'_hom_app_comp_mapId'_hom_app F
      (𝟙 (⟨op W⟩ : LocallyDiscrete Schemeᵒᵖ)) rfl f.op.toLoc (Category.comp_id _) y
    have h2 : (F.mapId' (𝟙 (⟨op W⟩ : LocallyDiscrete Schemeᵒᵖ)) rfl).hom.toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj y) =
        (F.mapId ⟨op W⟩).hom.toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj y) := by
      change (F.map₂ (𝟙 _)).toNatTrans.app _ ≫ (F.mapId ⟨op W⟩).hom.toNatTrans.app _ = _
      rw [h_map₂_id_app]; exact Category.id_comp _
    rw [h2] at hu
    let h_a := (Cat.Hom.toNatIso (F.mapComp' f.op.toLoc (𝟙 (⟨op W⟩ : LocallyDiscrete Schemeᵒᵖ)) f.op.toLoc (Category.comp_id _))).app y
    let h_b := (Cat.Hom.toNatIso (F.mapId ⟨op W⟩)).app ((F.map f.op.toLoc).toFunctor.obj y)
    have h_eq := h_inv_eq h_a h_b hu
    have h_inv_a : h_a.inv = (Cat.Hom.toNatIso (F.mapComp f.op.toLoc (𝟙 W).op.toLoc)).inv.app y := by
      change (F.mapComp f.op.toLoc (𝟙 _)).inv.toNatTrans.app y ≫ (F.map₂ (eqToHom (Category.comp_id _))).toNatTrans.app y = _
      rw [show eqToHom (Category.comp_id _) = 𝟙 _ from eqToHom_refl _ _]
      exact (congrArg (_ ≫ ·) (h_map₂_id_app _ y)).trans (Category.comp_id _)
    have h_inv_b : h_b.inv = (F.mapId ⟨op W⟩).inv.toNatTrans.app ((F.map f.op.toLoc).toFunctor.obj y) := rfl
    rw [h_inv_a, h_inv_b] at h_eq
    exact h_eq
  have h_lhs_simp :
      fp_fib ≫ (F.map f.op.toLoc).toFunctor.map mid_x' ≫
        (Cat.Hom.toNatIso (F.mapComp (𝟙 W').op.toLoc f.op.toLoc)).inv.app
          ((τ.app ⟨op W'⟩).toFunctor.obj ⟨⟨s'⟩⟩) =
      fp_fib ≫ (F.map f.op.toLoc).toFunctor.map x'.iso.hom ≫
        (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u')) := by
    have h_l_alg : ∀ {C : Type (u + 1)} [Category.{u} C] {X₀ X₁ X₂ X₃ : C}
        (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₂),
        c ≫ d = 𝟙 X₂ → (a ≫ b ≫ c) ≫ d = a ≫ b := by
      intro _ _ _ _ _ _ a b c d hcd
      rw [Category.assoc, Category.assoc, hcd, Category.comp_id]
    have h_mc1 := (F.map f.op.toLoc).toFunctor.map_comp x'.iso.hom
      (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u') ≫
        (F.mapId ⟨op W'⟩).inv.toNatTrans.app ((τ.app ⟨op W'⟩).toFunctor.obj ⟨⟨s'⟩⟩))
    have h_mc2 := (F.map f.op.toLoc).toFunctor.map_comp
      (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u'))
      ((F.mapId ⟨op W'⟩).inv.toNatTrans.app ((τ.app ⟨op W'⟩).toFunctor.obj ⟨⟨s'⟩⟩))
    have h_mid_map : (F.map f.op.toLoc).toFunctor.map mid_x' =
        (F.map f.op.toLoc).toFunctor.map x'.iso.hom ≫
          (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u')) ≫
          (F.map f.op.toLoc).toFunctor.map ((F.mapId ⟨op W'⟩).inv.toNatTrans.app _) :=
      h_mc1.trans (congrArg (_ ≫ ·) h_mc2)
    exact congrArg (fp_fib ≫ ·)
      ((congrArg (· ≫ _) h_mid_map).trans (h_l_alg _ _ _ _ (h_lhs_unit _)))
  have h_rhs_simp :
      mid_x ≫ (F.map (𝟙 W).op.toLoc).toFunctor.map pt_fib ≫
        (Cat.Hom.toNatIso (F.mapComp f.op.toLoc (𝟙 W).op.toLoc)).inv.app
          ((τ.app ⟨op W'⟩).toFunctor.obj ⟨⟨s'⟩⟩) =
      x.iso.hom ≫ eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsnd_u) ≫ pt_fib := by
    have h_r_alg : ∀ {C : Type (u + 1)} [Category.{u} C] {X₀ X₁ X₂ X₃ : C}
        (u : X₀ ⟶ X₁) (v : X₁ ⟶ X₂) (w : X₀ ⟶ X₃) (x : X₃ ⟶ X₂) (z : X₂ ⟶ X₃),
        u ≫ v = w ≫ x → x ≫ z = 𝟙 X₃ → u ≫ v ≫ z = w := by
      intro _ _ _ _ _ _ u v w x z h1 h2
      rw [← Category.assoc, h1, Category.assoc, h2, Category.comp_id]
    have h_nat_id := (Cat.Hom.toNatIso (F.mapId ⟨op W⟩)).inv.naturality pt_fib
    have h_tail : (F.mapId ⟨op W⟩).inv.toNatTrans.app ((τ.app ⟨op W⟩).toFunctor.obj ⟨⟨s⟩⟩) ≫
        (F.map (𝟙 W).op.toLoc).toFunctor.map pt_fib ≫
        (Cat.Hom.toNatIso (F.mapComp f.op.toLoc (𝟙 W).op.toLoc)).inv.app
          ((τ.app ⟨op W'⟩).toFunctor.obj ⟨⟨s'⟩⟩) = pt_fib :=
      h_r_alg _ _ _ _ _ h_nat_id.symm (h_rhs_unit _)
    have h_r_assoc : ∀ {C : Type (u + 1)} [Category.{u} C] {X₀ X₁ X₂ X₃ X₄ : C}
        (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄),
        (a ≫ b ≫ c) ≫ d = a ≫ b ≫ (c ≫ d) := by
      intro _ _ _ _ _ _ _ a b c d
      rw [Category.assoc, Category.assoc]
    exact (h_r_assoc _ _ _ _).trans
      (congrArg (x.iso.hom ≫ ·) (congrArg (eqToHom _ ≫ ·) h_tail))
  rw [h_lhs_simp, h_rhs_simp]
  -- Now reduce both sides using `eqToHom` on the discrete fibers of `yoneda.obj U₀`.
  have h_mid_nat : ∀ {s₁ s₂ : ULift.{u + 1} (Discrete (W' ⟶ U₀))} (hs₀ : s₁ = s₂),
      (τ.naturality f.op.toLoc).hom.toNatTrans.app s₁ ≫
        (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hs₀)) =
      (τ.app ⟨op W⟩).toFunctor.map
        (eqToHom (congrArg ((Pseudofunctor.ofPresheaf (yoneda.obj U₀)).map f.op.toLoc).toFunctor.obj hs₀)) ≫
        (Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).hom.app s₂ := by
    intro s₁ s₂ hs₀; subst hs₀
    have h1 : (F.map f.op.toLoc).toFunctor.map
        (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj (rfl : s₁ = s₁))) = 𝟙 _ := by
      rw [eqToHom_refl, (F.map f.op.toLoc).toFunctor.map_id]
    have h2 : (τ.app ⟨op W⟩).toFunctor.map
        (eqToHom (congrArg ((Pseudofunctor.ofPresheaf (yoneda.obj U₀)).map f.op.toLoc).toFunctor.obj (rfl : s₁ = s₁))) = 𝟙 _ :=
      (congrArg (τ.app ⟨op W⟩).toFunctor.map (eqToHom_refl _ _)).trans
        ((τ.app ⟨op W⟩).toFunctor.map_id _)
    exact (congrArg (_ ≫ ·) h1).trans ((Category.comp_id _).trans
      ((Category.id_comp _).symm.trans (congrArg (· ≫ _) h2.symm)))
  have h_nat_eq : (τ.naturality f.op.toLoc).hom.toNatTrans.app ⟨x'.snd⟩ ≫
        (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u')) =
      eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj
        (congrArg (fun z => ULift.up (Discrete.mk z))
          ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
            (P := yoneda.obj U₀) f.op.toLoc ⟨x'.snd⟩).trans
            ((congrArg (f ≫ ·) hs').trans (hsw.symm.trans hs.symm))))) ≫
      (eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsnd_u) ≫ pt_fib) := by
    rw [h_mid_nat hsnd_u']
    dsimp only [pt_fib]
    have h_eq3 : ∀ {a b c d : ULift.{u + 1} (Discrete (W ⟶ U₀))}
        (h₁ : a = d) (h₂ : a = b) (h₃ : b = c) (h₄ : c = d),
        (τ.app ⟨op W⟩).toFunctor.map (eqToHom h₁) =
        eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj h₂) ≫
          eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj h₃) ≫
          (τ.app ⟨op W⟩).toFunctor.map (eqToHom h₄) := by
      intro a b c d h₁ h₂ h₃ h₄
      subst h₂; subst h₃; subst h₄
      have h_id : (τ.app ⟨op W⟩).toFunctor.map (eqToHom h₁) =
          (τ.app ⟨op W⟩).toFunctor.map (eqToHom (rfl : a = a)) :=
        congrArg (τ.app ⟨op W⟩).toFunctor.map (hsub _ _)
      have h_r1 : eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj (rfl : a = a)) = 𝟙 _ := eqToHom_refl _ _
      exact h_id.trans (by
        rw [h_r1, Category.id_comp, Category.id_comp])
    refine (congrArg (· ≫ _) (h_eq3 _
      (congrArg (fun z => ULift.up (Discrete.mk z))
        ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
          (P := yoneda.obj U₀) f.op.toLoc ⟨x'.snd⟩).trans
          ((congrArg (f ≫ ·) hs').trans (hsw.symm.trans hs.symm))))
      hsnd_u hsw_u)).trans ?_
    have h_alg : ∀ {C : Type (u + 1)} [Category.{u} C] {X₀ X₁ X₂ X₃ X₄ : C}
        (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄),
        (a ≫ b ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by
      intro _ _ _ _ _ _ _ a b c d
      rw [Category.assoc, Category.assoc]
    exact h_alg _ _ _ _
  have h_eq_mid : fp_fib ≫ (F.map f.op.toLoc).toFunctor.map x'.iso.hom ≫
        (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u')) =
      (eqToHom (congrArg (pU.app ⟨op W⟩).toFunctor.obj hfst_u) ≫
        ((schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U₀) pU τ).map f.op x').iso.hom ≫
        eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj
          (congrArg (fun z => ULift.up (Discrete.mk z))
            ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
              (P := yoneda.obj U₀) f.op.toLoc ⟨x'.snd⟩).trans
              ((congrArg (f ≫ ·) hs').trans (hsw.symm.trans hs.symm)))))) ≫
      (eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsnd_u) ≫ pt_fib) := by
    have h_nat_iso : ((schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U₀) pU τ).map f.op x').iso.hom =
        (pU.naturality f.op.toLoc).hom.toNatTrans.app ⟨x'.fst⟩ ≫
          (F.map f.op.toLoc).toFunctor.map x'.iso.hom ≫
          (τ.naturality f.op.toLoc).inv.toNatTrans.app ⟨x'.snd⟩ := rfl
    have h_cancel_nat : (τ.naturality f.op.toLoc).inv.toNatTrans.app ⟨x'.snd⟩ ≫
        (τ.naturality f.op.toLoc).hom.toNatTrans.app ⟨x'.snd⟩ = 𝟙 _ :=
      congrArg (fun φ => φ.toNatTrans.app ⟨x'.snd⟩) (τ.naturality f.op.toLoc).inv_hom_id
    have h_comp_nat : ((schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U₀) pU τ).map f.op x').iso.hom ≫
          (τ.naturality f.op.toLoc).hom.toNatTrans.app ⟨x'.snd⟩ =
        (pU.naturality f.op.toLoc).hom.toNatTrans.app ⟨x'.fst⟩ ≫
          (F.map f.op.toLoc).toFunctor.map x'.iso.hom := by
      have h_ac : ∀ {C : Type (u + 1)} [Category.{u} C] {X₀ X₁ X₂ X₃ : C}
          (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₂),
          c ≫ d = 𝟙 X₂ → (a ≫ b ≫ c) ≫ d = a ≫ b := by
        intro _ _ _ _ _ _ a b c d hcd
        rw [Category.assoc, Category.assoc, hcd, Category.comp_id]
      rw [h_nat_iso]
      exact h_ac _ _ _ _ h_cancel_nat
    dsimp only [fp_fib]
    rw [show (pU.app ⟨op W⟩).toFunctor.map (eqToHom hfst_u) =
        eqToHom (congrArg (pU.app ⟨op W⟩).toFunctor.obj hfst_u) from
      eqToHom_map (pU.app ⟨op W⟩).toFunctor hfst_u]
    have h_alg : ∀ {C : Type (u + 1)} [Category.{u} C] {X₀ X₁ X₂ X₃ X₄ : C}
        (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄),
        (a ≫ b ≫ c) ≫ d = a ≫ b ≫ (c ≫ d) := by
      intro _ _ _ _ _ _ _ a b c d
      rw [Category.assoc, Category.assoc]
    have h_lhs_a : (eqToHom (congrArg (pU.app ⟨op W⟩).toFunctor.obj hfst_u) ≫
          (Cat.Hom.toNatIso (pU.naturality f.op.toLoc)).hom.app ⟨x'.fst⟩) ≫
        (F.map f.op.toLoc).toFunctor.map x'.iso.hom ≫
        (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u')) =
        eqToHom (congrArg (pU.app ⟨op W⟩).toFunctor.obj hfst_u) ≫
          (Cat.Hom.toNatIso (pU.naturality f.op.toLoc)).hom.app ⟨x'.fst⟩ ≫
          (F.map f.op.toLoc).toFunctor.map x'.iso.hom ≫
          (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u')) :=
      Category.assoc _ _ _
    have h_rhs_a : (eqToHom (congrArg (pU.app ⟨op W⟩).toFunctor.obj hfst_u) ≫
          ((schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U₀) pU τ).map f.op x').iso.hom ≫
          eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj
            (congrArg (fun z => ULift.up (Discrete.mk z))
              ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                (P := yoneda.obj U₀) f.op.toLoc ⟨x'.snd⟩).trans
                ((congrArg (f ≫ ·) hs').trans (hsw.symm.trans hs.symm)))))) ≫
        (eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsnd_u) ≫ pt_fib) =
        eqToHom (congrArg (pU.app ⟨op W⟩).toFunctor.obj hfst_u) ≫
          ((schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U₀) pU τ).map f.op x').iso.hom ≫
          eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj
            (congrArg (fun z => ULift.up (Discrete.mk z))
              ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                (P := yoneda.obj U₀) f.op.toLoc ⟨x'.snd⟩).trans
                ((congrArg (f ≫ ·) hs').trans (hsw.symm.trans hs.symm))))) ≫
          (eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsnd_u) ≫ pt_fib) :=
      h_alg _ _ _ _
    refine h_lhs_a.trans ((congrArg (eqToHom _ ≫ ·) ?_).trans h_rhs_a.symm)
    have h_l_re : (pU.naturality f.op.toLoc).hom.toNatTrans.app ⟨x'.fst⟩ ≫
        (F.map f.op.toLoc).toFunctor.map x'.iso.hom ≫
        (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u')) =
        ((pU.naturality f.op.toLoc).hom.toNatTrans.app ⟨x'.fst⟩ ≫
          (F.map f.op.toLoc).toFunctor.map x'.iso.hom) ≫
          (F.map f.op.toLoc).toFunctor.map (eqToHom (congrArg (τ.app ⟨op W'⟩).toFunctor.obj hsnd_u')) :=
      (Category.assoc _ _ _).symm
    refine h_l_re.trans ((congrArg (· ≫ _) h_comp_nat.symm).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h_nat_eq)
  rw [h_eq_mid]
  have h_iso₁ : IsIso ((τ.app ⟨op W⟩).toFunctor.map (eqToHom hsw_u)) := by
    rw [show (τ.app ⟨op W⟩).toFunctor.map (eqToHom hsw_u) =
      eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsw_u) from
      eqToHom_map (τ.app ⟨op W⟩).toFunctor hsw_u]
    infer_instance
  have h_iso₂ : IsIso ((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).hom.app ⟨⟨s'⟩⟩) := by
    change IsIso ((Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).app ⟨⟨s'⟩⟩).hom
    infer_instance
  have h_iso_pt : IsIso pt_fib := @IsIso.comp_isIso _ _ _ _ _ _ _ h_iso₁ h_iso₂
  haveI : IsIso (eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsnd_u) ≫ pt_fib) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance h_iso_pt
  exact ⟨fun h => (cancel_mono (eqToHom (congrArg (τ.app ⟨op W⟩).toFunctor.obj hsnd_u) ≫ pt_fib)).1 h.symm,
         fun h => congrArg (· ≫ _) h.symm⟩

private lemma coverSquare_e2'
    {S₀ : Scheme.{u}} {Ua : Scheme.{u}} {sUa : Ua ⟶ S₀} {𝒳 : StackOver S₀}
    {pOver : StackOver.Hom (schemeOverStack (Over.mk sUa)) 𝒳}
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hSB : B.Contains S₀}
    (U : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hSB)
    (τ : (schemeStack U.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((τ.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom) :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
        (StacksBridge.toCatFiberedInGroupoids B S₀ hSB
          (schemeOverStack (Over.mk sUa))).val.p
        (StacksBridge.toBigFppfProj B S₀ hSB 𝒳)
        (StacksBridge.mrPointFunctor B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ)
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
          StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳))
      (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
        (StacksBridge.toBigFppfProj B S₀ hSB
          (schemeOverStack (Over.mk sUa)))
        (StacksBridge.toBigFppfProj B S₀ hSB 𝒳)
        (StacksBridge.mrPointFunctor B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ)
        (StacksBridge.toBigFppfFunctor B S₀ hSB pOver))) := by
  let 𝒳_src : StackOver S₀ := schemeOverStack (Over.mk sUa)
  let cSrc := StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳_src
  have : cSrc.Full := StacksBridge.toCatFiberedInGroupoidsToObj_full B S₀ hSB 𝒳_src
  have : cSrc.Faithful := StacksBridge.toCatFiberedInGroupoidsToObj_faithful B S₀ hSB 𝒳_src
  let dSrc : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳_src ⥤
      (StacksBridge.toCatFiberedInGroupoids B S₀ hSB 𝒳_src).val.obj :=
    { obj a := StacksBridge.toCatFiberedInGroupoidsObj B S₀ hSB a
      map {a b} m := cSrc.preimage
        (eqToHom (StacksBridge.toCatFiberedInGroupoidsToObj_obj B S₀ hSB a) ≫ m ≫
          eqToHom (StacksBridge.toCatFiberedInGroupoidsToObj_obj B S₀ hSB b).symm)
      map_id a := cSrc.map_injective (by simp)
      map_comp f g := cSrc.map_injective (by simp) }
  have hdSrc_obj : ∀ a, cSrc.obj (dSrc.obj a) = a :=
    StacksBridge.toCatFiberedInGroupoidsToObj_obj B S₀ hSB
  have hcSrc_obj : ∀ z, dSrc.obj (cSrc.obj z) = z :=
    StacksBridge.toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj B S₀ hSB
  have hcSrc_p : cSrc ⋙ StacksBridge.toBigFppfProj B S₀ hSB 𝒳_src =
      (StacksBridge.toCatFiberedInGroupoids B S₀ hSB 𝒳_src).val.p :=
    StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S₀ hSB 𝒳_src
  have hdSrc_p : dSrc ⋙ (StacksBridge.toCatFiberedInGroupoids B S₀ hSB 𝒳_src).val.p =
      StacksBridge.toBigFppfProj B S₀ hSB 𝒳_src := by
    refine CategoryTheory.Functor.ext (fun a => ?_) (fun {a b} m => ?_)
    · exact (StacksBridge.toCatFiberedInGroupoids_p_obj B S₀ hSB a).trans
        (StacksBridge.toBigFppfProj_obj B S₀ hSB 𝒳_src a).symm
    · have h1 := StacksBridge.toCatFiberedInGroupoidsToObj_map_base B S₀ hSB (dSrc.map m)
      have h2 := congrArg (fun k =>
        eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B S₀ hSB (dSrc.obj a)) ≫
          k ≫
          eqToHom (StacksBridge.toCatFiberedInGroupoids_p_obj_toObj B S₀ hSB (dSrc.obj b)).symm) h1
      have h_eqToHom_base : ∀ {x y : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳_src} (h : x = y),
          (eqToHom h : x ⟶ y).base = eqToHom (congrArg (·.base) h) := by
        intro x y h; subst h; exact StacksBridge.toBigFppfObj_id_base B S₀ hSB x
      have h3 : (cSrc.map (dSrc.map m)).base =
          eqToHom (congrArg (fun x => x.base) (hdSrc_obj a)) ≫ m.base ≫
            eqToHom (congrArg (fun x => x.base) (hdSrc_obj b)).symm := by
        have hm : cSrc.map (dSrc.map m) = eqToHom (hdSrc_obj a) ≫ m ≫ eqToHom (hdSrc_obj b).symm := by
          simp [dSrc, cSrc]
        rw [hm, StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfObj_comp_base,
          h_eqToHom_base, h_eqToHom_base]
      rw [h3] at h2
      simpa [StacksBridge.toBigFppfProj_map, dSrc, cSrc, Category.assoc] using h2.symm
  let εSrc : cSrc ⋙ dSrc ≅ 𝟭 _ :=
    NatIso.ofComponents (fun z => eqToIso (hcSrc_obj z)) (fun {z w} α => by
      apply cSrc.map_injective
      simp only [Functor.comp_map, Functor.id_map, Functor.map_comp, eqToIso.hom,
        eqToHom_map, eqToHom_trans, Category.assoc]
      simp [dSrc, cSrc])
  let ηSrc : dSrc ⋙ cSrc ≅ 𝟭 _ :=
    NatIso.ofComponents (fun a => eqToIso (hdSrc_obj a)) (fun {a b} m => by
      simp [dSrc, cSrc])
  let γSrc : Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
        StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳 ≅
      cSrc ⋙ StacksBridge.toBigFppfFunctor B S₀ hSB pOver :=
    eqToIso (StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj B S₀ hSB pOver)
  let h_comp_eq := StacksBridge.homFunctor_toCatFiberedInGroupoidsMap_comp_toObj B S₀ hSB pOver
  let δSrc : StacksBridge.toBigFppfFunctor B S₀ hSB pOver ≅
      dSrc ⋙ (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
        StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳) :=
    NatIso.ofComponents (fun a =>
      eqToIso (by
        have h := Functor.congr_obj h_comp_eq (dSrc.obj a)
        exact (congrArg (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).obj (hdSrc_obj a)).symm.trans
          h.symm))
      (fun {a b} m => by
        dsimp only [NatIso.ofComponents_hom_app, eqToIso.hom, Functor.comp_map]
        have h_nat_d : ∀ {x y : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳_src}
            (h_eqa : (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).obj x =
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
                StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳).obj (dSrc.obj x))
            (h_eqb : (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).obj y =
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
                StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳).obj (dSrc.obj y))
            (f : x ⟶ y),
            (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).map f ≫ eqToHom h_eqb =
            eqToHom h_eqa ≫
              (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
                (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
                StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳).map (dSrc.map f) := by
          intro x y h_eqa h_eqb f
          have hf2 : cSrc.map (dSrc.map f) = eqToHom (hdSrc_obj x) ≫ f ≫ eqToHom (hdSrc_obj y).symm := by
            change cSrc.map (cSrc.preimage _) = _
            rw [cSrc.map_preimage]
          have h1f := Functor.congr_hom h_comp_eq (dSrc.map f)
          have h1f' : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳).map (dSrc.map f) =
              eqToHom (Functor.congr_obj h_comp_eq (dSrc.obj x)) ≫
                (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).map (cSrc.map (dSrc.map f)) ≫
                eqToHom (Functor.congr_obj h_comp_eq (dSrc.obj y)).symm := h1f
          rw [h1f', hf2]
          simp only [Functor.map_comp, eqToHom_map, Category.assoc]
          simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id]
        exact h_nat_d _ _ m)
  exact ⟨Stacks.CategoryTheory.TwoFibreProductOver.mapSndEquivalenceOver
    (pA := Over.map U.hom)
    (pW := (StacksBridge.toCatFiberedInGroupoids B S₀ hSB 𝒳_src).val.p)
    (pQ := StacksBridge.toBigFppfProj B S₀ hSB 𝒳_src)
    (pZ := StacksBridge.toBigFppfProj B S₀ hSB 𝒳)
    (y := StacksBridge.mrPointFunctor B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ)
    (Fw := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
      (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
      StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳)
    (Fq := StacksBridge.toBigFppfFunctor B S₀ hSB pOver)
    cSrc hcSrc_p γSrc
    (fun w => by
      rw [show γSrc.hom.app w = eqToHom (Functor.congr_obj h_comp_eq w) from eqToHom_app h_comp_eq w]
      refine IsHomLift.of_fac' _ _ _ ?_ ?_ ?_
      · exact (Functor.congr_obj (congrArg (· ⋙ StacksBridge.toBigFppfProj B S₀ hSB 𝒳) h_comp_eq) w).trans
          ((Functor.congr_obj (StacksBridge.toBigFppfFunctor_comp_proj B S₀ hSB pOver) (cSrc.obj w)).trans
            (Functor.congr_obj hcSrc_p w))
      · exact (Functor.congr_obj (StacksBridge.toBigFppfFunctor_comp_proj B S₀ hSB pOver) (cSrc.obj w)).trans
          (Functor.congr_obj hcSrc_p w)
      · exact (eqToHom_map _ _).trans (by simp))
    dSrc hdSrc_p δSrc
    (fun q => by
      refine IsHomLift.of_fac' _ _ _ (Functor.congr_obj (StacksBridge.toBigFppfFunctor_comp_proj B S₀ hSB pOver) q) ?_ ?_
      · exact ((Functor.congr_obj (congrArg (· ⋙ StacksBridge.toBigFppfProj B S₀ hSB 𝒳) h_comp_eq) (dSrc.obj q)).trans
          ((Functor.congr_obj (StacksBridge.toBigFppfFunctor_comp_proj B S₀ hSB pOver) (cSrc.obj (dSrc.obj q))).trans
            ((Functor.congr_obj hcSrc_p (dSrc.obj q)).trans
              (Functor.congr_obj hdSrc_p q))))
      · dsimp only [δSrc, NatIso.ofComponents_hom_app, eqToIso.hom]
        exact (eqToHom_map _ _).trans (by simp))
    εSrc ηSrc
    (fun w => by
      refine IsHomLift.of_fac' _ _ _ ?_ rfl ?_
      · exact (Functor.congr_obj hdSrc_p (cSrc.obj w)).trans (Functor.congr_obj hcSrc_p w)
      · dsimp only [εSrc, NatIso.ofComponents_hom_app, eqToIso.hom]
        exact (eqToHom_map _ _).trans (by simp))
    (fun q => by
      refine IsHomLift.of_fac' _ _ _ ?_ rfl ?_
      · exact (Functor.congr_obj hcSrc_p (dSrc.obj q)).trans (Functor.congr_obj hdSrc_p q)
      · change (StacksBridge.toBigFppfProj B S₀ hSB 𝒳_src).map (eqToHom (hdSrc_obj q)) = _
        rw [eqToHom_map]
        simp)
    (fun w => by
      simp [γSrc, δSrc, εSrc, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl])
    (fun q => by
      dsimp only [δSrc, ηSrc, NatIso.ofComponents_hom_app, eqToIso.hom]
      have hg : γSrc.hom.app (dSrc.obj q) = eqToHom (Functor.congr_obj h_comp_eq (dSrc.obj q)) :=
        eqToHom_app h_comp_eq (dSrc.obj q)
      rw [hg]
      have h_nat : ∀ {x y : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳_src}
          (h₁ : (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).obj x =
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳).obj (dSrc.obj x))
          (h₂ : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
              StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳).obj (dSrc.obj x) =
            (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).obj (cSrc.obj (dSrc.obj x)))
          (h₃ : cSrc.obj (dSrc.obj x) = y)
          (hxy : x = y),
          (eqToHom h₁ ≫ eqToHom h₂) ≫
            (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).map (eqToHom h₃) =
          eqToHom (congrArg (StacksBridge.toBigFppfFunctor B S₀ hSB pOver).obj hxy) := by
        intro x y h₁ h₂ h₃ hxy
        subst hxy
        simp only [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]
      exact h_nat _ _ (hdSrc_obj q) rfl)⟩

/-- With `E`, `F`, `a`, `g` the explicit restrictions in the cover square, there are `H`, `f`,
`b` making the square cartesian with `H` a sheaf and the stated equivalence over the site. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_presentation_transport_descent_b_descent_cover_square_h_square"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_presentationTransportDescentB_descentCoverSquare_hSquare
    (U' Ua : Scheme.{u})
    (𝒳 : StackOver (⊤_ Scheme.{u}))
    (a0 : StackInGroupoids.Hom (schemeStack U') 𝒳.X)
    (pOver : StackOver.Hom
      (schemeOverStack (Over.mk (Limits.terminal.from Ua))) 𝒳)
    (R : SpaceRep a0 pOver.left)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hSB : B.Contains (⊤_ Scheme.{u}))
    (U : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hSB)
    (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤
      (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.obj)
    (hy : y ⋙ (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p =
      Over.map U.hom)
    (τ : (schemeStack U.left.obj).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor)
    (hτ : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((τ.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom)
    (C : SpaceRep a0 τ)
    (θ : (y ⋙ StacksBridge.toCatFiberedInGroupoidsToObj B (⊤_ Scheme.{u}) hSB 𝒳) ≅
      StacksBridge.mrPointFunctor B (⊤_ Scheme.{u}) hSB 𝒳 U.left.property U.hom.hom τ hτ)
    (hθ : ∀ a, (StacksBridge.toBigFppfProj B (⊤_ Scheme.{u}) hSB 𝒳).IsHomLift
      (𝟙 ((Over.map U.hom).obj a)) (θ.hom.app a)) :
    ∃ (H : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
      (f : (StacksBridge.spaceRestriction B U.left.obj U.left.property
          (pullback R.toSource C.toSource)
          (pullback.snd R.toSource C.toSource ≫ C.toBase)).toFunctor ⟶ H)
      (b : H ⟶ yoneda.obj (Over.mk (𝟙 (B.obj U.left.property)))),
      IsPullback
        (StacksBridge.spaceRestrictionMap
          (q := pullback.snd R.toSource C.toSource ≫ C.toBase) (q' := C.toBase)
          (pullback.snd R.toSource C.toSource) rfl)
        f
        (Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
          (StacksBridge.spaceRestriction B U.left.obj U.left.property C.space
            C.toBase).toFunctor)
        b ∧
      Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B U.left.obj U.left.property) H ∧
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p
          (StacksBridge.toCatFiberedInGroupoids B (⊤_ Scheme.{u}) hSB 𝒳).val.p y
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B (⊤_ Scheme.{u}) hSB pOver)))
        (Stacks.CategoryTheory.presheafOfCategories
          ((pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b)
            ⋙ typeToCat)).p) := by
  let S₀ : Scheme.{u} := ⊤_ Scheme.{u}
  let pU : (schemeStack Ua).toSchPseudofunctor.StrongTrans 𝒳.X.toSchPseudofunctor := pOver.left
  let H_all : SchemePresheaf.{u} :=
    schemePresheafTwoFibrePresheaf (yoneda.obj Ua) (yoneda.obj U.left.obj) pU τ
  let qH : H_all ⟶ yoneda.obj U.left.obj :=
    { app _ := TypeCat.ofHom fun p => p.snd.as
      naturality _ _ _ := by
        ext p
        rfl }
  let H : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u :=
    (StacksBridge.spaceRestriction B U.left.obj U.left.property H_all qH).toFunctor
  let b : H ⟶ yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))) :=
    Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property H
  -- Helper: morphism equality for discrete ULift categories
  have hsub : ∀ {A : Type u} {x y : ULift.{u + 1} (Discrete A)} (m₁ m₂ : x ⟶ y), m₁ = m₂ :=
    fun m₁ m₂ => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) m₁ m₂
  -- Helper: constructing a triple in `CategoricalPullback (pU.app ⟨T⟩) (τ.app ⟨T⟩)` from triples
  -- of `R` and `C` sharing the `a0` component.
  have h_obj_eq : ∀ {T : Scheme.{u}ᵒᵖ} {P : SchemePresheaf.{u}}
      {x y : (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨T⟩},
      Pseudofunctor.ofPresheaf.objEquiv (P := P) T x =
        Pseudofunctor.ofPresheaf.objEquiv (P := P) T y → x = y := by
    intro T P x y h
    rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
    exact congrArg (fun z => ULift.up (Discrete.mk z)) h
  -- Composing two categorical pullback triples sharing their first factor.
  let compIso : ∀ {T : Scheme.{u}ᵒᵖ}
      (er : CategoricalPullback (a0.app ⟨T⟩).toFunctor (pU.app ⟨T⟩).toFunctor)
      (ec : CategoricalPullback (a0.app ⟨T⟩).toFunctor (τ.app ⟨T⟩).toFunctor)
      (_ : er.fst = ec.fst),
      (pU.app ⟨T⟩).toFunctor.obj er.snd ≅ (τ.app ⟨T⟩).toFunctor.obj ec.snd :=
    fun er ec h => er.iso.symm ≪≫ eqToIso (congrArg _ h) ≪≫ ec.iso
  let f_all_app : ∀ (T : Scheme.{u}ᵒᵖ),
      (pullback R.toSource C.toSource).obj T → H_all.obj T := fun T w =>
    let r := (pullback.fst R.toSource C.toSource).app T w
    let c := (pullback.snd R.toSource C.toSource).app T w
    let er := (R.equiv T).obj (show ULift.{u + 1} (Discrete (R.space.obj T)) from ⟨⟨r⟩⟩)
    let ec := (C.equiv T).obj (show ULift.{u + 1} (Discrete (C.space.obj T)) from ⟨⟨c⟩⟩)
    have hcond : R.toSource.app T r = C.toSource.app T c :=
      congrArg (fun φ => φ.app T w) (pullback.condition (f := R.toSource) (g := C.toSource))
    have hfst : er.fst = ec.fst := h_obj_eq hcond
    ⟨er.snd.down, ec.snd.down, compIso er ec hfst⟩
  have hcomp_map : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T')
      (er : CategoricalPullback (a0.app ⟨T⟩).toFunctor (pU.app ⟨T⟩).toFunctor)
      (ec : CategoricalPullback (a0.app ⟨T⟩).toFunctor (τ.app ⟨T⟩).toFunctor)
      (hfst : er.fst = ec.fst),
      compIso ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 pU u).obj er)
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 τ u).obj ec)
              (by
                show ((schemeStack U').toSchPseudofunctor.map u.toLoc).toFunctor.obj er.fst =
                     ((schemeStack U').toSchPseudofunctor.map u.toLoc).toFunctor.obj ec.fst
                exact congrArg _ hfst) =
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pU τ u).obj
        ⟨er.snd, ec.snd, compIso er ec hfst⟩).iso := by
    intro T T' u er ec hfst
    have haux : ∀ {x y : (schemeStack U').toSchPseudofunctor.obj ⟨T⟩} (h : x = y)
        (α₁ : (a0.app ⟨T⟩).toFunctor.obj x ≅ (pU.app ⟨T⟩).toFunctor.obj er.snd)
        (α₂ : (a0.app ⟨T⟩).toFunctor.obj y ≅ (τ.app ⟨T⟩).toFunctor.obj ec.snd),
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 pU u ⟨x, er.snd, α₁⟩).inv ≫
          eqToHom (congrArg (fun z => (a0.app ⟨T'⟩).toFunctor.obj
            (((schemeStack U').toSchPseudofunctor.map u.toLoc).toFunctor.obj z)) h) ≫
          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} a0 τ u ⟨y, ec.snd, α₂⟩).hom =
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} pU τ u
          ⟨er.snd, ec.snd, α₁.symm ≪≫ eqToIso (congrArg (a0.app ⟨T⟩).toFunctor.obj h) ≪≫ α₂⟩).hom := by
      intro x y h α₁ α₂
      subst h
      simp only [eqToHom_refl, eqToIso_refl, Category.id_comp]
      rw [Iso.inv_comp_eq]
      rw [TauCeti.Stack.twoFiberProduct.mapIso_hom, TauCeti.Stack.twoFiberProduct.mapIso_hom,
        TauCeti.Stack.twoFiberProduct.mapIso_hom]
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, Category.assoc,
        Functor.map_comp]
      have hpu : (pU.naturality u.toLoc).inv.toNatTrans.app er.snd ≫
          (pU.naturality u.toLoc).hom.toNatTrans.app er.snd = 𝟙 _ :=
        congrArg (fun φ => φ.toNatTrans.app er.snd) (pU.naturality u.toLoc).inv_hom_id
      rw [← Category.assoc ((pU.naturality u.toLoc).inv.toNatTrans.app er.snd), hpu, Category.id_comp,
        ← (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map_comp_assoc, α₁.hom_inv_id,
        (𝒳.X.toSchPseudofunctor.map u.toLoc).toFunctor.map_id, Category.id_comp, Category.id_comp]
    ext
    exact haux hfst er.iso ec.iso
  let f_all : pullback R.toSource C.toSource ⟶ H_all :=
    { app T := TypeCat.ofHom (f_all_app T)
      naturality {T T'} u := by
        ext w
        let r := (pullback.fst R.toSource C.toSource).app T w
        let c := (pullback.snd R.toSource C.toSource).app T w
        let er := (R.equiv T).obj (show ULift.{u + 1} (Discrete (R.space.obj T)) from ⟨⟨r⟩⟩)
        let ec := (C.equiv T).obj (show ULift.{u + 1} (Discrete (C.space.obj T)) from ⟨⟨c⟩⟩)
        have hcond : R.toSource.app T r = C.toSource.app T c :=
          congrArg (fun φ => φ.app T w) (pullback.condition (f := R.toSource) (g := C.toSource))
        have hfst : er.fst = ec.fst := h_obj_eq hcond
        have hr_nat : (R.equiv T').obj (show ULift.{u + 1} (Discrete (R.space.obj T')) from
            ⟨⟨R.space.map u r⟩⟩) =
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 pU u).obj er :=
          categoricalPullbackULift_eq_of_hom ((R.naturality u).hom.app ⟨⟨r⟩⟩)
        have hc_nat : (C.equiv T').obj (show ULift.{u + 1} (Discrete (C.space.obj T')) from
            ⟨⟨C.space.map u c⟩⟩) =
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 τ u).obj ec :=
          categoricalPullbackULift_eq_of_hom ((C.naturality u).hom.app ⟨⟨c⟩⟩)
        have hr_fst : (pullback.fst R.toSource C.toSource).app T'
            ((pullback R.toSource C.toSource).map u w) = R.space.map u r :=
          NatTrans.naturality_apply (pullback.fst R.toSource C.toSource) u w
        have hc_snd : (pullback.snd R.toSource C.toSource).app T'
            ((pullback R.toSource C.toSource).map u w) = C.space.map u c :=
          NatTrans.naturality_apply (pullback.snd R.toSource C.toSource) u w
        have h1 : f_all_app T' ((pullback R.toSource C.toSource).map u w) =
            (fun d : CategoricalPullback (pU.app ⟨T'⟩).toFunctor (τ.app ⟨T'⟩).toFunctor =>
              (⟨d.fst.down, d.snd.down, d.iso⟩ : H_all.obj T'))
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pU τ u).obj
                ⟨er.snd, ec.snd, compIso er ec hfst⟩) := by
          dsimp only [f_all_app]
          have he : ∀ (d₁ : CategoricalPullback (a0.app ⟨T'⟩).toFunctor (pU.app ⟨T'⟩).toFunctor)
              (d₂ : CategoricalPullback (a0.app ⟨T'⟩).toFunctor (τ.app ⟨T'⟩).toFunctor)
              (hr' : d₁ = (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 pU u).obj er)
              (hc' : d₂ = (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 τ u).obj ec)
              (hh : d₁.fst = d₂.fst),
              (⟨d₁.snd.down, d₂.snd.down, compIso d₁ d₂ hh⟩ : H_all.obj T') =
              (fun d : CategoricalPullback (pU.app ⟨T'⟩).toFunctor (τ.app ⟨T'⟩).toFunctor =>
                (⟨d.fst.down, d.snd.down, d.iso⟩ : H_all.obj T'))
                ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pU τ u).obj
                  ⟨er.snd, ec.snd, compIso er ec hfst⟩) := by
            intro d₁ d₂ hr' hc' hh
            subst hr'; subst hc'
            congr 1
            exact hcomp_map u er ec hfst
          exact he _ _ (by rw [hr_fst]; exact hr_nat) (by rw [hc_snd]; exact hc_nat)
            (h_obj_eq (congrArg (fun φ => φ.app T' ((pullback R.toSource C.toSource).map u w))
              (pullback.condition (f := R.toSource) (g := C.toSource))))
        exact h1 }
  have hf_base : f_all ≫ qH = pullback.snd R.toSource C.toSource ≫ C.toBase := by
    ext T w
    rfl
  let f : (StacksBridge.spaceRestriction B U.left.obj U.left.property
      (pullback R.toSource C.toSource)
      (pullback.snd R.toSource C.toSource ≫ C.toBase)).toFunctor ⟶ H :=
    StacksBridge.spaceRestrictionMap f_all hf_base
  refine ⟨H, f, b, ?_, ?_, ?_⟩
  -- 1. The square is cartesian.
  · have hcomm :
        StacksBridge.spaceRestrictionMap
            (q := pullback.snd R.toSource C.toSource ≫ C.toBase) (q' := C.toBase)
            (pullback.snd R.toSource C.toSource) rfl ≫
          Stacks.AlgebraicGeometry.Space.toYonedaId B U.left.obj U.left.property
            (StacksBridge.spaceRestriction B U.left.obj U.left.property C.space
              C.toBase).toFunctor =
        f ≫ b := by
      ext X w
      exact Over.OverMorphism.ext rfl
    refine ⟨⟨hcomm⟩, ⟨evaluationJointlyReflectsLimits _ fun ⟨V⟩ => ?_⟩⟩
    refine (isLimitMapConePullbackConeEquiv ((evaluation _ _).obj (op V)) hcomm).symm ?_
    refine (PullbackCone.isLimitEquivBijective _).2 ?_
    let E_V := (StacksBridge.spaceRestriction B U.left.obj U.left.property
      (pullback R.toSource C.toSource) (pullback.snd R.toSource C.toSource ≫ C.toBase)).toFunctor.obj (op V)
    let F_V := (StacksBridge.spaceRestriction B U.left.obj U.left.property C.space C.toBase).toFunctor.obj (op V)
    let H_V := H.obj (op V)
    have hpb_V := (PullbackCone.isLimitEquivBijective _).1
      ((isLimitMapConePullbackConeEquiv ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op V.left.obj))
        (pullback.condition (f := R.toSource) (g := C.toSource)))
        (isLimitOfPreserves ((evaluation Scheme.{u}ᵒᵖ (Type u)).obj (op V.left.obj))
          (pullbackIsPullback R.toSource C.toSource)))
    -- Helper: two objects of `R.equiv` with the same `fst`, `snd`, `iso` come from the same point of `R`.
    have hR_eq : ∀ {r₁ r₂ : R.space.obj (op V.left.obj)},
        (R.equiv (op V.left.obj)).obj ⟨⟨r₁⟩⟩ = (R.equiv (op V.left.obj)).obj ⟨⟨r₂⟩⟩ → r₁ = r₂ := by
      intro r₁ r₂ heq
      have := R.isEquivalence (op V.left.obj)
      exact Discrete.eq_of_hom ((R.equiv (op V.left.obj)).preimage (eqToHom heq))
    refine ⟨?_, ?_⟩
    · -- Injective
      intro w₁ w₂ heq
      have hfst_eq : (StacksBridge.spaceRestrictionMap
          (q := pullback.snd R.toSource C.toSource ≫ C.toBase) (q' := C.toBase)
          (pullback.snd R.toSource C.toSource) rfl).app (op V) w₁ =
        (StacksBridge.spaceRestrictionMap
          (q := pullback.snd R.toSource C.toSource ≫ C.toBase) (q' := C.toBase)
          (pullback.snd R.toSource C.toSource) rfl).app (op V) w₂ :=
        congrArg (fun p => p.1.1) heq
      have hsnd_eq : f.app (op V) w₁ = f.app (op V) w₂ :=
        congrArg (fun p => p.1.2) heq
      have hc_eq : (pullback.snd R.toSource C.toSource).app (op V.left.obj) w₁.1 =
          (pullback.snd R.toSource C.toSource).app (op V.left.obj) w₂.1 := by
        have h := congrArg Subtype.val hfst_eq
        rwa [StacksBridge.spaceRestrictionMap_app, StacksBridge.spaceRestrictionMap_app] at h
      have hf_eq : f_all_app (op V.left.obj) w₁.1 = f_all_app (op V.left.obj) w₂.1 := by
        have h := congrArg Subtype.val hsnd_eq
        rwa [StacksBridge.spaceRestrictionMap_app, StacksBridge.spaceRestrictionMap_app] at h
      let r₁ := (pullback.fst R.toSource C.toSource).app (op V.left.obj) w₁.1
      let r₂ := (pullback.fst R.toSource C.toSource).app (op V.left.obj) w₂.1
      let c := (pullback.snd R.toSource C.toSource).app (op V.left.obj) w₁.1
      let er₁ := (R.equiv (op V.left.obj)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op V.left.obj))) from ⟨⟨r₁⟩⟩)
      let er₂ := (R.equiv (op V.left.obj)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op V.left.obj))) from ⟨⟨r₂⟩⟩)
      let ec := (C.equiv (op V.left.obj)).obj (show ULift.{u + 1} (Discrete (C.space.obj (op V.left.obj))) from ⟨⟨c⟩⟩)
      have hcond₁ : R.toSource.app (op V.left.obj) r₁ = C.toSource.app (op V.left.obj) c :=
        congrArg (fun φ => φ.app (op V.left.obj) w₁.1) (pullback.condition (f := R.toSource) (g := C.toSource))
      have hcond₂ : R.toSource.app (op V.left.obj) r₂ = C.toSource.app (op V.left.obj) c := by
        have := congrArg (fun φ => φ.app (op V.left.obj) w₂.1) (pullback.condition (f := R.toSource) (g := C.toSource))
        change R.toSource.app (op V.left.obj) r₂ =
          C.toSource.app (op V.left.obj) ((pullback.snd R.toSource C.toSource).app (op V.left.obj) w₂.1) at this
        rw [← hc_eq] at this
        exact this
      have hfst₁ : er₁.fst = ec.fst := h_obj_eq hcond₁
      have hfst₂ : er₂.fst = ec.fst := h_obj_eq hcond₂
      have her_eq : er₁ = er₂ := by
        have hcomp_eq : (⟨er₁.snd.down, ec.snd.down, compIso er₁ ec hfst₁⟩ : H_all.obj (op V.left.obj)) =
            ⟨er₂.snd.down, ec.snd.down, compIso er₂ ec hfst₂⟩ := by
          dsimp only [f_all_app] at hf_eq
          refine hf_eq.trans ?_
          have hrew : ∀ (c₁ c₂ : C.space.obj (op V.left.obj)) (hc : c₁ = c₂)
              (h2 : er₂.fst = ((C.equiv (op V.left.obj)).obj ⟨⟨c₂⟩⟩).fst)
              (h1 : er₂.fst = ((C.equiv (op V.left.obj)).obj ⟨⟨c₁⟩⟩).fst),
              (⟨er₂.snd.down, ((C.equiv (op V.left.obj)).obj ⟨⟨c₂⟩⟩).snd.down,
                compIso er₂ ((C.equiv (op V.left.obj)).obj ⟨⟨c₂⟩⟩) h2⟩ : H_all.obj (op V.left.obj)) =
              ⟨er₂.snd.down, ((C.equiv (op V.left.obj)).obj ⟨⟨c₁⟩⟩).snd.down,
                compIso er₂ ((C.equiv (op V.left.obj)).obj ⟨⟨c₁⟩⟩) h1⟩ := by
            intro c₁ c₂ hc h2 h1
            subst hc
            rfl
          exact hrew _ _ hc_eq (by rw [← hc_eq]; exact hfst₂) hfst₂
        have hsnd_r : er₁.snd = er₂.snd := by
          have := congrArg (fun p : H_all.obj (op V.left.obj) => p.fst) hcomp_eq
          change er₁.snd.down = er₂.snd.down at this
          exact congrArg ULift.up this
        have hfst_r : er₁.fst = er₂.fst := hfst₁.trans hfst₂.symm
        have h_iso_eq : ∀ {d₁ d₂ : CategoricalPullback (a0.app ⟨op V.left.obj⟩).toFunctor
              (pU.app ⟨op V.left.obj⟩).toFunctor}
            (hd1 : d₁.fst = ec.fst) (hd2 : d₂.fst = ec.fst)
            (hf : d₁.fst = d₂.fst) (hs : d₁.snd = d₂.snd)
            (_ : (⟨d₁.snd.down, ec.snd.down, compIso d₁ ec hd1⟩ : H_all.obj (op V.left.obj)) =
                 ⟨d₂.snd.down, ec.snd.down, compIso d₂ ec hd2⟩),
            d₁ = d₂ := by
          rintro ⟨f₁, s₁, e₁⟩ ⟨f₂, s₂, e₂⟩ hd1 hd2 hf hs h
          subst hf; subst hs
          have h_inj : ∀ {s : ULift.{u + 1} (Discrete (V.left.obj ⟶ Ua))}
              {t : ULift.{u + 1} (Discrete (V.left.obj ⟶ U.left.obj))}
              {α β : (pU.app ⟨op V.left.obj⟩).toFunctor.obj s ≅
                (τ.app ⟨op V.left.obj⟩).toFunctor.obj t},
              (⟨s.down, t.down, α⟩ : H_all.obj (op V.left.obj)) = ⟨s.down, t.down, β⟩ → α = β := by
            intro s t α β hh; injection hh
          have hiso := h_inj h
          have hinv : e₁.inv = e₂.inv := by
            have := congrArg Iso.hom hiso
            simp only [compIso, Iso.trans_hom, Iso.symm_hom] at this
            exact (cancel_mono (eqToIso (congrArg (a0.app ⟨op V.left.obj⟩).toFunctor.obj hd1) ≪≫ ec.iso).hom).1 this
          have he12 : e₁ = e₂ := Iso.ext (by
            have h1 := congrArg (fun k => e₁.hom ≫ k ≫ e₂.hom) hinv
            rw [← Category.assoc e₁.hom e₁.inv e₂.hom, Iso.hom_inv_id, Category.id_comp,
              Iso.inv_hom_id, Category.comp_id] at h1
            exact h1.symm)
          cases he12
          rfl
        exact h_iso_eq hfst₁ hfst₂ hfst_r hsnd_r hcomp_eq
      have hr_eq : r₁ = r₂ := hR_eq her_eq
      exact Subtype.ext (hpb_V.1 (Subtype.ext (Prod.ext hr_eq hc_eq)))
    · -- Surjective
      rintro ⟨⟨⟨c, hc_mem⟩, ⟨h, hh_mem⟩⟩, _⟩
      let ec := (C.equiv (op V.left.obj)).obj (show ULift.{u + 1} (Discrete (C.space.obj (op V.left.obj))) from ⟨⟨c⟩⟩)
      have hc_base : C.toBase.app (op V.left.obj) c = B.inclusion.map V.hom :=
        (StacksBridge.mem_spaceRestriction_iff _ _ _ _ _ _ _).1 hc_mem
      have hh_base : qH.app (op V.left.obj) h = B.inclusion.map V.hom :=
        (StacksBridge.mem_spaceRestriction_iff _ _ _ _ _ _ _).1 hh_mem
      have hsnd_eq : ec.snd = ULift.up h.snd := h_obj_eq (hc_base.trans hh_base.symm)
      let pR : CategoricalPullback (a0.app ⟨op V.left.obj⟩).toFunctor (pU.app ⟨op V.left.obj⟩).toFunctor :=
        ⟨ec.fst, ULift.up h.fst,
          ec.iso ≪≫ eqToIso (congrArg (τ.app ⟨op V.left.obj⟩).toFunctor.obj hsnd_eq) ≪≫ h.iso.symm⟩
      have := R.isEquivalence (op V.left.obj)
      let r0 := (R.equiv (op V.left.obj)).objPreimage pR
      let ι := (R.equiv (op V.left.obj)).objObjPreimageIso pR
      let r : R.space.obj (op V.left.obj) := r0.down.as
      have hr_eq : (R.equiv (op V.left.obj)).obj ⟨⟨r⟩⟩ = pR := by
        have hr0 : (ULift.up (Discrete.mk r) : ULift.{u + 1} (Discrete (R.space.obj (op V.left.obj)))) = r0 := by
          rcases r0 with ⟨⟨x⟩⟩; rfl
        rw [hr0]
        exact categoricalPullbackULift_eq_of_hom ι.hom
      have hrc : R.toSource.app (op V.left.obj) r = C.toSource.app (op V.left.obj) c := by
        show Pseudofunctor.ofPresheaf.objEquiv (op V.left.obj) ((R.equiv (op V.left.obj)).obj ⟨⟨r⟩⟩).fst = _
        rw [hr_eq]
        rfl
      obtain ⟨w, hw⟩ := hpb_V.2 ⟨(r, c), hrc⟩
      have hwf : (pullback.fst R.toSource C.toSource).app (op V.left.obj) w = r :=
        congrArg (fun p => p.1.1) hw
      have hws : (pullback.snd R.toSource C.toSource).app (op V.left.obj) w = c :=
        congrArg (fun p => p.1.2) hw
      have hw_mem : w ∈ (StacksBridge.spaceRestriction B U.left.obj U.left.property
          (pullback R.toSource C.toSource)
          (pullback.snd R.toSource C.toSource ≫ C.toBase)).obj (op V) := by
        rw [StacksBridge.mem_spaceRestriction_iff]
        show C.toBase.app (op V.left.obj) ((pullback.snd R.toSource C.toSource).app (op V.left.obj) w) = _
        rw [hws]
        exact hc_base
      refine ⟨⟨w, hw_mem⟩, Subtype.ext (Prod.ext
        (Subtype.ext (by
          change ((StacksBridge.spaceRestrictionMap
              (q := pullback.snd R.toSource C.toSource ≫ C.toBase) (q' := C.toBase)
              (pullback.snd R.toSource C.toSource) rfl).app (op V) ⟨w, hw_mem⟩).1 = c
          rw [StacksBridge.spaceRestrictionMap_app]
          exact hws))
        (Subtype.ext ?_))⟩
      change (f.app (op V) ⟨w, hw_mem⟩).1 = h
      rw [StacksBridge.spaceRestrictionMap_app]
      change f_all_app (op V.left.obj) w = h
      dsimp only [f_all_app]
      have haux : ∀ (d₁ : CategoricalPullback (a0.app ⟨op V.left.obj⟩).toFunctor (pU.app ⟨op V.left.obj⟩).toFunctor)
          (d₂ : CategoricalPullback (a0.app ⟨op V.left.obj⟩).toFunctor (τ.app ⟨op V.left.obj⟩).toFunctor)
          (hr' : d₁ = pR)
          (hc' : d₂ = ec)
          (hh' : d₁.fst = d₂.fst),
          (⟨d₁.snd.down, d₂.snd.down, compIso d₁ d₂ hh'⟩ : H_all.obj (op V.left.obj)) = h := by
        intro d₁ d₂ hr' hc' hh'
        subst hr'; subst hc'
        have hsnd_d : ec.snd.down = h.snd := congrArg ULift.down hsnd_eq
        rcases h with ⟨hf, hs, he⟩
        cases hsnd_d
        have hcomp : compIso pR ec hh' = he := by
          ext
          simp only [compIso, pR, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
          have : (ec.iso ≪≫ eqToIso (congrArg (τ.app ⟨op V.left.obj⟩).toFunctor.obj hsnd_eq) ≪≫ he.symm).inv =
              he.hom ≫ eqToHom (congrArg (τ.app ⟨op V.left.obj⟩).toFunctor.obj hsnd_eq.symm) ≫ ec.iso.inv := by
            simp only [Iso.trans_inv, Iso.symm_inv, eqToIso.inv, Category.assoc]
          rw [this]
          simp only [Category.assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id,
            Category.comp_id]
          have h_id_r : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (f : X ⟶ Y) (hh : Y = Y),
              f ≫ eqToHom hh = f := fun f hh => by simp
          exact h_id_r he.hom _
        rw [hcomp]
      exact haux _ _ (by rw [hwf]; exact hr_eq) (by rw [hws])
        (h_obj_eq (by
          show R.toSource.app (op V.left.obj) ((pullback.fst R.toSource C.toSource).app (op V.left.obj) w) =
            C.toSource.app (op V.left.obj) ((pullback.snd R.toSource C.toSource).app (op V.left.obj) w)
          exact congrArg (fun φ => φ.app (op V.left.obj) w)
            (pullback.condition (f := R.toSource) (g := C.toSource))))
  -- 2. H is a sheaf for the big fppf topology on `U.left.obj`.
  · have hH_all : Presheaf.IsSheaf Scheme.fppfTopology H_all := by
      have eq_of_hom : ∀ {b₀ : Scheme.{u}ᵒᵖ}
          {c d : CategoricalPullback (pU.app ⟨b₀⟩).toFunctor (τ.app ⟨b₀⟩).toFunctor},
          (c ⟶ d) → c = d :=
        fun k => categoricalPullbackULift_eq_of_hom k
      let toP : ∀ {b₀ : Scheme.{u}ᵒᵖ}, H_all.obj b₀ →
          CategoricalPullback (pU.app ⟨b₀⟩).toFunctor (τ.app ⟨b₀⟩).toFunctor :=
        fun p => ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩
      let ofP : ∀ {b₀ : Scheme.{u}ᵒᵖ},
          CategoricalPullback (pU.app ⟨b₀⟩).toFunctor (τ.app ⟨b₀⟩).toFunctor → H_all.obj b₀ :=
        fun c => ⟨c.fst.down, c.snd.down, c.iso⟩
      have toP_ofP : ∀ {b₀ : Scheme.{u}ᵒᵖ}
          (c : CategoricalPullback (pU.app ⟨b₀⟩).toFunctor (τ.app ⟨b₀⟩).toFunctor),
          toP (ofP c) = c := fun c => by cases c; rfl
      have hmap : ∀ {b₀ b₁ : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁) (p : H_all.obj b₀),
          toP (H_all.map u p) =
            ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).map u.toLoc).toFunctor.obj (toP p) :=
        fun u p => toP_ofP _
      have : (schemeStack Ua).toSchPseudofunctor.IsStack Scheme.fppfTopology :=
        (schemeStack Ua).isStack
      have : 𝒳.X.toSchPseudofunctor.IsStack Scheme.fppfTopology := 𝒳.X.isStack
      have : (schemeStack U.left.obj).toSchPseudofunctor.IsStack Scheme.fppfTopology :=
        (schemeStack U.left.obj).isStack
      have : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).IsStack Scheme.fppfTopology :=
        twoFibreProduct_isStack.{u, u + 1} Scheme.fppfTopology pU τ
      rw [isSheaf_iff_isSheaf_of_type]
      intro V S_sieve hS_sieve x hx
      have hEq : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).toDescentData
          (fun g : S_sieve.arrows.category => g.obj.hom)).IsEquivalence :=
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).isStackFor' S_sieve hS_sieve).isEquivalence
      let D : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).DescentData
          (fun g : S_sieve.arrows.category => g.obj.hom) :=
        { obj i := toP (x i.obj.hom i.property)
          hom Y _ i₁ i₂ f₁ f₂ hf₁ hf₂ := eqToHom (by
            have hc : H_all.map f₁.op (x i₁.obj.hom i₁.property) =
                H_all.map f₂.op (x i₂.obj.hom i₂.property) :=
              hx f₁ f₂ i₁.property i₂.property (hf₁.trans hf₂.symm)
            exact (hmap f₁.op _).symm.trans ((congrArg toP hc).trans (hmap f₂.op _)))
          pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
            apply CategoricalPullback.hom_ext <;> exact hsub _ _
          hom_self := fun _ _ _ _ _ => by
            apply CategoricalPullback.hom_ext <;> exact hsub _ _
          hom_comp := fun _ _ _ _ _ _ _ _ _ _ _ => by
            apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
      let c := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).toDescentData
        (fun g : S_sieve.arrows.category => g.obj.hom)).objPreimage D
      let α := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).toDescentData
        (fun g : S_sieve.arrows.category => g.obj.hom)).objObjPreimageIso D
      refine ⟨ofP c, ?_, ?_⟩
      · intro W g hg
        have hk := α.hom.hom (S_sieve.arrows.categoryMk g hg)
        have heq : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).map g.op.toLoc).toFunctor.obj c =
            toP (x g hg) := eq_of_hom hk
        have h1 : toP (H_all.map g.op (ofP c)) = toP (x g hg) := by
          erw [hmap, toP_ofP]
          exact heq
        exact congrArg ofP h1
      · intro t' ht'
        let φ : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).toDescentData
            (fun g : S_sieve.arrows.category => g.obj.hom)).obj (toP t') ⟶
          ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).toDescentData
            (fun g : S_sieve.arrows.category => g.obj.hom)).obj c :=
          { hom i := eqToHom (by
              have h1 : H_all.map i.obj.hom.op t' = x i.obj.hom i.property :=
                ht' i.obj.hom i.property
              have h2 : ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).map i.obj.hom.op.toLoc).toFunctor.obj c =
                  toP (x i.obj.hom i.property) := eq_of_hom (α.hom.hom i)
              exact ((hmap i.obj.hom.op t').symm.trans (congrArg toP h1)).trans h2.symm)
            comm := fun _ _ _ _ _ _ _ _ => by
              apply CategoricalPullback.hom_ext <;> exact hsub _ _ }
        have hpre := ((TauCeti.Stack.twoFiberProduct.{u + 1, u} pU τ).toDescentData
          (fun g : S_sieve.arrows.category => g.obj.hom)).preimage φ
        exact congrArg ofP (eq_of_hom hpre)
    -- Restriction of an fppf sheaf on all schemes to `BigFppfOver B U.left.obj U.left.property`.
    have : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).IsContinuous
        (Stacks.AlgebraicGeometry.BigFppfOver.topology B U.left.obj U.left.property)
        Scheme.fppfTopology.{u} :=
      StacksBridge.bigFppfOver_toScheme_isContinuous_fppf B U.left.obj U.left.property
    have hF' := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).op_comp_isSheaf_of_isSheaf
      (Stacks.AlgebraicGeometry.BigFppfOver.topology B U.left.obj U.left.property) Scheme.fppfTopology.{u} H_all hH_all
    have hY := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).op_comp_isSheaf_of_isSheaf
      (Stacks.AlgebraicGeometry.BigFppfOver.topology B U.left.obj U.left.property) Scheme.fppfTopology.{u}
      (yoneda.obj U.left.obj) (Scheme.fppfTopology.{u}.yoneda.obj U.left.obj).property
    rw [isSheaf_iff_isSheaf_of_type] at hF' hY ⊢
    rw [Subfunctor.isSheaf_iff _ hF']
    intro X s hs
    rw [StacksBridge.mem_spaceRestriction_iff]
    refine (hY _ hs).isSeparatedFor.ext (fun Y g hg => ?_)
    have h1 := (StacksBridge.mem_spaceRestriction_iff B U.left.obj U.left.property H_all qH (op Y) _).1 hg
    have h2 := NatTrans.naturality_apply qH
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map g).op s
    have h3 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map g ≫
        qH.app _ s = B.inclusion.map Y.hom := h2.symm.trans h1
    change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map g ≫
        qH.app _ s =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map g ≫
        B.inclusion.map X.unop.hom
    rw [h3, ← Over.w g]
    rfl
  -- 3. Equivalence over the big fppf site of `U.left.obj`.
  · let e₁ := Stacks.CategoryTheory.TwoFibreProductOver.mapBaseFstEquivalenceOver
      (pT := Over.map U.hom)
      (p𝒜 := (StacksBridge.toCatFiberedInGroupoids B S₀ hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p)
      (pℬ := (StacksBridge.toCatFiberedInGroupoids B S₀ hSB 𝒳).val.p)
      (p𝒟 := StacksBridge.toBigFppfProj B S₀ hSB 𝒳)
      (G := y)
      (F := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver))
      (b := StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳)
      (StacksBridge.toCatFiberedInGroupoidsToObj_comp_proj B S₀ hSB 𝒳)
    let e₂ := Stacks.CategoryTheory.TwoFibreProductOver.mapFstIsoEquivalenceOver
      (pA := Over.map U.hom)
      (pX := (StacksBridge.toCatFiberedInGroupoids B S₀ hSB
        (schemeOverStack (Over.mk (Limits.terminal.from Ua)))).val.p)
      (pZ := StacksBridge.toBigFppfProj B S₀ hSB 𝒳)
      (G := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B S₀ hSB pOver) ⋙
          StacksBridge.toCatFiberedInGroupoidsToObj B S₀ hSB 𝒳)
      θ hθ
    let e₄ : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.presheafOfCategories
          ((pullback (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b) ⋙ typeToCat)).p
        (Stacks.CategoryTheory.presheafOfCategories (H ⋙ typeToCat)).p :=
      Stacks.CategoryTheory.PresheafOfCategories.equivalenceOverOfIso
        (asIso (pullback.snd (𝟙 (yoneda.obj (Over.mk (𝟙 (B.obj U.left.property))))) b))
    have he₃ : Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.presheafOfCategories (H ⋙ typeToCat)).p
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
          (StacksBridge.toBigFppfProj B S₀ hSB
            (schemeOverStack (Over.mk (Limits.terminal.from Ua))))
          (StacksBridge.toBigFppfProj B S₀ hSB 𝒳)
          (StacksBridge.mrPointFunctor B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ)
          (StacksBridge.toBigFppfFunctor B S₀ hSB pOver))) := by
      let 𝒳_src : StackOver S₀ := schemeOverStack (Over.mk (Limits.terminal.from Ua))
      let E_H := Stacks.CategoryTheory.presheafOfCategories (H ⋙ typeToCat)
      let pSrc := StacksBridge.toBigFppfProj B S₀ hSB 𝒳_src
      let pTgt := StacksBridge.toBigFppfProj B S₀ hSB 𝒳
      let F_p := StacksBridge.toBigFppfFunctor B S₀ hSB pOver
      let pt := StacksBridge.mrPointFunctor B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ
      let hPt_def : ∀ (e : E_H.obj), H_all.obj (op e.base.left.obj) := fun e => e.fiber.as.1
      have hPt_snd : ∀ (e : E_H.obj), (hPt_def e).snd.as = e.base.hom.hom := fun e => by
        have h := (StacksBridge.mem_spaceRestriction_iff _ _ _ _ _ _ _).1 e.fiber.as.2
        simpa [qH, hPt_def] using h
      have hPt_map : ∀ {e e' : E_H.obj} (g : e ⟶ e'),
          hPt_def e = H_all.map g.base.left.hom.op (hPt_def e') := fun g =>
        congrArg Subtype.val (Discrete.eq_of_hom g.fiber)
      have hStr : ∀ (e : E_H.obj),
          𝒳_src.str (show ULift.{u + 1} (Discrete (e.base.left.obj ⟶ Ua)) from ⟨(hPt_def e).fst⟩) =
            B.inclusion.map ((Over.map U.hom).obj e.base).hom := by
        intro e
        exact Limits.terminal.hom_ext _ _
      let K_H : E_H.obj ⥤ StacksBridge.ToBigFppfObj B S₀ hSB 𝒳_src :=
        { obj e := ⟨⟨(Over.map U.hom).obj e.base,
            (show ULift.{u + 1} (Discrete (e.base.left.obj ⟶ Ua)) from ⟨(hPt_def e).fst⟩)⟩, hStr e⟩
          map {e e'} g := ⟨(Over.map U.hom).map g.base,
            eqToHom (by
              have hm := congrArg (fun p : H_all.obj (op e.base.left.obj) => p.fst.as) (hPt_map g)
              have hobj : (⟨(hPt_def e).fst⟩ : ULift.{u + 1} (Discrete (e.base.left.obj ⟶ Ua))) =
                  ⟨⟨g.base.left.hom ≫ (hPt_def e').fst.as⟩⟩ :=
                congrArg (fun z => ULift.up (Discrete.mk z)) hm
              exact hobj.trans (by
                change (⟨⟨g.base.left.hom ≫ (hPt_def e').fst.as⟩⟩ :
                    ULift.{u + 1} (Discrete (e.base.left.obj ⟶ Ua))) = _
                exact congrArg (fun z => ULift.up (Discrete.mk z))
                  (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                    (P := yoneda.obj Ua) g.base.left.hom.op.toLoc ⟨(hPt_def e').fst⟩).symm))⟩
          map_id e := StacksBridge.ToBigFppfHom.ext
            (by
              rw [StacksBridge.toBigFppfObj_id_base]
              exact Over.OverMorphism.ext (ObjectProperty.hom_ext _ (congrArg (fun k => k.left.hom) (E_H.p.map_id e))))
            (hsub _ _)
          map_comp g₁ g₂ := StacksBridge.ToBigFppfHom.ext
            (by
              rw [StacksBridge.toBigFppfObj_comp_base]
              exact Over.OverMorphism.ext (ObjectProperty.hom_ext _ (congrArg (fun k => k.left.hom) (E_H.p.map_comp g₁ g₂))))
            (hsub _ _) }
      have hK_comp : K_H ⋙ pSrc = E_H.p ⋙ Over.map U.hom :=
        CategoryTheory.Functor.ext
          (fun e => StacksBridge.toBigFppfProj_obj B S₀ hSB 𝒳_src _)
          (fun e e' g => by
            simp only [Functor.comp_map, pSrc, StacksBridge.toBigFppfProj_map, K_H,
              eqToHom_refl, Category.id_comp, Category.comp_id]
            exact Over.OverMorphism.ext (ObjectProperty.hom_ext _ rfl))
      let θ_H_hom : ∀ (e : E_H.obj), F_p.obj (K_H.obj e) ⟶ pt.obj e.base := fun e =>
        let hsnd : (show ULift.{u + 1} (Discrete (e.base.left.obj ⟶ U.left.obj)) from ⟨(hPt_def e).snd⟩) =
            ⟨⟨e.base.hom.hom⟩⟩ := congrArg (fun z => ULift.up (Discrete.mk z)) (hPt_snd e)
        let o₁ : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳 :=
          { base := (Over.map U.hom).obj e.base
            fiber := (pU.app ⟨op e.base.left.obj⟩).toFunctor.obj ⟨(hPt_def e).fst⟩
            str_eq := (StackOver.Hom.str_app pOver e.base.left.obj ⟨(hPt_def e).fst⟩).trans (hStr e) }
        let o₂ : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳 :=
          { base := (Over.map U.hom).obj e.base
            fiber := (τ.app ⟨op e.base.left.obj⟩).toFunctor.obj ⟨⟨e.base.hom.hom⟩⟩
            str_eq := hτ e.base.left.obj e.base.hom.hom }
        have ho₁ : F_p.obj (K_H.obj e) = o₁ :=
          StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e)
        have ho₂ : o₂ = pt.obj e.base :=
          (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e.base).symm
        let mid : o₁ ⟶ o₂ :=
          { base := 𝟙 ((Over.map U.hom).obj e.base)
            fiber := (hPt_def e).iso.hom ≫
              eqToHom (congrArg (τ.app ⟨op e.base.left.obj⟩).toFunctor.obj hsnd) ≫
              (𝒳.X.toSchPseudofunctor.mapId ⟨op e.base.left.obj⟩).inv.toNatTrans.app _ }
        eqToHom ho₁ ≫ mid ≫ eqToHom ho₂
      have hθ_lift : ∀ (e : E_H.obj), pTgt.IsHomLift (𝟙 ((Over.map U.hom).obj e.base)) (θ_H_hom e) := by
        intro e
        have hdom : pTgt.obj (F_p.obj (K_H.obj e)) = (Over.map U.hom).obj e.base :=
          (StacksBridge.toBigFppfProj_obj B S₀ hSB 𝒳 _).trans
            (StacksBridge.toBigFppfFunctor_obj_base B S₀ hSB pOver (K_H.obj e))
        have hcod : pTgt.obj (pt.obj e.base) = (Over.map U.hom).obj e.base :=
          (StacksBridge.toBigFppfProj_obj B S₀ hSB 𝒳 _).trans
            (congrArg (·.base) (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e.base))
        refine IsHomLift.of_fac' _ _ _ hdom hcod ?_
        have h_eqToHom_base : ∀ {x y : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳} (h : x = y),
            (eqToHom h : x ⟶ y).base = eqToHom (congrArg (·.base) h) := by
          intro x y h; subst h; exact StacksBridge.toBigFppfObj_id_base B S₀ hSB x
        dsimp only [pTgt, θ_H_hom]
        rw [StacksBridge.toBigFppfProj_map, StacksBridge.toBigFppfObj_comp_base,
          StacksBridge.toBigFppfObj_comp_base, h_eqToHom_base, h_eqToHom_base]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
      have hθ_isIso : ∀ (e : E_H.obj), IsIso (θ_H_hom e) := fun e => by
        have := hθ_lift e
        have hp₀ := StacksBridge.toBigFppfProj_isFiberedInGroupoids B S₀ hSB 𝒳
        have := hp₀.isStronglyCartesian_homLift (𝟙 ((Over.map U.hom).obj e.base)) (θ_H_hom e)
        exact Functor.IsStronglyCartesian.isIso_of_base_isIso pTgt
          (𝟙 ((Over.map U.hom).obj e.base)) (θ_H_hom e)
      have h_nat_iff : ∀ {e e' : E_H.obj} (a : e.base ⟶ e'.base) (m : K_H.obj e ⟶ K_H.obj e')
          (hm_base : m.base.left.hom = a.left.hom)
          (hfst : (hPt_def e).fst.as = a.left.hom ≫ (hPt_def e').fst.as),
          (F_p.map m ≫ θ_H_hom e' = θ_H_hom e ≫ pt.map a) ↔
          (hPt_def e).iso.hom =
            eqToHom (congrArg (pU.app ⟨op e.base.left.obj⟩).toFunctor.obj
              (congrArg (fun z => ULift.up (Discrete.mk z)) (hfst.trans
                (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                  (P := yoneda.obj Ua) a.left.hom.op.toLoc ⟨(hPt_def e').fst⟩).symm))) ≫
            (H_all.map a.left.hom.op (hPt_def e')).iso.hom ≫
            eqToHom (congrArg (τ.app ⟨op e.base.left.obj⟩).toFunctor.obj
              (congrArg (fun z => ULift.up (Discrete.mk z))
                ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                  (P := yoneda.obj U.left.obj) a.left.hom.op.toLoc ⟨(hPt_def e').snd⟩).trans
                  ((congrArg (a.left.hom ≫ ·) (hPt_snd e')).trans
                    ((congrArg (fun k => k.hom) (Over.w a)).trans (hPt_snd e).symm))))) := by
        intro e e' a m hm_base hfst
        let F := 𝒳.X.toSchPseudofunctor
        let f := a.left.hom
        let W := e.base.left.obj
        let W' := e'.base.left.obj
        have h_eq_of_heq : ∀ {a₁ a₂ b₁ b₂ : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳}
            (ha : a₁ = a₂) (hb : b₁ = b₂) (u : a₁ ⟶ b₁) (v : a₂ ⟶ b₂),
            u.base = eqToHom (congrArg (·.base) ha) ≫ v.base ≫ eqToHom (congrArg (·.base) hb.symm) →
            HEq u.fiber v.fiber →
            u = eqToHom ha ≫ v ≫ eqToHom hb.symm := by
          intro a₁ a₂ b₁ b₂ ha hb u v hbase hfib
          subst ha; subst hb
          simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hbase ⊢
          have h_ext : ∀ {a₀ b₀ : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳}
              (u₁ u₂ : StacksBridge.ToBigFppfHom a₀ b₀),
              u₁.base = u₂.base → HEq u₁.fiber u₂.fiber → u₁ = u₂ := by
            intro a₀ b₀ u₁ u₂ hb' hf'
            cases u₁; cases u₂; dsimp at hb' hf'
            cases hb'; cases hf'; rfl
          exact h_ext u v hbase hfib
        have hsw : e.base.hom.hom = f ≫ e'.base.hom.hom := by
          rw [← Over.w a]; rfl
        have h_iff := coverSquare_mid_comm_iff pU τ f (hPt_def e) (hPt_def e')
          e.base.hom.hom e'.base.hom.hom (hPt_snd e) (hPt_snd e') hsw hfst
        let o₁ : ∀ (z : E_H.obj), StacksBridge.ToBigFppfObj B S₀ hSB 𝒳 := fun z =>
          { base := (Over.map U.hom).obj z.base
            fiber := (pU.app ⟨op z.base.left.obj⟩).toFunctor.obj ⟨(hPt_def z).fst⟩
            str_eq := (StackOver.Hom.str_app pOver z.base.left.obj ⟨(hPt_def z).fst⟩).trans (hStr z) }
        let o₂ : ∀ (z : E_H.obj), StacksBridge.ToBigFppfObj B S₀ hSB 𝒳 := fun z =>
          { base := (Over.map U.hom).obj z.base
            fiber := (τ.app ⟨op z.base.left.obj⟩).toFunctor.obj ⟨⟨z.base.hom.hom⟩⟩
            str_eq := hτ z.base.left.obj z.base.hom.hom }
        let mid : ∀ (z : E_H.obj), o₁ z ⟶ o₂ z := fun z =>
          { base := 𝟙 ((Over.map U.hom).obj z.base)
            fiber := (hPt_def z).iso.hom ≫
              eqToHom (congrArg (τ.app ⟨op z.base.left.obj⟩).toFunctor.obj
                (congrArg (fun w => ULift.up (Discrete.mk w)) (hPt_snd z))) ≫
              (F.mapId ⟨op z.base.left.obj⟩).inv.toNatTrans.app _ }
        let fp_mid : o₁ e ⟶ o₁ e' :=
          { base := (Over.map U.hom).map a
            fiber := (pU.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                (hfst.trans (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                  (P := yoneda.obj Ua) f.op.toLoc ⟨(hPt_def e').fst⟩).symm))) ≫
              (Cat.Hom.toNatIso (pU.naturality f.op.toLoc)).hom.app ⟨(hPt_def e').fst⟩ }
        let pt_mid : o₂ e ⟶ o₂ e' :=
          { base := (Over.map U.hom).map a
            fiber := (τ.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                (hsw.trans (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                  (P := yoneda.obj U.left.obj) f.op.toLoc ⟨⟨e'.base.hom.hom⟩⟩).symm))) ≫
              (Cat.Hom.toNatIso (τ.naturality f.op.toLoc)).hom.app ⟨⟨e'.base.hom.hom⟩⟩ }
        have hm_base_eq : m.base = (Over.map U.hom).map a :=
          Over.OverMorphism.ext (ObjectProperty.hom_ext _ hm_base)
        have h_fp_eq : F_p.map m =
            eqToHom (StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e)) ≫
              fp_mid ≫
              eqToHom (StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e')).symm := by
          refine h_eq_of_heq
            (StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e))
            (StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e'))
            (F_p.map m) fp_mid ?_ ?_
          · rw [StacksBridge.toBigFppfFunctor_map_base, hm_base_eq]
          · refine (StacksBridge.toBigFppfFunctor_map_fiber B S₀ hSB pOver m).trans ?_
            have h_aux : ∀ {u : K_H.obj e ⟶ K_H.obj e'} (hb : u.base.left.hom = f),
                HEq ((pU.app ⟨op W⟩).toFunctor.map u.fiber ≫
                  (Cat.Hom.toNatIso (pU.naturality u.base.left.hom.op.toLoc)).hom.app (K_H.obj e').fiber)
                  fp_mid.fiber := by
              intro u hb
              have h_sub : u.fiber = eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  ((hfst.trans (congrArg (· ≫ _) hb.symm)).trans
                    (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                      (P := yoneda.obj Ua) u.base.left.hom.op.toLoc ⟨(hPt_def e').fst⟩).symm)) :=
                hsub _ _
              have h_sub' : ∀ (b₁ b₂ : W ⟶ W') (hbb : b₁ = b₂)
                  (h1 : (ULift.up (hPt_def e).fst : ULift.{u + 1} (Discrete (W ⟶ Ua))) =
                    ((Pseudofunctor.ofPresheaf (yoneda.obj Ua)).map b₁.op.toLoc).toFunctor.obj ⟨(hPt_def e').fst⟩)
                  (h2 : (ULift.up (hPt_def e).fst : ULift.{u + 1} (Discrete (W ⟶ Ua))) =
                    ((Pseudofunctor.ofPresheaf (yoneda.obj Ua)).map b₂.op.toLoc).toFunctor.obj ⟨(hPt_def e').fst⟩),
                  HEq ((pU.app ⟨op W⟩).toFunctor.map (eqToHom h1) ≫
                      (Cat.Hom.toNatIso (pU.naturality b₁.op.toLoc)).hom.app ⟨(hPt_def e').fst⟩)
                    ((pU.app ⟨op W⟩).toFunctor.map (eqToHom h2) ≫
                      (Cat.Hom.toNatIso (pU.naturality b₂.op.toLoc)).hom.app ⟨(hPt_def e').fst⟩) := by
                intro b₁ b₂ hbb h1 h2; subst hbb; exact HEq.rfl
              rw [h_sub]
              exact h_sub' u.base.left.hom f hb _ _
            exact h_aux hm_base
        have h_pt_eq : pt.map a =
            eqToHom (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e.base) ≫
              pt_mid ≫
              eqToHom (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e'.base).symm := by
          refine h_eq_of_heq
            (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e.base)
            (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e'.base)
            (pt.map a) pt_mid ?_ ?_
          · have h0 := Functor.congr_hom
              (StacksBridge.mrPointFunctor_comp_proj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ) a
            rw [Functor.comp_map, StacksBridge.toBigFppfProj_map] at h0
            have h_conj : ∀ {A₁ A₂ C₁ C₂ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hSB}
                {h₁ : C₁ = A₁} {h₂ : A₂ = C₂} {u : A₁ ⟶ A₂} {k : C₁ ⟶ C₂},
                eqToHom h₁ ≫ u ≫ eqToHom h₂ = k →
                u = eqToHom h₁.symm ≫ k ≫ eqToHom h₂.symm := by
              intro _ _ _ _ h₁ h₂ u k hh; subst h₁; subst h₂; simpa using hh
            rw [h_conj h0]
            simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id]
            exact Over.OverMorphism.ext (ObjectProperty.hom_ext _ (by
              have h_l : ∀ {x y : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hSB} (h : x = y),
                  (eqToHom h : x ⟶ y).left.hom = eqToHom (congrArg (fun z => z.left.obj) h) := by
                intro x y h; subst h; rfl
              change _ ≫ (Over.Hom.left a).hom ≫ _ = _ ≫ (Over.Hom.left a).hom ≫ _
              simp [h_l]))
          · refine (StacksBridge.mrPointFunctor_map_fiber_heq B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ a).trans ?_
            obtain ⟨hobj₁, hbase_mr, hobj₂⟩ := StacksBridge.mrSiteToSchemeStack_map B U.left.property a
            have h_mr_eq : ∀ {x₁ x₂ : Pseudofunctor.CoGrothendieck (schemeStack U.left.obj).toSchPseudofunctor}
                (hx₁ : x₁ = ⟨W, show ULift.{u + 1} (Discrete (W ⟶ U.left.obj)) from ⟨⟨e.base.hom.hom⟩⟩⟩)
                (hx₂ : x₂ = ⟨W', show ULift.{u + 1} (Discrete (W' ⟶ U.left.obj)) from ⟨⟨e'.base.hom.hom⟩⟩⟩)
                (u : x₁ ⟶ x₂) (hb : HEq u.base f),
                HEq ((Pseudofunctor.CoGrothendieck.map τ).map u).fiber pt_mid.fiber := by
              intro x₁ x₂ hx₁ hx₂ u hb
              subst hx₁; subst hx₂
              have hb' : u.base = f := eq_of_heq hb
              have hu : u = ⟨f, eqToHom (congrArg (fun z => ULift.up (Discrete.mk z))
                  (hsw.trans (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                    (P := yoneda.obj U.left.obj) f.op.toLoc ⟨⟨e'.base.hom.hom⟩⟩).symm))⟩ :=
                Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb' (hsub _ _)
              subst hu; exact HEq.rfl
            exact h_mr_eq hobj₁ hobj₂ _ hbase_mr
        have h_base_mid : (fp_mid ≫ mid e').base = (mid e ≫ pt_mid).base := by
          rw [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfObj_comp_base]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        have h_mid_iff : (fp_mid ≫ mid e' = mid e ≫ pt_mid) ↔ _ :=
          ⟨fun h => by
            have h_fib_eq : ∀ {a₀ b₀ : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳} {u v : a₀ ⟶ b₀}
                (hb : u.base = v.base), u = v → u.fiber = v.fiber ≫ eqToHom (by rw [hb]) := by
              intro a₀ b₀ u v hb huv; subst huv; simp
            have hf := h_fib_eq h_base_mid h
            rw [StacksBridge.toBigFppfObj_comp_fiber, StacksBridge.toBigFppfObj_comp_fiber] at hf
            have h_eq_l : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C}
                (u v : X ⟶ Y) (hh : Y = Y), u = v ≫ eqToHom hh → u = v := by
              intro _ _ _ _ u v hh huv; exact huv.trans (by simp)
            exact h_iff.1 (h_eq_l _ _ _ hf),
           fun h => StacksBridge.ToBigFppfHom.ext h_base_mid (by
            rw [StacksBridge.toBigFppfObj_comp_fiber, StacksBridge.toBigFppfObj_comp_fiber]
            have h_eq_r : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C}
                (u v : X ⟶ Y) (hh : Y = Y), u = v → u = v ≫ eqToHom hh := by
              intro _ _ _ _ u v hh huv; exact huv.trans (by simp)
            exact h_eq_r _ _ _ (h_iff.2 h))⟩
        have h_conj_iff : (F_p.map m ≫ θ_H_hom e' = θ_H_hom e ≫ pt.map a) ↔
            (fp_mid ≫ mid e' = mid e ≫ pt_mid) := by
          change F_p.map m ≫ (eqToHom (StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e')) ≫
              mid e' ≫ eqToHom (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e'.base).symm) =
            (eqToHom (StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e)) ≫
              mid e ≫ eqToHom (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e.base).symm) ≫
              pt.map a ↔ _
          rw [h_fp_eq, h_pt_eq]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          constructor
          · intro h
            have h2 := congrArg (fun k =>
              eqToHom (StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e)).symm ≫ k ≫
              eqToHom (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ e'.base)) h
            simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id] using h2
          · intro h
            rw [← Category.assoc fp_mid, h, Category.assoc]
        exact h_conj_iff.trans h_mid_iff
      have hθ_nat : ∀ {e e' : E_H.obj} (g : e ⟶ e'),
          F_p.map (K_H.map g) ≫ θ_H_hom e' = θ_H_hom e ≫ pt.map g.base := by
        intro e e' g
        have hpm := hPt_map g
        have hfst : (hPt_def e).fst.as = g.base.left.hom ≫ (hPt_def e').fst.as :=
          congrArg (fun p : H_all.obj (op e.base.left.obj) => p.fst.as) hpm
        refine (h_nat_iff g.base (K_H.map g) rfl hfst).2 ?_
        have h_aux : ∀ {a b : H_all.obj (op e.base.left.obj)} (h : a = b),
            a.iso.hom =
              eqToHom (congrArg (fun p : H_all.obj (op e.base.left.obj) =>
                (pU.app ⟨op e.base.left.obj⟩).toFunctor.obj ⟨p.fst⟩) h) ≫
              b.iso.hom ≫
              eqToHom (congrArg (fun p : H_all.obj (op e.base.left.obj) =>
                (τ.app ⟨op e.base.left.obj⟩).toFunctor.obj ⟨p.snd⟩) h.symm) := by
          intro a b h; subst h; simp
        exact h_aux hpm
      let T_H : E_H.p ⋙ pt ≅ K_H ⋙ F_p :=
        NatIso.ofComponents (fun e => (@asIso _ _ _ _ (θ_H_hom e) (hθ_isIso e)).symm)
          (fun {e e'} g => by
            letI : IsIso (θ_H_hom e) := hθ_isIso e
            letI : IsIso (θ_H_hom e') := hθ_isIso e'
            dsimp only [Functor.comp_map, Iso.symm_hom, asIso_inv]
            refine (IsIso.comp_inv_eq (θ_H_hom e')).2 ?_
            change pt.map g.base = (inv (θ_H_hom e) ≫ F_p.map (K_H.map g)) ≫ θ_H_hom e'
            rw [Category.assoc, hθ_nat g, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp])
      let KK : E_H.obj ⥤ Stacks.CategoryTheory.TwoFibreProductOver (Over.map U.hom) pSrc pTgt pt F_p :=
        Stacks.CategoryTheory.TwoFibreProductOver.lift _ _ _ _ _ (E_H.p ⋙ Over.map U.hom) E_H.p
          K_H rfl hK_comp T_H (fun e => by
            have := hθ_lift e
            have := hθ_isIso e
            change pTgt.IsHomLift (𝟙 ((Over.map U.hom).obj e.base)) (inv (θ_H_hom e))
            infer_instance)
      have hKK_faithful : KK.Faithful := ⟨fun {e e'} {g g'} h =>
        Stacks.CategoryTheory.PresheafOfCategories.elements_hom_ext g g'
          (congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.a h)⟩
      have hKK_full : KK.Full := ⟨fun {e e'} Φ => by
        have hbl : Φ.b.base.left.hom = Φ.a.left.hom := by
          have := Φ.hb
          have hfac := IsHomLift.fac' pSrc Φ.hbase Φ.b
          rw [StacksBridge.toBigFppfProj_map] at hfac
          have h_heq : ∀ {X₁ X₂ Y₁ Y₂ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hSB}
              {hX : X₂ = X₁} {hY : Y₁ = Y₂} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂},
              eqToHom hX ≫ f ≫ eqToHom hY = g → HEq f.left.hom g.left.hom := by
            intro _ _ _ _ hX hY f g hh; subst hX; subst hY
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hh
            exact heq_of_eq (congrArg (fun k => k.left.hom) hh)
          have h_heq_eq : ∀ {X₁ X₂ Y₁ Y₂ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hSB}
              {hX : X₂ = X₁} {hY : Y₁ = Y₂} {f : X₁ ⟶ Y₁},
              HEq (eqToHom hX ≫ f ≫ eqToHom hY).left.hom f.left.hom := by
            intro _ _ _ _ hX hY f; subst hX; subst hY
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            exact HEq.rfl
          exact eq_of_heq ((h_heq hfac).trans (h_heq_eq.trans (h_heq Φ.hbase_eq.symm).symm))
        have hfst_eq : (hPt_def e).fst.as = Φ.a.left.hom ≫ (hPt_def e').fst.as := by
          have hf := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj Ua) Φ.b.fiber
          exact hf.trans ((Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
            (P := yoneda.obj Ua) Φ.b.base.left.hom.op.toLoc ⟨(hPt_def e').fst⟩).trans
            (congrArg (fun k => k ≫ (hPt_def e').fst.as) hbl))
        have hsnd_eq : (hPt_def e).snd.as = Φ.a.left.hom ≫ (hPt_def e').snd.as := by
          rw [hPt_snd e, hPt_snd e']
          exact congrArg (fun k => k.hom) (Over.w Φ.a).symm
        have h_eq : hPt_def e = H_all.map Φ.a.left.hom.op (hPt_def e') := by
          have hw2 : F_p.map Φ.b ≫ θ_H_hom e' = θ_H_hom e ≫ pt.map Φ.a := by
            letI : IsIso (θ_H_hom e) := hθ_isIso e
            letI : IsIso (θ_H_hom e') := hθ_isIso e'
            have h_alg : ∀ {C : Type (u + 1)} [Category.{u} C] {X₁ X₂ Y₁ Y₂ : C}
                (f₁ : X₁ ⟶ X₂) (f₂ : Y₁ ⟶ Y₂) (t₁ : X₁ ≅ Y₁) (t₂ : X₂ ≅ Y₂),
                f₂ ≫ t₂.inv = t₁.inv ≫ f₁ → f₁ ≫ t₂.hom = t₁.hom ≫ f₂ := by
              intro _ _ _ _ _ _ f₁ f₂ t₁ t₂ h
              have h2 := congrArg (fun k => t₁.hom ≫ k ≫ t₂.hom) h
              simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
              rw [← Category.assoc t₁.hom, Iso.hom_inv_id, Category.id_comp] at h2
              exact h2.symm
            exact h_alg (F_p.map Φ.b) (pt.map Φ.a)
              (@asIso _ _ _ _ (θ_H_hom e) (hθ_isIso e))
              (@asIso _ _ _ _ (θ_H_hom e') (hθ_isIso e')) Φ.w
          have hiso := (h_nat_iff Φ.a Φ.b hbl hfst_eq).1 hw2
          have hfst' : (hPt_def e).fst = (H_all.map Φ.a.left.hom.op (hPt_def e')).fst :=
            Discrete.ext (hfst_eq.trans
              (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                (P := yoneda.obj Ua) Φ.a.left.hom.op.toLoc ⟨(hPt_def e').fst⟩).symm)
          have hsnd' : (hPt_def e).snd = (H_all.map Φ.a.left.hom.op (hPt_def e')).snd :=
            Discrete.ext (hsnd_eq.trans
              (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj.{u + 1}
                (P := yoneda.obj U.left.obj) Φ.a.left.hom.op.toLoc ⟨(hPt_def e').snd⟩).symm)
          have h_cp_ext : ∀ (p q : H_all.obj (op e.base.left.obj))
              (hf : p.fst = q.fst) (hs : p.snd = q.snd),
              p.iso.hom =
                eqToHom (congrArg (pU.app ⟨op e.base.left.obj⟩).toFunctor.obj
                  (congrArg ULift.up hf)) ≫
                q.iso.hom ≫
                eqToHom (congrArg (τ.app ⟨op e.base.left.obj⟩).toFunctor.obj
                  (congrArg ULift.up hs.symm)) →
              p = q := by
            intro p q hf hs hi
            cases p; cases q
            dsimp at hf hs hi
            subst hf; subst hs
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hi
            exact congrArg (CategoricalPullback.mk _ _) (Iso.ext hi)
          exact h_cp_ext (hPt_def e) (H_all.map Φ.a.left.hom.op (hPt_def e')) hfst' hsnd' hiso
        refine ⟨⟨Φ.a, Discrete.eqToHom (Subtype.ext h_eq)⟩, ?_⟩
        apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
        · rfl
        · exact StacksBridge.ToBigFppfHom.ext (Over.OverMorphism.ext (ObjectProperty.hom_ext _ hbl.symm)) (hsub _ _)⟩
      have hKK_essSurj : KK.EssSurj := ⟨fun P => by
        obtain ⟨base, xl, xr, hx, hy, iso, vert⟩ := P
        obtain ⟨⟨Ux, xfv⟩, hxf⟩ := xr
        rw [StacksBridge.toBigFppfProj_obj] at hy
        change Ux = base at hy
        subst hx; subst hy
        have hdom : (pt.obj xl).base = (Over.map U.hom).obj xl :=
          congrArg (·.base) (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ xl)
        have hcod : (F_p.obj ⟨⟨(Over.map U.hom).obj xl, xfv⟩, hxf⟩).base = (Over.map U.hom).obj xl :=
          StacksBridge.toBigFppfFunctor_obj_base B S₀ hSB pOver _
        have hβh : (show StacksBridge.ToBigFppfHom _ _ from iso.hom).base =
            eqToHom hdom ≫ 𝟙 ((Over.map U.hom).obj xl) ≫ eqToHom hcod.symm := by
          have h0 := IsHomLift.fac' pTgt (𝟙 ((Over.map U.hom).obj xl)) iso.hom
          rw [StacksBridge.toBigFppfProj_map] at h0
          have h_conj : ∀ {A₁ A₂ C₁ C₂ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hSB}
              {h₁ : C₁ = A₁} {h₂ : A₂ = C₂} {f : A₁ ⟶ A₂} {g : C₁ ⟶ C₂},
              eqToHom h₁ ≫ f ≫ eqToHom h₂ = g →
              f = eqToHom h₁.symm ≫ g ≫ eqToHom h₂.symm := by
            intro _ _ _ _ h₁ h₂ f g hh; subst h₁; subst h₂; simpa using hh
          have h0' := h_conj h0
          simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
            using h0'
        let o₁ : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳 :=
          { base := (Over.map U.hom).obj xl
            fiber := (pU.app ⟨op xl.left.obj⟩).toFunctor.obj xfv
            str_eq := (StackOver.Hom.str_app pOver xl.left.obj xfv).trans hxf }
        let o₂ : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳 :=
          { base := (Over.map U.hom).obj xl
            fiber := (τ.app ⟨op xl.left.obj⟩).toFunctor.obj ⟨⟨xl.hom.hom⟩⟩
            str_eq := hτ xl.left.obj xl.hom.hom }
        have ho₁ : F_p.obj ⟨⟨(Over.map U.hom).obj xl, xfv⟩, hxf⟩ = o₁ :=
          StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver _
        have ho₂ : o₂ = pt.obj xl :=
          (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ xl).symm
        let β : o₁ ⟶ o₂ := eqToHom ho₁.symm ≫ iso.inv ≫ eqToHom ho₂.symm
        have hβ_base : β.base = 𝟙 ((Over.map U.hom).obj xl) := by
          have h_eqToHom_base : ∀ {x y : StacksBridge.ToBigFppfObj B S₀ hSB 𝒳} (h : x = y),
              (eqToHom h : x ⟶ y).base = eqToHom (congrArg (·.base) h) := by
            intro x y h; subst h; exact StacksBridge.toBigFppfObj_id_base B S₀ hSB x
          have hinv : (show StacksBridge.ToBigFppfHom _ _ from iso.inv).base =
              eqToHom hcod ≫ 𝟙 ((Over.map U.hom).obj xl) ≫ eqToHom hdom.symm := by
            have h := congrArg (fun f : pt.obj xl ⟶ pt.obj xl => f.base) iso.hom_inv_id
            rw [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfObj_id_base, hβh] at h
            simp only [Category.assoc, Category.id_comp] at h
            have h2 := congrArg (fun k => eqToHom hcod ≫ eqToHom hdom.symm ≫ k) h
            simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
              Category.id_comp, Category.comp_id] using h2
          dsimp only [β]
          rw [StacksBridge.toBigFppfObj_comp_base, StacksBridge.toBigFppfObj_comp_base,
            h_eqToHom_base, h_eqToHom_base, hinv]
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
            Category.id_comp, Category.comp_id]
          rfl
        letI := 𝒳.X.isGroupoid xl.left.obj
        let ci : (pU.app ⟨op xl.left.obj⟩).toFunctor.obj xfv ⟶
              (τ.app ⟨op xl.left.obj⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (xl.left.obj ⟶ U.left.obj)) from ⟨⟨xl.hom.hom⟩⟩) :=
          β.fiber ≫
            eqToHom (by
              have hhom : β.base.left.hom = 𝟙 xl.left.obj := by
                rw [hβ_base]; rfl
              exact congrArg (fun k => (𝒳.X.toSchPseudofunctor.map { as := k.op }).toFunctor.obj
                ((τ.app ⟨op xl.left.obj⟩).toFunctor.obj ⟨⟨xl.hom.hom⟩⟩)) hhom) ≫
            (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).hom.toNatTrans.app _
        let hp : H_all.obj (op xl.left.obj) :=
          ⟨xfv.down, Discrete.mk xl.hom.hom,
            @asIso _ _ _ _ ci (@IsGroupoid.all_isIso _ _ (𝒳.X.isGroupoid xl.left.obj) _ _ ci)⟩
        let e : E_H.obj := ⟨xl, Discrete.mk ⟨hp, (StacksBridge.mem_spaceRestriction_iff _ _ _ _ _ _ _).2 rfl⟩⟩
        have hmain : θ_H_hom e = iso.inv := by
          have hmid_eq : (show o₁ ⟶ o₂ from
              { base := 𝟙 ((Over.map U.hom).obj xl)
                fiber := ci ≫
                  (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app _ }) = β := by
            refine StacksBridge.ToBigFppfHom.ext hβ_base.symm ?_
            dsimp only [ci]
            have hid : (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).hom.toNatTrans.app
                  ((τ.app ⟨op xl.left.obj⟩).toFunctor.obj ⟨⟨xl.hom.hom⟩⟩) ≫
                (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app
                  ((τ.app ⟨op xl.left.obj⟩).toFunctor.obj ⟨⟨xl.hom.hom⟩⟩) = 𝟙 _ :=
              congrArg (fun φ => φ.toNatTrans.app ((τ.app ⟨op xl.left.obj⟩).toFunctor.obj ⟨⟨xl.hom.hom⟩⟩))
                (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).hom_inv_id
            have h_cancel : ∀ {C : Type (u + 1)} [Category.{u} C] {W X Y Z : C}
                (f : W ⟶ X) (e0 : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ Y),
                g ≫ h = 𝟙 Y → (f ≫ e0 ≫ g) ≫ h = f ≫ e0 := by
              intro _ _ _ _ _ _ f e0 g h hh
              rw [Category.assoc, Category.assoc, hh, Category.comp_id]
            exact h_cancel β.fiber _ _ _ hid
          dsimp only [θ_H_hom]
          have h_mid_rew : ∀ (h_iso : (hPt_def e).iso.hom ≫
                eqToHom (congrArg (τ.app ⟨op e.base.left.obj⟩).toFunctor.obj
                  (congrArg (fun z => ULift.up (Discrete.mk z)) (hPt_snd e))) = ci),
              eqToHom (StacksBridge.toBigFppfFunctor_obj B S₀ hSB pOver (K_H.obj e)) ≫
                (show o₁ ⟶ o₂ from
                  { base := 𝟙 ((Over.map U.hom).obj xl)
                    fiber := (hPt_def e).iso.hom ≫
                      eqToHom (congrArg (τ.app ⟨op e.base.left.obj⟩).toFunctor.obj
                        (congrArg (fun z => ULift.up (Discrete.mk z)) (hPt_snd e))) ≫
                      (𝒳.X.toSchPseudofunctor.mapId ⟨op e.base.left.obj⟩).inv.toNatTrans.app _ }) ≫
                eqToHom (StacksBridge.mrPointFunctor_obj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ xl).symm =
              iso.inv := by
            intro h_iso
            calc _ = eqToHom ho₁ ≫ (show o₁ ⟶ o₂ from
                  { base := 𝟙 ((Over.map U.hom).obj xl)
                    fiber := ci ≫
                      (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app _ }) ≫ eqToHom ho₂ := by
                    refine congrArg (fun m => eqToHom ho₁ ≫ m ≫ eqToHom ho₂) ?_
                    refine StacksBridge.ToBigFppfHom.ext rfl ?_
                    dsimp only
                    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
                    have h_id_r : ∀ {C : Type (u + 1)} [Category.{u} C] {X Y : C} (f : X ⟶ Y) (hh : Y = Y),
                        f ≫ eqToHom hh = f := fun f hh => by simp
                    have h_iso' : (hPt_def e).iso.hom = ci := by
                      rw [← h_iso]
                      exact (h_id_r _ _).symm
                    exact (congrArg (fun x => (hPt_def e).iso.hom ≫ x) (Category.id_comp _)).trans
                      (congrArg (· ≫ (𝒳.X.toSchPseudofunctor.mapId ⟨op xl.left.obj⟩).inv.toNatTrans.app _) h_iso')
              _ = eqToHom ho₁ ≫ β ≫ eqToHom ho₂ := by rw [hmid_eq]
              _ = iso.inv := by
                    dsimp only [β]
                    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
                      Category.id_comp, Category.comp_id]
          exact h_mid_rew (by
            dsimp only [hPt_def, e, hp]
            rw [eqToHom_refl, Category.comp_id]
            rfl)
        refine ⟨e, ⟨@asIso _ _ _ _ (Stacks.CategoryTheory.TwoFibreProductOver.Hom.mk' (P := KK.obj e)
          (𝟙 xl) (𝟙 _) ?_ ?_) ?_⟩⟩
        · have h_id_eq : ∀ {A₁ : Stacks.AlgebraicGeometry.BigFppfOver B S₀ hSB}
              (h₁ : A₁ = pSrc.obj (KK.obj e).y)
              (h₂ : pSrc.obj (KK.obj e).y = (Over.map U.hom).obj xl)
              (h₃ : A₁ = (Over.map U.hom).obj xl),
              eqToHom h₁ ≫ pSrc.map (𝟙 (KK.obj e).y) ≫ eqToHom h₂ =
              eqToHom h₃ ≫ (Over.map U.hom).map (𝟙 xl) := by
            intro A₁ h₁ h₂ h₃
            have hp1 : pSrc.map (𝟙 (KK.obj e).y) = 𝟙 _ := pSrc.map_id _
            have hp2 : (Over.map U.hom).map (𝟙 xl) = 𝟙 _ := (Over.map U.hom).map_id _
            rw [hp1, hp2, Category.id_comp, Category.comp_id, eqToHom_trans]
          exact h_id_eq _ _ _
        · letI : IsIso (θ_H_hom e) := hθ_isIso e
          have h_goal : pt.map (𝟙 xl) ≫ iso.hom = inv (θ_H_hom e) ≫ F_p.map (𝟙 (K_H.obj e)) := by
            rw [pt.map_id, F_p.map_id, Category.id_comp, Category.comp_id]
            exact IsIso.eq_inv_of_hom_inv_id (f := θ_H_hom e) (g := iso.hom)
              (by rw [hmain]; exact iso.inv_hom_id)
          exact h_goal
        · exact Stacks.CategoryTheory.TwoFibreProductOver.isIso_of_isIso_components
            (h₁ := show IsIso (𝟙 xl) from inferInstance)
            (h₂ := show IsIso (𝟙 _) from inferInstance) ..⟩
      have hp₁ : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids E_H.p := by
        apply Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.mk'
        intro W
        have hG : IsGroupoid ((H ⋙ typeToCat).toPseudofunctor'.obj ⟨op W⟩) :=
          inferInstanceAs (IsGroupoid (Discrete (H.obj (op W))))
        let eqv := (Functor.Fiber.inducedFunctor
          (Pseudofunctor.CoGrothendieck.comp_const (H ⋙ typeToCat).toPseudofunctor' W)).asEquivalence
        exact @isGroupoid_of_reflects_iso _ _ _ _ eqv.inverse
          eqv.fullyFaithfulInverse.reflectsIsomorphisms hG
      have hp₂ := Stacks.AlgebraicGeometry.Stack.fst_isFiberedInGroupoids_overMap U.hom pSrc pTgt pt F_p
        (StacksBridge.toBigFppfProj_isFiberedInGroupoids B S₀ hSB 𝒳_src)
        (StacksBridge.toBigFppfProj_isFiberedInGroupoids B S₀ hSB 𝒳)
        (StacksBridge.mrPointFunctor_comp_proj B S₀ hSB 𝒳 U.left.property U.hom.hom τ hτ)
        (StacksBridge.toBigFppfFunctor_comp_proj B S₀ hSB pOver)
      have hKe : KK.IsEquivalence := { faithful := hKK_faithful, full := hKK_full, essSurj := hKK_essSurj }
      exact ⟨Stacks.StacksRepresentableCFG.equivalenceOverOfIsEquivalence hp₁ hp₂ KK rfl hKe⟩
    obtain ⟨e₃⟩ := he₃
    obtain ⟨e₂'⟩ := coverSquare_e2' (pOver := pOver) U τ hτ
    exact ⟨e₁.trans (e₂.trans (e₂'.trans (e₃.symm.trans e₄.symm)))⟩

end HodgeAtoms.Stack
