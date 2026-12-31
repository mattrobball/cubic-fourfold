module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso.api

/-! # Base-projection lift property for `mixedCanonicalTorsorMap` -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

private theorem id_eq_eqToHom_comp3 {C : Type*} [Category* C] {a b c : C}
    (h1 : a = b) (h2 : b = c) (h3 : c = a) :
    𝟙 a = eqToHom h1 ≫ eqToHom h2 ≫ eqToHom h3 := by
  subst h1
  subst h2
  simp

private theorem isHomLift_comp_explicit {C D : Type*} [Category* C] [Category* D]
    (p : C ⥤ D) {a b c : D} {x y z : C} {f : a ⟶ b} {g : b ⟶ c}
    {φ : x ⟶ y} {ψ : y ⟶ z}
    (hφ : p.IsHomLift f φ) (hψ : p.IsHomLift g ψ) :
    p.IsHomLift (f ≫ g) (φ ≫ ψ) := by
  have := hφ
  have := hψ
  exact IsHomLift.comp (p := p) f g φ ψ

private theorem isHomLift_of_eq {C D : Type*} [Category* C] [Category* D]
    (p : C ⥤ D) {a b : D} {x y : C} {f₁ f₂ : a ⟶ b} {φ₁ φ₂ : x ⟶ y}
    (hf : f₁ = f₂) (hφ : φ₁ = φ₂) (h : p.IsHomLift f₁ φ₁) :
    p.IsHomLift f₂ φ₂ := by
  subst hf
  subst hφ
  exact h

private theorem sliceExtensionTotalComparison_map_isHomLift {S : Scheme.{0}}
    (H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {u v : (sliceExtension H).CoGrothendieck} (φ : u ⟶ v) :
    (totalProj H).IsHomLift φ.base ((sliceExtensionTotalComparison H).map φ) :=
  IsHomLift.of_fac (p := totalProj H) φ.base ((sliceExtensionTotalComparison H).map φ)
    u.fiber.2 v.fiber.2 (sliceExtensionTotalComparison_map_base_left H φ).symm

private theorem mixedCanonicalTorsorMapGen_isHomLift
    {C : Type*} [Category* C]
    {F' B' K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (qL : F' ⟶ K) (cL : B' ⟶ K)
    {D₁ D₂ T_tot Base : Type*} [Category* D₁] [Category* D₂] [Category* T_tot] [Category* Base]
    (σF : F'.CoGrothendieck ⥤ D₁) (σH : K.CoGrothendieck ⥤ D₂)
    (Mα : D₁ ⥤ D₂)
    (compQinv : σF ⋙ Mα ⟶ Pseudofunctor.CoGrothendieck.map qL ⋙ σH)
    (E_P : D₁ ⥤ T_tot) (U_tot : T_tot ⥤ D₂)
    (αinv : E_P ⋙ U_tot ⟶ Mα)
    (t : D₂)
    (toT : Pseudofunctor.CoGrothendieck.map cL ⋙ σH ⟶ (Functor.const _).obj t)
    (p : D₂ ⥤ Base)
    (x : (TauCeti.Stack.twoFiberProduct.{1, 0} qL cL).CoGrothendieck)
    {b₁ b₂ b₃ b₄ b₅ : Base}
    {f₁ : b₁ ⟶ b₂} {f₂ : b₂ ⟶ b₃} {f₃ : b₃ ⟶ b₄} {f₄ : b₄ ⟶ b₅}
    (h1 : p.IsHomLift f₁ (αinv.app (σF.obj ((Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL)).obj x))))
    (h2 : p.IsHomLift f₂ (compQinv.app ((Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} qL cL)).obj x)))
    (h3 : p.IsHomLift f₃ (σH.map ((Pseudofunctor.CoGrothendieck.ι K x.base).map x.fiber.iso.hom)))
    (h4 : p.IsHomLift f₄ (toT.app ((Pseudofunctor.CoGrothendieck.map
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} qL cL)).obj x))) :
    p.IsHomLift (f₁ ≫ f₂ ≫ f₃ ≫ f₄)
      ((mixedCanonicalTorsorMapGen qL cL σF σH Mα compQinv E_P U_tot αinv t toT).app x) := by
  rw [mixedCanonicalTorsorMapGen_app]
  exact isHomLift_comp_explicit p h1
    (isHomLift_comp_explicit p h2 (isHomLift_comp_explicit p h3 h4))

private theorem ofSliceMapComparison_inv_isHomLift {S : Scheme.{0}}
    {F_P H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F_P.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F_P.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F_P ⟶ H)
    (q : StackOver.Hom (StackOver.ofSlice F_P hFG hFS) (StackOver.ofSlice H hHG hHS))
    (hq : q = StackOver.ofSliceMap hFG hHG hFS hHS α)
    (y : (sliceExtension F_P).CoGrothendieck) :
    (totalProj H).IsHomLift (𝟙 y.base)
      ((ofSliceMapComparisonTransport hFG hHG hFS hHS α q hq).inv.app y) := by
  subst hq
  rw [ofSliceMapComparisonTransport_rfl]
  let b0 := ((sliceExtensionTotalComparison F_P).obj y).base
  let compRaw := StackOver.ofSliceMapComparison hFG hHG hFS hHS α
  have : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 b0) (compRaw.hom.app y) :=
    StackOver.ofSliceMapComparison_vertical hFG hHG hFS hHS α y
  have hfac := IsHomLift.fac (Pseudofunctor.CoGrothendieck.forget H) (𝟙 b0) (compRaw.hom.app y)
  have hdom := IsHomLift.domain_eq (Pseudofunctor.CoGrothendieck.forget H) (𝟙 b0) (compRaw.hom.app y)
  have hcod := IsHomLift.codomain_eq (Pseudofunctor.CoGrothendieck.forget H) (𝟙 b0) (compRaw.hom.app y)
  have hhom_eq : (Pseudofunctor.CoGrothendieck.forget H).map (compRaw.hom.app y) =
      eqToHom (hdom.trans hcod.symm) := by
    have h' := congrArg (eqToHom hdom ≫ · ≫ eqToHom hcod.symm) hfac
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp] using h'.symm
  have hinv_eq : (Pseudofunctor.CoGrothendieck.forget H).map (compRaw.inv.app y) =
      eqToHom (hcod.trans hdom.symm) := by
    have hid : (Pseudofunctor.CoGrothendieck.forget H).map (compRaw.hom.app y) ≫
        (Pseudofunctor.CoGrothendieck.forget H).map (compRaw.inv.app y) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, compRaw.hom_inv_id_app y, CategoryTheory.Functor.map_id]
    rw [hhom_eq] at hid
    have h' := congrArg (eqToHom (hcod.trans hdom.symm) ≫ ·) hid
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, Category.id_comp] using h'
  refine IsHomLift.of_fac (p := totalProj H) (𝟙 y.base) _ y.fiber.2
    ((Pseudofunctor.CoGrothendieck.map (StackOver.ofSliceMap hFG hHG hFS hHS α).left).obj y).fiber.2 ?_
  change 𝟙 y.base = eqToHom _ ≫ (Over.forget S).map ((Pseudofunctor.CoGrothendieck.forget H).map
    (compRaw.inv.app y)) ≫ eqToHom _
  rw [hinv_eq, eqToHom_map]
  exact id_eq_eqToHom_comp3 _ _ _

private theorem presentationForgetIso_inv_isHomLift {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    (yC : (sliceExtension (stackActionQuotientSlicePresentation
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F A).1).CoGrothendieck) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    (totalProj H).IsHomLift (𝟙 yC.base)
      ((stackActionQuotientSlicePresentationForgetIso G F A).inv.app
        ((sliceExtensionTotalComparison P.1).obj yC)) := by
  intro S G P H
  have h1_base := stackActionQuotientSlicePresentationForgetIso_inv_base G F A
    ((sliceExtensionTotalComparison P.1).obj yC)
  have hA : (totalProj H).obj ((P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _).obj
      ((sliceExtensionTotalComparison P.1).obj yC)) =
      ((sliceExtensionTotalComparison P.1).obj yC).base.left :=
    congrArg Over.left (Functor.congr_obj P.2.property
      ((sliceExtensionTotalComparison P.1).obj yC))
  have hB : ((sliceExtensionTotalComparison P.1).obj yC).base.left = yC.base :=
    yC.fiber.2
  refine IsHomLift.of_fac (p := totalProj H) (𝟙 yC.base) _ (hA.trans hB) hB ?_
  have h1_over := (congrArg (Over.forget S).map h1_base).trans
    (CategoryTheory.eqToHom_map (Over.forget S) _)
  change 𝟙 yC.base = eqToHom (hA.trans hB).symm ≫ (Over.forget S).map
    ((Pseudofunctor.CoGrothendieck.forget H).map
      ((stackActionQuotientSlicePresentationForgetIso G F A).inv.app
        ((sliceExtensionTotalComparison P.1).obj yC))) ≫ eqToHom hB
  rw [h1_over]
  exact id_eq_eqToHom_comp3 (hA.trans hB).symm hA hB

private theorem stackActionQuotientForgetComparison_inv_isHomLift {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    (yC : (sliceExtension (stackActionQuotientSlicePresentation
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F A).1).CoGrothendieck) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    (totalProj H).IsHomLift (𝟙 yC.base)
      ((stackActionQuotientForgetComparison (r := r) F A).inv.app yC) := by
  intro S G H
  let P := stackActionQuotientSlicePresentation G F A
  let q := stackActionQuotientForget G F A
  let hP := stackActionQuotient_isStack G F A P.1 P.2.val P.2.property
  let hHgrp : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := fun U =>
    inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop))
  let hHs : H.IsStack (Scheme.fppfTopology.over S) := quotientSlice_isStack G.X (Over.mk (𝟙 S))
  have hraw := ofSliceMapComparison_inv_isHomLift hP.1 hHgrp hP.2 hHs
    (stackActionQuotientSliceForget G F A) q (stackActionQuotientForget_eq (r := r) F A) yC
  have heq : (ofSliceMapComparisonTransport hP.1 hHgrp hP.2 hHs
        (stackActionQuotientSliceForget G F A) q
        (stackActionQuotientForget_eq (r := r) F A)).inv.app yC =
      (stackActionQuotientForgetComparison (r := r) F A).inv.app yC :=
    congrArg (fun e => e.inv.app yC) (stackActionQuotientForgetComparison_eq (r := r) F A).symm
  exact isHomLift_of_eq (totalProj H) rfl heq hraw

/-- Both inverse comparisons in the canonical torsor map lie over the test identity. -/
theorem mixedCanonicalComparisonLifts {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    (yC : (sliceExtension (stackActionQuotientSlicePresentation
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F A).1).CoGrothendieck) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    (totalProj H).IsHomLift (𝟙 yC.base)
      ((stackActionQuotientSlicePresentationForgetIso G F A).inv.app
        ((sliceExtensionTotalComparison P.1).obj yC))
      ∧ (totalProj H).IsHomLift (𝟙 yC.base)
        ((stackActionQuotientForgetComparison (r := r) F A).inv.app yC) := by
  exact ⟨presentationForgetIso_inv_isHomLift (r := r) F A yC,
    stackActionQuotientForgetComparison_inv_isHomLift (r := r) F A yC⟩

/-- The canonical torsor map on `a.mixed q` lifts the second-projection scheme morphism to the
pair's quotient base `a.pair.quotient.left`. -/
theorem mixedCanonicalTorsorMap_isHomLift {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val)
    (x : (a.mixed (stackActionQuotientForget
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F A)).X.toSchPseudofunctor.CoGrothendieck) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as)
      ((mixedCanonicalTorsorMap a F A).app x) := by
  intro S G H
  let P := stackActionQuotientSlicePresentation G F A
  let q := stackActionQuotientForget G F A
  let c := Pseudofunctor.CoGrothendieck.map
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} q.left a.classifying.left)
  let sndM := Pseudofunctor.CoGrothendieck.map
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} q.left a.classifying.left)
  let yC : (sliceExtension P.1).CoGrothendieck := c.obj x
  have h1_lift := presentationForgetIso_inv_isHomLift (r := r) F A yC
  have h2_lift := stackActionQuotientForgetComparison_inv_isHomLift (r := r) F A yC
  have h3_lift := sliceExtensionTotalComparison_map_isHomLift H
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) x.base).map x.fiber.iso.hom)
  have h4_lift := classifyingToPairTorsor_isHomLift a (sndM.obj x)
  have h1234 := mixedCanonicalTorsorMapGen_isHomLift
    q.left a.classifying.left
    (sliceExtensionTotalComparison P.1)
    (sliceExtensionTotalComparison H)
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A))
    (stackActionQuotientForgetComparison (r := r) F A).inv
    P.2.val.functor
    (Pseudofunctor.CoGrothendieck.forget _)
    (stackActionQuotientSlicePresentationForgetIso G F A).inv
    ⟨a.pair.quotient, a.pair.torsorObject⟩
    (classifyingToPairTorsor a)
    (totalProj H) x h1_lift h2_lift h3_lift h4_lift
  let f0 : x.base ⟶ a.pair.quotient.left := x.fiber.snd.down.as
  have hf : 𝟙 yC.base ≫ 𝟙 yC.base ≫
      ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) x.base).map x.fiber.iso.hom).base ≫
      (show (sndM.obj x).base ⟶ a.pair.quotient.left from (sndM.obj x).fiber.down.as) = f0 := by
    change 𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base ≫ f0 = f0
    rw [Category.id_comp, Category.id_comp, Category.id_comp]
  rw [mixedCanonicalTorsorMap_eq a F A]
  exact isHomLift_of_eq (totalProj H) hf rfl h1234

end HodgeAtoms.Stack
