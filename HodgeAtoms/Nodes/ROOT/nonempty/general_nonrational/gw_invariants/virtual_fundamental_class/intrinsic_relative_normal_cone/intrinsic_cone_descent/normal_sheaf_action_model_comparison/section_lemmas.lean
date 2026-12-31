module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.geometric_domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_domain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Snd(" B ", " b ", " π ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B)) b) π
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))

set_option quotPrecheck false in
local notation "pt(" z ", " s ")" =>
  (⟨(z).base, (scalarSectionOnTest π b (z).base s).obj (z).fiber⟩ :
    (actionDomain X N π b).CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
/-- Natural comparisons on scalar sections extend with exactly the given components. -/
theorem normalSectionNatIso {C : Type*} [Category* C]
    (A B : (actionDomain X N π b).CoGrothendieck ⥤ C)
    (i : ∀ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
      A.obj pt(z,s) ≅ B.obj pt(z,s))
    (hi : ∀ (z w : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤))
      (t : Γ(w.base, ⊤)) (k : pt(z,s) ⟶ pt(w,t)),
      A.map k ≫ (i w t).hom = (i z s).hom ≫ B.map k) :
    ∃ j : A ≅ B, ∀ z s, j.hom.app pt(z,s) = (i z s).hom := by
  let Q := CG(Snd(Base,b,π))
  obtain ⟨hf, lift, -⟩ := actionDomain_coordinates π b
  have dense (d : (actionDomain X N π b).CoGrothendieck) :
      ∃ (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)), Nonempty (d ≅ pt(z,s)) := by
    let z := Q.obj d
    let s := d.fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)
    have hs : (pt(z,s)).fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) = s :=
      AffineSpace.homOfVector_appTop_coord _ _ _
    obtain ⟨u, hu⟩ := (lift (a := d) (b := pt(z,s)) (𝟙 z)).mp (by
      change (𝟙 z.base : z.base ⟶ z.base).appTop ((pt(z,s)).fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)) = s
      erw [Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
      exact hs)
    obtain ⟨v, hv⟩ := (lift (a := pt(z,s)) (b := d) (𝟙 z)).mp (by
      change (𝟙 z.base : z.base ⟶ z.base).appTop s = (pt(z,s)).fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit)
      erw [Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
      exact hs.symm)
    refine ⟨z, s, ⟨⟨u, v, Q.map_injective ?_, Q.map_injective ?_⟩⟩⟩
    · change Q.map u = 𝟙 z at hu
      change Q.map v = 𝟙 z at hv
      rw [Q.map_comp, hu, hv, Q.map_id]
      exact Category.id_comp (𝟙 z)
    · change Q.map u = 𝟙 z at hu
      change Q.map v = 𝟙 z at hv
      rw [Q.map_comp, hv, hu, Q.map_id]
      exact Category.id_comp (𝟙 z)
  choose x r e using dense
  let k (d) := (e d).some
  let j (d) := A.mapIso (k d) ≪≫ i (x d) (r d) ≪≫ (B.mapIso (k d)).symm
  have hj (d) (z : N.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤))
      (f : d ⟶ pt(z,s)) : A.map f ≫ (i z s).hom = (j d).hom ≫ B.map f := by
    have h := hi (x d) z (r d) s ((k d).inv ≫ f)
    simp only [Functor.map_comp, Category.assoc] at h
    simp only [j, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.mapIso_inv]
    rw [Category.assoc, Category.assoc, ← h, ← Category.assoc, ← A.map_comp, Iso.hom_inv_id,
      A.map_id, Category.id_comp]
  have nat : ∀ {d d'} (f : d ⟶ d'), A.map f ≫ (j d').hom = (j d).hom ≫ B.map f := by
    intro d d' f
    apply (cancel_mono (B.map (k d').hom)).mp
    rw [Category.assoc, ← hj, ← Category.assoc, ← A.map_comp, hj,
      B.map_comp, Category.assoc]
  refine ⟨NatIso.ofComponents j @nat, fun z s => ?_⟩
  simpa using (hj pt(z,s) z s (𝟙 _)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Every arrow between scalar sections acts by the prescribed scaled arrow. -/
theorem normalSectionActionMap (act : PointedContractingA1Action X N π b)
    (z w : N.toSchPseudofunctor.CoGrothendieck) (r : Γ(z.base, ⊤))
    (t : Γ(w.base, ⊤)) (k : pt(z,r) ⟶ pt(w,t)) :
    let f : z ⟶ w := CG(Snd(Base,b,π)).map k
    ∃ _ : r = f.base.appTop t, HEq ((CG(act.action)).map k) (normalActionScaledArrow act f t) := by
  let Q := CG(Snd(Base,b,π))
  obtain ⟨hQ,lift,-⟩ := actionDomain_coordinates π b
  suffices ∀ f : z ⟶ w, Q.map k = f →
      ∃ _ : r = f.base.appTop t, HEq ((CG(act.action)).map k) (normalActionScaledArrow act f t) from
    this _ rfl
  intro f hf
  have h := (lift (a := pt(z,r)) (b := pt(w,t)) f).mpr ⟨k,hf⟩
  have h₁ : (pt(z,r)).fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) = r :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have h₂ : (pt(w,t)).fiber.fst.fst.down.as.appTop (AffineSpace.coord Base PUnit.unit) = t :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have hr : r = f.base.appTop t := h₁.symm.trans (h.symm.trans (congrArg f.base.appTop h₂))
  subst r
  obtain ⟨u,hu,ha⟩ := normalActionScaledArrow_eq act f t
  have he : k = u := Q.map_injective (hf.trans hu.symm)
  exact ⟨rfl, heq_of_eq ((congrArg (CG(act.action)).map he).trans ha)⟩

/-- The scaled arrow commutes with transport in the objects and scalars. -/
theorem normalPicardScaledTransport {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    {x y x' y' : P.CoGrothendieck} {f : x ⟶ y} {g : x' ⟶ y'}
    {r : O.obj.obj (op x.base)} {s : O.obj.obj (op y.base)}
    {r' : O.obj.obj (op x'.base)} {s' : O.obj.obj (op y'.base)}
    (h : r = O.obj.map f.base.op s) (h' : r' = O.obj.map g.base.op s')
    (hx : x = x') (hy : y = y') (hf : HEq f g) (hr : HEq r r') (hs : HEq s s')
    (e : (⟨x.base, (L.scalar x.base r).obj x.fiber⟩ : P.CoGrothendieck) =
          ⟨x'.base, (L.scalar x'.base r').obj x'.fiber⟩)
    (d : (⟨y.base, (L.scalar y.base s).obj y.fiber⟩ : P.CoGrothendieck) =
          ⟨y'.base, (L.scalar y'.base s').obj y'.fiber⟩) :
    normalPicardScaledArrowFrom L f s r h ≫ eqToHom d =
      eqToHom e ≫ normalPicardScaledArrowFrom L g s' r' h' := by
  subst x' y'
  cases eq_of_heq hf
  cases eq_of_heq hr
  cases eq_of_heq hs
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Lift an equality of projected objects to a native domain isomorphism at equal coordinates. -/
theorem normalNativeSectionLift {F G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1,2}}
    (q : G ⟶ F) (a b : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
      (scalarProdSnd (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf Base)).obj F) q).CoGrothendieck) :
    let Q := CG(TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf Base)).obj F) q)
    ∀ e : Q.obj a = Q.obj b, HEq a.fiber.fst.1.as.down b.fiber.fst.1.as.down →
      ∃ u : a ≅ b, Q.map u.hom = eqToHom e := by
  intro Q e h
  obtain ⟨hf,lift,-⟩ := nativeActionDomain_coordinates q
  let U := Pseudofunctor.CoGrothendieck.forget G ⋙ Over.forget Base
  have aux {x y : G.CoGrothendieck} (i : x = y) (r : Γ(U.obj x, ⊤)) (s : Γ(U.obj y, ⊤))
      (hr : HEq r s) : (U.map (eqToHom i)).appTop s = r := by
    subst y
    rw [eqToHom_refl, U.map_id, Scheme.Hom.id_appTop, ConcreteCategory.id_apply]
    exact (eq_of_heq hr).symm
  obtain ⟨u, hu⟩ := (lift (a := a) (b := b) (eqToHom e)).mp (aux e _ _ h)
  obtain ⟨v, hv⟩ := (lift (a := b) (b := a) (eqToHom e.symm)).mp (aux e.symm _ _ h.symm)
  refine ⟨⟨u,v,Q.map_injective ?_,Q.map_injective ?_⟩,hu⟩
  · rw [Q.map_comp, hu, hv, eqToHom_trans, eqToHom_refl, Q.map_id]
  · rw [Q.map_comp, hv, hu, eqToHom_trans, eqToHom_refl, Q.map_id]

end HodgeAtoms.Stack
