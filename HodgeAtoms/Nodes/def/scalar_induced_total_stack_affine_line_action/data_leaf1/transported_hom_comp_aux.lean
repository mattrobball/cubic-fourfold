module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u vP uP

open Pseudofunctor.CoGrothendieck

variable {C : Type uc} [Category.{vc} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP}}

set_option backward.isDefEq.respectTransparency false in
/-- The identification of the two pullback descriptions cancels against the comparison
isomorphism of the composite pullback. -/
@[blueprint "HodgeAtoms.Stack.pbEq_pbComp_cancel"]
theorem pbEq_pbComp_cancel {a b c : Pseudofunctor.CoGrothendieck X}
    {f : a ⟶ b} {u : b ⟶ c} {g : a ⟶ c} (h : f ≫ u = g) (p : P.obj ⟨op c⟩) :
    pbEq h.symm p ≫ (pbComp f u p).hom ≫ (pbComp f u p).symm.hom ≫ pbEq h p = 𝟙 _ := by
  have hmid : ∀ (z : (P.map (f ≫ u).op.toLoc).toFunctor.obj p ⟶
      (P.map g.op.toLoc).toFunctor.obj p),
      (pbComp f u p).hom ≫ (pbComp f u p).symm.hom ≫ z = z := by
    intro z
    rw [Iso.symm_hom]
    simp
  simp only [hmid, pbEq, eqToHom_trans, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
/-- Right-associated form of the cancellation of the two pullback descriptions, with
trailing context. For `h : f ≫ u = g`, the composite
`g^*p → (f ≫ u)^*p → f^*(u^*p) → (f ≫ u)^*p → g^*p → Z` — transport along `h.symm`,
the composite-pullback comparison hom, its inverse, transport along `h`, then `z` —
equals `z`. -/
@[blueprint "HodgeAtoms.Stack.pbEq_pbComp_cancel_right"]
theorem pbEq_pbComp_cancel_right {C : Type uc} [Category.{vc} C]
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{vP, uP}}
    {a b c : Pseudofunctor.CoGrothendieck X}
    {f : a ⟶ b} {u : b ⟶ c} {g : a ⟶ c} (h : f ≫ u = g) (p : P.obj ⟨op c⟩)
    {Z : P.obj ⟨op a⟩} (z : (P.map g.op.toLoc).toFunctor.obj p ⟶ Z) :
    pbEq h.symm p ≫ ((pbComp f u p).hom ≫ ((pbComp f u p).symm.hom ≫ (pbEq h p ≫ z))) = z := by
  rw [Iso.symm_hom]
  rw [← Category.assoc (pbComp f u p).hom (pbComp f u p).inv (pbEq h p ≫ z)]
  rw [Iso.hom_inv_id (pbComp f u p), Category.id_comp]
  have hEq : ∀ (w : (P.map g.op.toLoc).toFunctor.obj p ⟶ Z),
      pbEq h.symm p ≫ (pbEq h p ≫ w) = w := by
    intro w
    simp [pbEq, eqToHom_trans]
  exact hEq z

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the comparison isomorphism of a composite pullback. -/
@[blueprint "HodgeAtoms.Stack.pbComp_hom_naturality"]
theorem pbComp_hom_naturality {a c d : Pseudofunctor.CoGrothendieck X}
    (f : a ⟶ c) (g : c ⟶ d) {p q : P.obj ⟨op d⟩} (ψ : p ⟶ q) :
    (pbComp f g p).hom ≫ (P.map f.op.toLoc).toFunctor.map ((P.map g.op.toLoc).toFunctor.map ψ) =
      (P.map (f ≫ g).op.toLoc).toFunctor.map ψ ≫ (pbComp f g q).hom :=
  ((Cat.Hom.toNatIso (P.mapComp g.op.toLoc f.op.toLoc)).hom.naturality ψ).symm

set_option backward.isDefEq.respectTransparency false in
/-- An identification of pullback morphisms commutes with transporting a morphism. -/
@[blueprint "HodgeAtoms.Stack.pbEq_map_nudge"]
theorem pbEq_map_nudge {a c : Pseudofunctor.CoGrothendieck X}
    {f f' : a ⟶ c} (h : f = f') {p q : P.obj ⟨op c⟩} (ψ : p ⟶ q) :
    pbEq h p ≫ (P.map f'.op.toLoc).toFunctor.map ψ =
      (P.map f.op.toLoc).toFunctor.map ψ ≫ pbEq h q := by
  cases h
  simp [pbEq]

set_option backward.isDefEq.respectTransparency false in
/-- The comparison isomorphism and its inverse cancel with trailing context. -/
@[blueprint "HodgeAtoms.Stack.pbComp_symm_hom_right"]
theorem pbComp_symm_hom_right {a c d : Pseudofunctor.CoGrothendieck X}
    (f : a ⟶ c) (g : c ⟶ d) (p : P.obj ⟨op d⟩) {Z : P.obj ⟨op a⟩}
    (z : (P.map f.op.toLoc).toFunctor.obj ((P.map g.op.toLoc).toFunctor.obj p) ⟶ Z) :
    (pbComp f g p).symm.hom ≫ ((pbComp f g p).hom ≫ z) = z := by
  rw [Iso.symm_hom]
  exact Iso.inv_hom_id_assoc (pbComp f g p) z

set_option backward.isDefEq.respectTransparency false in
/-- Transporting compatible total-fibre arrows along the base comparisons preserves
composition, including any common postcomposition in the fibre over `Y`. -/
@[blueprint "HodgeAtoms.Stack.transportedHomComp_reassembly"]
theorem transportedHomComp_reassembly
    {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {Y : X.CoGrothendieck} (w₁ w₂ w₃ : (totalStack P).obj ⟨op Y.base⟩)
    (φ₁ : Y.fiber ⟶ w₁.base) (φ₂ : Y.fiber ⟶ w₂.base) (φ₃ : Y.fiber ⟶ w₃.base)
    (δ₁₂ : w₁ ⟶ w₂) (δ₂₃ : w₂ ⟶ w₃) (δ₁₃ : w₁ ⟶ w₃)
    (hφ2 : (ι X Y.base).map φ₁ ≫ (ι X Y.base).map δ₁₂.base = (ι X Y.base).map φ₂)
    (hφ23 : (ι X Y.base).map φ₂ ≫ (ι X Y.base).map δ₂₃.base = (ι X Y.base).map φ₃)
    (hφ13 : (ι X Y.base).map φ₁ ≫ (ι X Y.base).map δ₁₃.base = (ι X Y.base).map φ₃)
    (hcomp : δ₁₂ ≫ δ₂₃ = δ₁₃)
    (hF : δ₁₂.fiber ≫
        (P.map ((ι X Y.base).map δ₁₂.base).op.toLoc).toFunctor.map δ₂₃.fiber =
      (δ₁₂ ≫ δ₂₃).fiber ≫
        (((ι X Y.base).op.toPseudofunctor.comp P).mapComp
          δ₂₃.base.op.toLoc δ₁₂.base.op.toLoc).hom.toNatTrans.app
          w₃.fiber)
    {Z : P.obj ⟨op Y⟩}
    (z : (P.map ((ι X Y.base).map φ₃).op.toLoc).toFunctor.obj w₃.fiber ⟶ Z) :
    (P.map ((ι X Y.base).map φ₁).op.toLoc).toFunctor.map δ₁₂.fiber ≫
      (pbComp ((ι X Y.base).map φ₁) ((ι X Y.base).map δ₁₂.base) w₂.fiber).symm.hom ≫
      pbEq hφ2 w₂.fiber ≫
      (P.map ((ι X Y.base).map φ₂).op.toLoc).toFunctor.map δ₂₃.fiber ≫
      (pbComp ((ι X Y.base).map φ₂) ((ι X Y.base).map δ₂₃.base) w₃.fiber).symm.hom ≫
      pbEq hφ23 w₃.fiber ≫ z =
    (P.map ((ι X Y.base).map φ₁).op.toLoc).toFunctor.map δ₁₃.fiber ≫
      (pbComp ((ι X Y.base).map φ₁) ((ι X Y.base).map δ₁₃.base) w₃.fiber).symm.hom ≫
      pbEq hφ13 w₃.fiber ≫ z := by
  subst δ₁₃
  let I := ι X Y.base
  let A : P.CoGrothendieck := ⟨I.obj w₁.base, w₁.fiber⟩
  let B : P.CoGrothendieck := ⟨I.obj w₂.base, w₂.fiber⟩
  let D : P.CoGrothendieck := ⟨I.obj w₃.base, w₃.fiber⟩
  let u : A ⟶ B := ⟨I.map δ₁₂.base, δ₁₂.fiber⟩
  let v : B ⟶ D := ⟨I.map δ₂₃.base, δ₂₃.fiber⟩
  let w : A ⟶ D := ⟨I.map (δ₁₂ ≫ δ₂₃).base, (δ₁₂ ≫ δ₂₃).fiber⟩
  -- The fibre law identifies the composite after including the base arrows.
  have hw : u ≫ v = w := by
    have hi : (I.op.toPseudofunctor.mapComp δ₂₃.base.op.toLoc δ₁₂.base.op.toLoc).hom =
        eqToHom (congrArg (fun f => f.op.toLoc) (I.map_comp δ₁₂.base δ₂₃.base)) :=
      Subsingleton.elim _ _
    change δ₁₂.fiber ≫ (P.map (I.map δ₁₂.base).op.toLoc).toFunctor.map δ₂₃.fiber =
      (δ₁₂ ≫ δ₂₃).fiber ≫
        (P.map₂ (I.op.toPseudofunctor.mapComp δ₂₃.base.op.toLoc δ₁₂.base.op.toLoc).hom ≫
          (P.mapComp (I.map δ₂₃.base).op.toLoc (I.map δ₁₂.base).op.toLoc).hom
        ).toNatTrans.app w₃.fiber at hF
    simp only [hi, PrelaxFunctor.map₂_eqToHom, Cat.Hom₂.comp_app, Cat.eqToHom_app] at hF
    let e := pbComp (I.map δ₁₂.base) (I.map δ₂₃.base) w₃.fiber
    let t := pbEq (I.map_comp δ₁₂.base δ₂₃.base) w₃.fiber
    change δ₁₂.fiber ≫ (P.map (I.map δ₁₂.base).op.toLoc).toFunctor.map δ₂₃.fiber =
      (δ₁₂ ≫ δ₂₃).fiber ≫ t ≫ e.hom at hF
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (I.map_comp δ₁₂.base δ₂₃.base).symm ?_
    change δ₁₂.fiber ≫ (P.map (I.map δ₁₂.base).op.toLoc).toFunctor.map δ₂₃.fiber ≫
      e.inv = (δ₁₂ ≫ δ₂₃).fiber ≫ t
    rw [← Category.assoc, hF, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]
  let p := (P.map (I.map φ₁).op.toLoc).toFunctor.obj w₁.fiber
  let T : P.CoGrothendieck := ⟨Y, p⟩
  -- Composition into an arrow over g is precisely pullback followed by transport.
  have step {L M : P.CoGrothendieck} (m : L ⟶ M)
      (f : Y ⟶ L.base) (g : Y ⟶ M.base) (h : f ≫ m.base = g)
      (s : p ⟶ (P.map f.op.toLoc).toFunctor.obj L.fiber) :
      (⟨g, s ≫ (P.map f.op.toLoc).toFunctor.map m.fiber ≫
        (pbComp f m.base M.fiber).symm.hom ≫ pbEq h M.fiber⟩ : T ⟶ M) =
        (⟨f, s⟩ : T ⟶ L) ≫ m := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ h.symm ?_
    simp only [categoryStruct_comp_fiber, Category.assoc]
    rfl
  have h₁₂ := step u (I.map φ₁) (I.map φ₂) hφ2 (𝟙 p)
  have h₁₃ := step w (I.map φ₁) (I.map φ₃) hφ13 (𝟙 p)
  let a := (P.map (I.map φ₁).op.toLoc).toFunctor.map u.fiber ≫
    (pbComp (I.map φ₁) u.base B.fiber).symm.hom ≫ pbEq hφ2 B.fiber
  let b := (P.map (I.map φ₂).op.toLoc).toFunctor.map v.fiber ≫
    (pbComp (I.map φ₂) v.base D.fiber).symm.hom ≫ pbEq hφ23 D.fiber
  let c := (P.map (I.map φ₁).op.toLoc).toFunctor.map w.fiber ≫
    (pbComp (I.map φ₁) w.base D.fiber).symm.hom ≫ pbEq hφ13 D.fiber
  have h₂₃ := step v (I.map φ₂) (I.map φ₃) hφ23 (𝟙 p ≫ a)
  rw [h₁₂, Category.assoc _ u v, hw, ← h₁₃] at h₂₃
  have hf := Pseudofunctor.CoGrothendieck.Hom.congr h₂₃
  change (𝟙 p ≫ a) ≫ b = (𝟙 p ≫ c) ≫ 𝟙 _ at hf
  rw [Category.comp_id, Category.id_comp, Category.id_comp] at hf
  simpa only [a, b, c, Category.assoc] using congrArg (fun e => e ≫ z) hf

set_option backward.isDefEq.respectTransparency false in
/-- The middle reassembly, with the compatibility morphisms, their base transports and the
pulled-back fibre objects as opaque data: pulling the composite of two descent-data
compatibility morphisms back along the transport of the base comparison is the pullback of
the composite compatibility morphism. -/
@[blueprint "HodgeAtoms.Stack.transportedHomComp_middle"]
theorem transportedHomComp_middle
    {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    {Y : X.CoGrothendieck} (q : Y ⟶ (⟨S, x⟩ : X.CoGrothendieck))
    (i₁ i₂ i₃ : R.arrows.category)
    (f₁ : Y ⟶ domainCartesianLift x i₁.obj.hom) (f₂ : Y ⟶ domainCartesianLift x i₂.obj.hom)
    (f₃ : Y ⟶ domainCartesianLift x i₃.obj.hom)
    (hf₁ : f₁.base ≫ i₁.obj.hom = q.base) (hf₂ : f₂.base ≫ i₂.obj.hom = q.base)
    (hf₃ : f₃.base ≫ i₃.obj.hom = q.base)
    (φ₁ : Y.fiber ⟶ (X.map f₁.base.op.toLoc).toFunctor.obj ((D.obj i₁).base))
    (φ₂ : Y.fiber ⟶ (X.map f₂.base.op.toLoc).toFunctor.obj ((D.obj i₂).base))
    (φ₃ : Y.fiber ⟶ (X.map f₃.base.op.toLoc).toFunctor.obj ((D.obj i₃).base))
    (δ₁₂ : ((totalStack P).map f₁.base.op.toLoc).toFunctor.obj (D.obj i₁) ⟶
      ((totalStack P).map f₂.base.op.toLoc).toFunctor.obj (D.obj i₂))
    (δ₂₃ : ((totalStack P).map f₂.base.op.toLoc).toFunctor.obj (D.obj i₂) ⟶
      ((totalStack P).map f₃.base.op.toLoc).toFunctor.obj (D.obj i₃))
    (δ₁₃ : ((totalStack P).map f₁.base.op.toLoc).toFunctor.obj (D.obj i₁) ⟶
      ((totalStack P).map f₃.base.op.toLoc).toFunctor.obj (D.obj i₃))
    (hδ₁₂ : δ₁₂ = D.hom q.base f₁.base f₂.base hf₁ hf₂)
    (hδ₂₃ : δ₂₃ = D.hom q.base f₂.base f₃.base hf₂ hf₃)
    (hδ₁₃ : δ₁₃ = D.hom q.base f₁.base f₃.base hf₁ hf₃)
    (hφ2 : (ι X Y.base).map φ₁ ≫ (ι X Y.base).map δ₁₂.base = (ι X Y.base).map φ₂)
    (hφ23 : (ι X Y.base).map φ₂ ≫ (ι X Y.base).map δ₂₃.base = (ι X Y.base).map φ₃)
    (hφ13 : (ι X Y.base).map φ₁ ≫ (ι X Y.base).map δ₁₃.base = (ι X Y.base).map φ₃)
    (hF : δ₁₂.fiber ≫
        (P.map ((ι X Y.base).map δ₁₂.base).op.toLoc).toFunctor.map δ₂₃.fiber =
      (δ₁₂ ≫ δ₂₃).fiber ≫
        (((ι X Y.base).op.toPseudofunctor.comp P).mapComp
          δ₂₃.base.op.toLoc δ₁₂.base.op.toLoc).hom.toNatTrans.app
          (((totalStack P).map f₃.base.op.toLoc).toFunctor.obj (D.obj i₃)).fiber)
    {Z : P.obj ⟨op Y⟩}
    (z : (P.map ((ι X Y.base).map φ₃).op.toLoc).toFunctor.obj
      ((P.map (cartesianLift (D.obj i₃).base f₃.base).op.toLoc).toFunctor.obj
        (D.obj i₃).fiber) ⟶ Z) :
    (P.map ((ι X Y.base).map φ₁).op.toLoc).toFunctor.map δ₁₂.fiber ≫
      (pbComp ((ι X Y.base).map φ₁) ((ι X Y.base).map δ₁₂.base)
        ((P.map (cartesianLift (D.obj i₂).base f₂.base).op.toLoc).toFunctor.obj
          (D.obj i₂).fiber)).symm.hom ≫
      pbEq hφ2 ((P.map (cartesianLift (D.obj i₂).base f₂.base).op.toLoc).toFunctor.obj
        (D.obj i₂).fiber) ≫
      (P.map ((ι X Y.base).map φ₂).op.toLoc).toFunctor.map δ₂₃.fiber ≫
      (pbComp ((ι X Y.base).map φ₂) ((ι X Y.base).map δ₂₃.base)
        ((P.map (cartesianLift (D.obj i₃).base f₃.base).op.toLoc).toFunctor.obj
          (D.obj i₃).fiber)).symm.hom ≫
      pbEq hφ23 ((P.map (cartesianLift (D.obj i₃).base f₃.base).op.toLoc).toFunctor.obj
        (D.obj i₃).fiber) ≫ z =
    (P.map ((ι X Y.base).map φ₁).op.toLoc).toFunctor.map δ₁₃.fiber ≫
      (pbComp ((ι X Y.base).map φ₁) ((ι X Y.base).map δ₁₃.base)
        ((P.map (cartesianLift (D.obj i₃).base f₃.base).op.toLoc).toFunctor.obj
          (D.obj i₃).fiber)).symm.hom ≫
      pbEq hφ13 ((P.map (cartesianLift (D.obj i₃).base f₃.base).op.toLoc).toFunctor.obj
        (D.obj i₃).fiber) ≫ z := by
  have hcomp : δ₁₂ ≫ δ₂₃ = δ₁₃ := by
    rw [hδ₁₂, hδ₂₃, hδ₁₃]
    exact D.hom_comp q.base f₁.base f₂.base f₃.base hf₁ hf₂ hf₃
  exact transportedHomComp_reassembly X P (Y := Y)
    ((totalStack P).map f₁.base.op.toLoc |>.toFunctor.obj (D.obj i₁))
    ((totalStack P).map f₂.base.op.toLoc |>.toFunctor.obj (D.obj i₂))
    ((totalStack P).map f₃.base.op.toLoc |>.toFunctor.obj (D.obj i₃))
    φ₁ φ₂ φ₃ δ₁₂ δ₂₃ δ₁₃ hφ2 hφ23 hφ13 hcomp hF z

end HodgeAtoms.Stack
