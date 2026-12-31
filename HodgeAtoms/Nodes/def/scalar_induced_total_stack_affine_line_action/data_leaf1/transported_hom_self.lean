module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.transported_hom
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe vc uc v u

open Pseudofunctor.CoGrothendieck

/-! Helper steps for the self-compatibility proof. -/

set_option backward.isDefEq.respectTransparency false in
/-- For an object `w` of the restricted contravariant Grothendieck category and an arrow
`a` into its restricted base with `a ≫ (ι X S).map ((𝟙 w).base) = a`: the fibre component of
the identity `𝟙 w` (the inverse unit component, not an identity of the fibre category), pulled
back along `a`, composed with the inverse composition comparison for `a` and the identity base
arrow and transported along the right-unit equality, is the identity of the pullback of
`w.fiber` along `a`. -/
@[blueprint "transported_hom_self_identity_fiber"]
private theorem transportedHomSelfIdentityFiber {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} {Y : X.CoGrothendieck}
    (w : Pseudofunctor.CoGrothendieck ((ι X S).op.toPseudofunctor.comp P))
    (a : Y ⟶ (ι X S).obj w.base)
    (h : a ≫ (ι X S).map ((𝟙 w : w ⟶ w).base) = a) :
    (P.map a.op.toLoc).toFunctor.map (𝟙 w : w ⟶ w).fiber ≫
      (pbComp a ((ι X S).map ((𝟙 w : w ⟶ w).base)) w.fiber).symm.hom ≫
      pbEq h w.fiber = 𝟙 ((P.map a.op.toLoc).toFunctor.obj w.fiber) := by
  have hb : (𝟙 w : w ⟶ w).base = 𝟙 w.base := by simp
  have hu : (ι X S).map ((𝟙 w : w ⟶ w).base) = 𝟙 ((ι X S).obj w.base) := by
    rw [hb]
    exact (ι X S).map_id _
  have hf : (𝟙 w : w ⟶ w).fiber =
      (((ι X S).op.toPseudofunctor.comp P).mapId ⟨op w.base⟩).inv.toNatTrans.app w.fiber := by
    simp
  have key : ∀ {c : Pseudofunctor.CoGrothendieck X} {Y' : Pseudofunctor.CoGrothendieck X}
      (a' : Y' ⟶ c) (p : P.obj ⟨op c⟩),
      (P.map a'.op.toLoc).toFunctor.map ((P.mapId ⟨op c⟩).inv.toNatTrans.app p) ≫
        (pbComp a' (𝟙 c) p).symm.hom ≫ pbEq (Category.comp_id a') p =
      𝟙 ((P.map a'.op.toLoc).toFunctor.obj p) := by
    intro c Y' a' p
    rw [P.whiskerRight_mapId_inv_app]
    simp [pbComp, pbEq, Bicategory.Strict.leftUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom]
  have key2 : ∀ {c : Pseudofunctor.CoGrothendieck X} {Y' : Pseudofunctor.CoGrothendieck X}
      (a' : Y' ⟶ c) (u : c ⟶ c) (hu2 : u = 𝟙 c) (p : P.obj ⟨op c⟩)
      (ψ : p ⟶ (P.map u.op.toLoc).toFunctor.obj p)
      (hψ : ψ ≫ eqToHom (congrArg (fun f => (P.map f.op.toLoc).toFunctor.obj p) hu2) =
        (P.mapId ⟨op c⟩).inv.toNatTrans.app p)
      (h2 : a' ≫ u = a'),
      (P.map a'.op.toLoc).toFunctor.map ψ ≫ (pbComp a' u p).symm.hom ≫ pbEq h2 p =
        𝟙 ((P.map a'.op.toLoc).toFunctor.obj p) := by
    intro c Y' a' u hu2 p ψ hψ h2
    subst hu2
    have hψ' : ψ = (P.mapId ⟨op c⟩).inv.toNatTrans.app p := by
      simpa using hψ
    rw [hψ']
    exact key a' p
  have hψ : (𝟙 w : w ⟶ w).fiber ≫
      eqToHom (show (P.map (((ι X S).map ((𝟙 w : w ⟶ w).base)).op.toLoc)).toFunctor.obj w.fiber =
          (P.map ((𝟙 ((ι X S).obj w.base)).op.toLoc)).toFunctor.obj w.fiber from by rw [hu]) =
      (P.mapId ((ι X S).op.toPseudofunctor.obj ⟨op w.base⟩)).inv.toNatTrans.app w.fiber := by
    rw [hf]
    simp [Pseudofunctor.comp_mapId, PrelaxFunctor.map₂_eqToHom]
  exact key2 a ((ι X S).map ((𝟙 w : w ⟶ w).base)) hu w.fiber (𝟙 w : w ⟶ w).fiber hψ h

/-- Equality transport between two composite pullbacks is inverse to the reverse comparison. -/
@[blueprint "transported_hom_self_comparison_cancel"]
private theorem transportedHomSelfComparisonCancel {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {a b b' c : X.CoGrothendieck} (f : a ⟶ b) (u : b ⟶ c)
    (f' : a ⟶ b') (u' : b' ⟶ c) (h : f ≫ u = f' ≫ u')
    (p : P.obj ⟨op c⟩)
    (m : (P.map f'.op.toLoc).toFunctor.obj ((P.map u'.op.toLoc).toFunctor.obj p) ⟶
      (P.map f'.op.toLoc).toFunctor.obj ((P.map u'.op.toLoc).toFunctor.obj p))
    (hm : m = 𝟙 _) :
    (pbComp f u p).symm.hom ≫ pbEq h p ≫ (pbComp f' u' p).hom ≫
      m ≫ (pbComp f' u' p).symm.hom ≫ pbEq h.symm p ≫ (pbComp f u p).hom = 𝟙 _ := by
  rw [hm]
  simp only [Category.id_comp]
  have hBF : pbEq h p ≫ pbEq h.symm p = 𝟙 _ := by
    simp only [pbEq, eqToHom_trans]
    exact eqToHom_refl _ _
  have hBFG : pbEq h p ≫ pbEq h.symm p ≫ (pbComp f u p).hom = (pbComp f u p).hom := by
    rw [← Category.assoc, hBF, Category.id_comp]
  have hCE : (pbComp f' u' p).hom ≫ (pbComp f' u' p).symm.hom ≫
      pbEq h.symm p ≫ (pbComp f u p).hom = pbEq h.symm p ≫ (pbComp f u p).hom :=
    Iso.hom_inv_id_assoc _ _
  rw [hCE, hBFG]
  exact Iso.inv_hom_id (pbComp f u p)

set_option backward.isDefEq.respectTransparency false in
/-- Self-compatibility of the transported morphism is the identity. -/
@[blueprint "transported_hom_self"]
theorem transportedHomSelf {C : Type uc} [Category.{vc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (D : (totalStack P).DescentData (fun (f : R.arrows.category) ↦ f.obj.hom))
    (x : X.obj ⟨op S⟩)
    (e : (X.toDescentData (fun (f : R.arrows.category) ↦ f.obj.hom)).obj x ≅
      (Pseudofunctor.StrongTrans.mapDescentData (totalStackProj P) (fun (f : R.arrows.category) ↦ f.obj.hom)).obj D)
    {Y : X.CoGrothendieck} (q : Y ⟶ (⟨S, x⟩ : X.CoGrothendieck))
    (i : R.arrows.category)
    (g : Y ⟶ domainCartesianLift x i.obj.hom) (hg : g ≫ cartesianLift x i.obj.hom = q) :
    transportedHom X P R D x e Y q i i g g hg hg = 𝟙 _ := by
  have hcomp : g.base ≫ i.obj.hom = q.base :=
    congrArg Pseudofunctor.CoGrothendieck.Hom.base hg
  have hD' (h₁ h₂ : g.base ≫ i.obj.hom = q.base) :
      D.hom q.base g.base g.base h₁ h₂ = 𝟙 _ := by
    rw [Subsingleton.elim h₁ hcomp, Subsingleton.elim h₂ hcomp]
    exact CategoryTheory.Pseudofunctor.DescentData.hom_self D q.base g.base hcomp
  simp (config := { zeta := false, zetaDelta := false }) only [transportedHom]
  extract_lets (config := { onlyGivenNames := true }) hproof δ hδdef phi hphiDef hphi hfac hpsi hphi2
  clear_value (hδ : δ = D.hom q.base g.base g.base hproof hproof) hδdef hphi hphi2
  have hD : δ = 𝟙 _ := by
    rw [hδdef]
    exact hD' hproof hproof
  cases hD
  let w : Pseudofunctor.CoGrothendieck ((ι X Y.base).op.toPseudofunctor.comp P) :=
    ((totalStack P).map g.base.op.toLoc).toFunctor.obj (D.obj i)
  have hbaseId : (𝟙 w : w ⟶ w).base = 𝟙 _ := rfl
  have hmapId : (ι X Y.base).map (𝟙 w.base) = 𝟙 ((ι X Y.base).obj w.base) :=
    (ι X Y.base).map_id _
  let α := (ι X Y.base).map phi
  have hphi2refl : α ≫ (ι X Y.base).map ((𝟙 w : w ⟶ w).base) = α := by
    erw [hbaseId, hmapId, Category.comp_id]
  have hphi2eq : hphi2 = hphi2refl := Subsingleton.elim _ _
  rw [hphi2eq]
  simp only [transportedObj]
  have hmid := transportedHomSelfIdentityFiber X P w α hphi2refl
  change (P.map α.op.toLoc).toFunctor.map (𝟙 w : w ⟶ w).fiber ≫
      (pbComp α ((ι X Y.base).map ((𝟙 w : w ⟶ w).base))
        ((P.map (cartesianLift (D.obj i).base g.base).op.toLoc).toFunctor.obj (D.obj i).fiber)).symm.hom ≫
      pbEq hphi2refl ((P.map (cartesianLift (D.obj i).base g.base).op.toLoc).toFunctor.obj (D.obj i).fiber) =
        𝟙 _ at hmid
  have hmTarget :
      (P.map ((ι X Y.base).map phi).op.toLoc).toFunctor.map
          (𝟙 w : w ⟶ w).fiber ≫
        (pbComp ((ι X Y.base).map phi)
          ((ι X Y.base).map
            (𝟙 w : w ⟶ w).base)
          ((P.map (cartesianLift (D.obj i).base g.base).op.toLoc).toFunctor.obj (D.obj i).fiber)).symm.hom ≫
        pbEq hphi2refl ((P.map (cartesianLift (D.obj i).base g.base).op.toLoc).toFunctor.obj (D.obj i).fiber) =
          𝟙 _ := by
    simpa only [α, w] using hmid
  simpa only [w, Category.assoc] using transportedHomSelfComparisonCancel X P g ((ι X i.obj.left).map (e.hom.hom i))
    ((ι X Y.base).map phi) (cartesianLift (D.obj i).base g.base) hpsi (D.obj i).fiber
    ((P.map ((ι X Y.base).map phi).op.toLoc).toFunctor.map
        (𝟙 w : w ⟶ w).fiber ≫
      (pbComp ((ι X Y.base).map phi)
        ((ι X Y.base).map
          (𝟙 w : w ⟶ w).base)
        ((P.map (cartesianLift (D.obj i).base g.base).op.toLoc).toFunctor.obj (D.obj i).fiber)).symm.hom ≫
      pbEq hphi2refl ((P.map (cartesianLift (D.obj i).base g.base).op.toLoc).toFunctor.obj (D.obj i).fiber))
    hmTarget

end HodgeAtoms.Stack
