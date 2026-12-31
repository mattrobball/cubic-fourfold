module

public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_cocone_canonical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_post_square.api


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_normalize_labels

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open HodgeAtoms.Stack.TorsorCoconeDescent
theorem contact_cocone_pull {S : Scheme.{0}} {H : Grp (Over S)}
    (X : FppfSliceStack S) {J : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val}
    {B : CoherentGroupPresheafAction (yonedaGrp.obj H) J}
    (α : A.action ⟶ B.action) (Z : FppfSliceStack S) (U : B.action.Grothendieck ⥤ Z.val.Grothendieck)
    {I : Type*} [Category* I] (W : I ⥤ StackActionQuotientTotal H A)
    (D : I ⥤ Z.val.CoGrothendieck) (b : ∀ t, (W.obj t).base.base = (D.obj t).base)
    (V : I ⥤ StackActionQuotientTotal H B)
    (eV : V = W ⋙ stackActionQuotientTotalMap H α)
    (b' : ∀ t, (V.obj t).base.base = (D.obj t).base) :
    let z := fun t => (⟨op (D.obj t).base, (D.obj t).fiber⟩ : Z.val.Grothendieck)
    let R := fun t => SchemeActionLabels H ((torsorTotalSpace H).obj (V.obj t).base)
    (∃ k : ∀ t (l : R t), z t ⟶ U.obj ((V.obj t).fiber.val.obj l),
      (∀ t (l : R t),
        let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj (V.obj t).base).X := l.fiber.down.as
        HEq (k t l).base (s ≫ (V.obj t).base.fiber.π ≫ eqToHom (b' t)).op) ∧
      (∀ t {l r : R t} (a : l ⟶ r), k t l ≫ U.map ((V.obj t).fiber.val.map a) = k t r) ∧
      ∀ {t t' : I} (m : t ⟶ t') (l : R t),
        (⟨(D.map m).base.op, inv (D.map m).fiber⟩ : z t' ⟶ z t) ≫ k t l ≫
          U.map ((Functor.Fiber.fiberInclusion.map (V.map m).fiber).app l) =
        k t' ((schemeActionLabelsMap H ((torsorTotalSpace H).map (V.map m).base)).obj l)) →
    let K := Pseudofunctor.Grothendieck.map α ⋙ U
    let L := fun t => SchemeActionLabels H ((torsorTotalSpace H).obj (W.obj t).base)
    let E := fun (t : I) (l : L t) (x : A.action.obj ⟨l.base⟩) =>
      (⟨l.base,x⟩ : A.action.Grothendieck) = (W.obj t).fiber.val.obj l
    ∃ χ : ∀ t (l : L t) (x : A.action.obj ⟨l.base⟩), E t l x →
          (z t ⟶ K.obj ⟨l.base,x⟩),
      (∀ t (l : L t) x (hx : E t l x),
        let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj (W.obj t).base).X := l.fiber.down.as
        HEq (χ t l x hx).base (s ≫ (W.obj t).base.fiber.π ≫ eqToHom (b t)).op) ∧
      ∀ {t t' : I} (m : t ⟶ t') (l : L t) (r : L t')
        (a : r ⟶ (schemeActionLabelsMap H ((torsorTotalSpace H).map (W.map m).base)).obj l)
        x (hx : E t' r x) y (hy : E t l y),
        ∃ f : (⟨r.base,x⟩ : A.action.Grothendieck) ⟶ ⟨l.base,y⟩, f.base = a.base ∧
          χ t' r x hx ≫ K.map f =
            (⟨(D.map m).base.op, inv (D.map m).fiber⟩ : z t' ⟶ z t) ≫ χ t l y hy := by
  subst V
  intro z R hk K L
  refine contact_normalize_labels X Z A W D b K ?_
  obtain ⟨k, hb, hl, hm⟩ := hk
  let e := fun t (l : L t) => congrArg U.obj (stackActionQuotientTotalMap_obj_val H α (W.obj t) l)
  refine ⟨fun t l => k t l ≫ eqToHom (e t l), ?_, ?_⟩
  · intro t l s
    change HEq ((k t l).base ≫ (eqToHom (e t l)).base) _
    rw [groth_eqToHom_base]
    exact (comp_eqToHom_heq _ _).trans (hb t l)
  · intro t t' m l r a
    exact contact_cocone_post_square α (W.map m) l U
      (⟨(D.map m).base.op, inv (D.map m).fiber⟩ : z t' ⟶ z t) r a
      (k t' r) (k t l) ((hl t' a).trans (hm m l).symm)


end HodgeAtoms.Stack
