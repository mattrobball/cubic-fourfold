module

public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_pull

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open HodgeAtoms.Stack.TorsorCoconeDescent
theorem contact_cocone_raw {S : Scheme.{0}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
    (d : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val)
    (hd : IsTorsorQuotientCoconeEvaluation ρ X Z A c d) :
    let B := A.restrictGroup (yonedaGrp.map ρ)
    let P := stackActionQuotientSlicePresentation H X B
    let W := P.2.val.functor
    let D := Pseudofunctor.CoGrothendieck.map d
    let α := CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := A) (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c
    let K := Pseudofunctor.Grothendieck.map α ⋙ coconeForgetLabels ρ Z
    let L := fun t => SchemeActionLabels H ((torsorTotalSpace H).obj (W.obj t).base)
    let z := fun t => (⟨op (D.obj t).base, (D.obj t).fiber⟩ : Z.val.Grothendieck)
    let E := fun (t : P.1.CoGrothendieck) (l : L t) (x : B.action.obj ⟨l.base⟩) =>
      (⟨l.base,x⟩ : B.action.Grothendieck) = (W.obj t).fiber.val.obj l
    ∃ χ : ∀ t (l : L t) (x : B.action.obj ⟨l.base⟩), E t l x →
          (z t ⟶ K.obj ⟨l.base,x⟩),
      (∀ t (l : L t) x (hx : E t l x),
        let s : l.base.base.unop ⟶ ((torsorTotalSpace H).obj (W.obj t).base).X := l.fiber.down.as
        HEq (χ t l x hx).base (s ≫ (W.obj t).base.fiber.π ≫ eqToHom (Functor.congr_obj P.2.property t)).op) ∧
      ∀ {t t' : P.1.CoGrothendieck} (m : t ⟶ t') (l : L t) (r : L t')
        (a : r ⟶ (schemeActionLabelsMap H ((torsorTotalSpace H).map (W.map m).base)).obj l)
        x (hx : E t' r x) y (hy : E t l y),
        ∃ f : (⟨r.base,x⟩ : B.action.Grothendieck) ⟶ ⟨l.base,y⟩, f.base = a.base ∧
          χ t' r x hx ≫ K.map f =
            (⟨(D.map m).base.op, inv (D.map m).fiber⟩ : z t' ⟶ z t) ≫ χ t l y hy := by
  intro B P W D α K L z
  exact contact_cocone_pull X α Z (coconeForgetLabels ρ Z) W D
    (fun t => Functor.congr_obj P.2.property t) (coconePost ρ X Z A c) rfl
    (fun t => Functor.congr_obj P.2.property t)
    ((isTorsorQuotientCoconeEvaluation_coconePost_iff ρ X Z A c d).mp hd)

end HodgeAtoms.Stack
