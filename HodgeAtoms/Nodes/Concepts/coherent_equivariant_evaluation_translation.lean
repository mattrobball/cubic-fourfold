module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport_is_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The comparison is the actual image of the group-labelled translation
arrow on the source, with its endpoints identified by the restriction of the action. -/
@[blueprint "coherent_equivariant_evaluation_translation"]
def coherentEquivariantEvaluationTranslation {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Q : Mod (Over S) G.X) (U : Over S) (g : U ⟶ G.X) (s : U ⟶ Q.X)
    (f : CoherentEquivariantMaps G A Q) :
    let k := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    let a : k ⟶ k := ⟨𝟙 (op U), g⟩
    let h : A.action.obj ⟨k⟩ = F.obj ⟨op U⟩ :=
      congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩)
        A.restrict
    let act := (eqToHom h.symm).toFunctor ⋙ (A.action.map a.toLoc).toFunctor ⋙ (eqToHom h).toFunctor
    act.obj (coherentEquivariantMap_at G A Q U s f) ≅
      coherentEquivariantMap_at G A Q U (g • s) f := by
  intro k a h act
  let x : SchemeActionLabels G Q := ⟨k, ⟨⟨s⟩⟩⟩
  let y : SchemeActionLabels G Q := ⟨k, ⟨⟨g • s⟩⟩⟩
  let w : x ⟶ y := ⟨a, Discrete.eqToHom (by
    change g • (𝟙 U ≫ s) = g • s
    rw [Category.id_comp])⟩
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  have : IsIso a :=
    (Grothendieck.isoMk (X := k) (Y := k) (Iso.refl (op U)) (asIso a.fiber)).isIso_hom
  have iw : IsIso w.fiber := ⟨⟨Discrete.eqToHom (Discrete.eq_of_hom w.fiber).symm,
    Discrete.hom_eq, Discrete.hom_eq⟩⟩
  have : IsIso w :=
    (Grothendieck.isoMk (X := x) (Y := y) (asIso a) (@asIso _ _ _ _ w.fiber iw)).isIso_hom
  let m := markedGrothendieckTransport f.val b f.property w
  have im : IsIso m := markedGrothendieckTransportIsIso f.val b f.property w
  have move {C₁ C₂ D D' : Cat.{u, u + 1}} (hx : C₁ = D) (hy : C₂ = D) (e : D = D')
      (T : D ⥤ D) (X : C₁) (Y : C₂)
      (v : T.obj ((eqToHom hx).toFunctor.obj X) ≅ (eqToHom hy).toFunctor.obj Y) :
      ((eqToHom e.symm).toFunctor ⋙ T ⋙ (eqToHom e).toFunctor).obj
        ((eqToHom (hx.trans e)).toFunctor.obj X) ≅ (eqToHom (hy.trans e)).toFunctor.obj Y := by
    subst C₁
    subst C₂
    subst D'
    exact v
  exact move (congrArg (fun c => A.action.obj ⟨c⟩) (Functor.congr_obj f.property x))
    (congrArg (fun c => A.action.obj ⟨c⟩) (Functor.congr_obj f.property y)) h
    (A.action.map a.toLoc).toFunctor (f.val.obj x).fiber (f.val.obj y).fiber (@asIso _ _ _ _ m im)

end HodgeAtoms.Stack
