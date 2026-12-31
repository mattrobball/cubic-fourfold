module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_fixed

public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating an equivariant inclusion of a trivial action after forgetting
labels gives a fixed point of the target scheme. -/
theorem bigJFixed_identity_evaluation {S : Scheme.{0}} (G : Grp (Over S))
    (Y : Over S) [ModObj G.X Y] (F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) H)
    (f : (trivialCoherentAction (yonedaGrp.obj G) F).action ⟶ A.action)
    (ev : A.action ⟶ (schemeActionPoints G Y ⋙ discreteCat.{0,1}).toPseudofunctor')
    (U : Over S) (z : F.obj ⟨op U⟩) (g : U ⟶ G.X) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let p : F ⟶ H := (trivialCoherentAction (yonedaGrp.obj G) F).restrict ▸
      A.restrict ▸ J.whiskerLeft f
    let y := (p.app ⟨op U⟩).toFunctor.obj z
    let e := congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => P.obj ⟨op U⟩)
      A.restrict.symm
    let x : U ⟶ Y := ((ev.app (J.obj ⟨op U⟩)).toFunctor.obj ((eqToHom e).toFunctor.obj y)).down.as
    g • x = x := by
  intro J p y e x
  have move {F₁ F₂ H₁ H₂ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
      (a : F₁ = F₂) (b : H₁ = H₂) (q : F₁ ⟶ H₁) (w : F₂.obj ⟨op U⟩) :
      let obj := fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => P.obj ⟨op U⟩
      (eqToHom (congrArg obj b.symm)).toFunctor.obj
        (((a ▸ b ▸ q : F₂ ⟶ H₂).app ⟨op U⟩).toFunctor.obj w) =
      (q.app ⟨op U⟩).toFunctor.obj ((eqToHom (congrArg obj a.symm)).toFunctor.obj w) := by
    subst F₂ H₂
    rfl
  have h := move (trivialCoherentAction (yonedaGrp.obj G) F).restrict A.restrict
    (J.whiskerLeft f) z
  let z' := (eqToHom (congrArg (fun P : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => P.obj ⟨op U⟩)
    (trivialCoherentAction (yonedaGrp.obj G) F).restrict.symm)).toFunctor.obj z
  have hx : x = (((f ≫ ev).app (J.obj ⟨op U⟩)).toFunctor.obj z').down.as :=
    congrArg (fun w => ((ev.app (J.obj ⟨op U⟩)).toFunctor.obj w).down.as) h
  rw [hx]
  exact bigJFixed_label_fixed G Y F (f ≫ ev) U z' g

end HodgeAtoms
