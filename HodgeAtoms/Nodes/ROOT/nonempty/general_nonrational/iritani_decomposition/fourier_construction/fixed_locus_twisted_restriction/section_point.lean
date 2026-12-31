module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A pulled section of a component gives exactly the object of the
pulled composite section in every fibre. -/
theorem pulledCurveSection_piece_point {D L C Q : StackInGroupoids.{0}}
    {π : StackInGroupoids.Hom C D} {πL : StackInGroupoids.Hom L D}
    (p : StackInGroupoids.Hom Q D) (σ : StackInGroupoids.Hom D L)
    (d : Cell(D,D; Pseudofunctor.StrongTrans.id D.toSchPseudofunctor, σ.vcomp πL))
    (l : StackInGroupoids.Hom L C) (o : Cell(L,D; πL, l.vcomp π))
    (T : Scheme.{0}) (z : Q.toSchPseudofunctor.obj ⟨Opposite.op T⟩) :
    let c := d ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) σ o ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) σ l π).symm
    (((pulledCurveSection p σ d).vcomp (pulledCurvePiece p l o)).app
      ⟨Opposite.op T⟩).toFunctor.obj z =
      ((pulledCurveSection p (σ.vcomp l) c).app ⟨Opposite.op T⟩).toFunctor.obj z := by
  intro c
  let b := LocallyDiscrete.mk (Opposite.op T)
  let u := (p.app b).toFunctor.obj z
  let v := (σ.app b).toFunctor.obj u
  let w := (l.app b).toFunctor.obj v
  let a := (((pulledCurveSection p σ d).vcomp (pulledCurvePiece p l o)).app b).toFunctor.obj z
  let a' := ((pulledCurveSection p (σ.vcomp l) c).app b).toFunctor.obj z
  refine congrArg (fun i : u ≅ (π.app b).toFunctor.obj w =>
    (⟨z,w,i⟩ : CategoricalPullback (p.app b).toFunctor (π.app b).toFunctor))
    (show a.iso = a'.iso from ?_)
  apply Iso.ext
  change ((𝟙 u ≫ 𝟙 u ≫ (d.hom.as.app b).toNatTrans.app u ≫ 𝟙 _) ≫
    (o.hom.as.app b).toNatTrans.app v ≫ 𝟙 _) =
    𝟙 u ≫ 𝟙 u ≫ ((d.hom.as.app b).toNatTrans.app u ≫
      (o.hom.as.app b).toNatTrans.app v ≫ 𝟙 _) ≫ 𝟙 _
  simp only [Category.id_comp]
  refine Eq.trans ?_ (Category.comp_id _).symm
  exact congrArg (· ≫ (o.hom.as.app b).toNatTrans.app v ≫ 𝟙 _)
    (Category.comp_id ((d.hom.as.app b).toNatTrans.app u))
end HodgeAtoms.Stack
