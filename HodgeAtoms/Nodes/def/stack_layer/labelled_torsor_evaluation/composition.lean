module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
universe u
variable {S : Scheme.{u}} {G : Grp (Over S)}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)

/-- Composition of comparisons of labelled points, evaluated on an equivariant
map and its restriction. -/
theorem labelledEvaluation_comp {Q R : Mod (Over S) G.X} (r : Q ⟶ R)
    (x : CoherentEquivariantMaps G A R)
    {o l : SchemeActionLabels G R} {j k : SchemeActionLabels G Q}
    (ho : Limits.IsInitial o) (a : o ⟶ (schemeActionLabelsMap G r).obj j)
    (b : j ⟶ k) (c : o ⟶ l) (h : (schemeActionLabelsMap G r).obj k = l)
    (e : ((coherentEquivariantMapsPrecomp G A r).obj x).val.obj k = x.val.obj l) :
    x.val.map c = x.val.map a ≫
      ((coherentEquivariantMapsPrecomp G A r).obj x).val.map b ≫ eqToHom e := by
  let v := (schemeActionLabelsMap G r).map b
  have hm := ho.hom_ext c (a ≫ v ≫ eqToHom h)
  exact (congrArg x.val.map hm).trans ((x.val.map_comp a (v ≫ eqToHom h)).trans
    (congrArg (x.val.map a ≫ ·) ((x.val.map_comp v (eqToHom h)).trans
      (congrArg (x.val.map v ≫ ·) (eqToHom_map x.val h)))))

end HodgeAtoms.Stack
