module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.is_coarse_image_weight
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.is_coarse_image_weight

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A coarse image weight is positive and equals the degree over the image of the induced map on the selected coarse space. -/
@[blueprint "is_coarse_image_weight_iff"]
theorem isCoarseImageWeight_iff {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    (hDbase : D.base = Spec (CommRingCat.of K))
    {MX : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
      (Spec (CommRingCat.of K)))}
    {πX : StackOver.Hom X (StackOver.ofAlgSpace MX)}
    {qMX : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left ⟶
      yoneda.obj D.base}
    (hqMX : qMX ≫ yoneda.map (eqToHom hDbase) = MX.hom.hom)
    {X' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX' : X' ⟶ D.space) (hX' : D.IsGood sX')
    {αX : (StacksBridge.spaceRestriction D.site D.base D.base_mem
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj MX.left) qMX).toFunctor ≅ X'}
    (W : IntegralClosedSubstack X) (m : ℚ) :
    isCoarseImageWeight (πX := πX) (αX := αX) D hDbase hqMX sX' hX' W m ↔
      0 < m ∧
      ∃ j : (selectedCoarseDenseAffineOpen X W).1.left ⟶ MX.left,
        j ≫ MX.hom = (selectedCoarseDenseAffineOpen X W).1.hom ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((selectedCoarseDenseAffineOpen X W).2.1.left.vcomp (ofPresheafHom j.hom))
          ((W.W.inclusionOver X).left.vcomp πX.left)) ∧
        ∃ hGood : D.IsGood ((StacksBridge.spaceRestrictionMap j.hom rfl ≫ αX.hom) ≫ sX'),
        ∃ Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem
            (StacksBridge.spaceRestriction D.site D.base D.base_mem
              (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.toPresheaf.obj
                (selectedCoarseDenseAffineOpen X W).1.left) (j.hom ≫ qMX)).toFunctor,
          Z.subspace = ⊤ ∧
          m = (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D
            ((StacksBridge.spaceRestrictionMap j.hom rfl ≫ αX.hom) ≫ sX') sX' hGood hX'
            (StacksBridge.spaceRestrictionMap j.hom rfl ≫ αX.hom) Z : ℚ) :=
  by rfl

end HodgeAtoms.Stack
