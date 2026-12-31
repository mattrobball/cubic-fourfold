module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.finite_extension_conjugate_tensor_reduced
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_conjugate_separable
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_purely_inseparable_descent

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The tensor product of the residue field at a point over the generic point of the
selected coarse open with an algebraic closure of the residue field at the generic
point is reduced: over `Spec Ω` the generic gerbe is étale (Stacks Project Tags 06QK,
0DUT, 06QI, 06QJ, 0CJ1), so the pulled-back atlas has reduced stalks at points over the
generic point, and these stalks are the localizations of the tensor product at its
maximal ideals. This is a step of `coarseGenericPullbackResidueSeparable_of_generic`. -/
@[blueprint "stack_coarse_generic_pullback_tensor_reduced"]
theorem coarseGenericPullbackTensorReduced_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ (q : Q) (hqψ : ψ q = genericPoint V),
        letI : Algebra ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
          ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom).toAlgebra
        Module.Finite ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) →
        IsReduced (TensorProduct ↥(V.residueField (genericPoint V))
          ↥(Q.residueField q)
          (AlgebraicClosure ↥(V.residueField (genericPoint V)))) := by
  classical
  dsimp only
  intro Q aQ ψ hpb q hqψ hfin
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  letI : Algebra ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
    ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom).toAlgebra
  haveI : Module.Finite ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) := hfin
  exact isReduced_tensorProduct_algebraicClosure_of_conjugate_separable
    (K := ↥(V.residueField (genericPoint V)))
    (L := ↥(Q.residueField q))
    (coarseGenericPullback_conjugate_separable X W U t hEtale Q aQ ψ hpb q hqψ)
    (coarseGenericPullbackPurelyInseparableDescent_of_generic X W U t hEtale Q aQ ψ hpb q hqψ)

end HodgeAtoms.Stack
