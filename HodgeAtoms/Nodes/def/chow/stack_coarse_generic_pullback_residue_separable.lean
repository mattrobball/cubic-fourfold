module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_tensor_reduced
import StacksFrontier.RingTheory.GeometricallyReduced.TFAE
import StacksFrontier.RingTheory.GeometricallyReduced.Basic
import TauCeti.FieldTheory.Separable.GeometricallyReduced
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The residue field at a point over the generic point of the selected coarse open is
a separable extension of the residue field at the generic point, given finiteness: its
tensor product with an algebraic closure is reduced
(`coarseGenericPullbackTensorReduced_of_generic`), so it is geometrically reduced over
the base field (Stacks Project Tag 030V), and a finite algebraic separably generated
extension is separable. This is a step of `coarseGenericPullbackEtaleAt_of_generic`. -/
@[blueprint "stack_coarse_generic_pullback_residue_separable"]
theorem coarseGenericPullbackResidueSeparable_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ (q : Q) (hqψ : ψ q = genericPoint V),
        letI : Algebra ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
          ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom).toAlgebra
        Module.Finite ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) →
        Algebra.IsSeparable ↥(V.residueField (genericPoint V))
          ↥(Q.residueField q) := by
  classical
  dsimp only
  intro Q aQ ψ hpb q hqψ hfin
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  letI : Algebra ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
    ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom).toAlgebra
  haveI : Module.Finite ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
    hfin
  have hred : _root_.IsReduced (TensorProduct ↥(V.residueField (genericPoint V))
      ↥(Q.residueField q)
      (AlgebraicClosure ↥(V.residueField (genericPoint V)))) :=
    coarseGenericPullbackTensorReduced_of_generic X W U t hEtale Q aQ ψ hpb q hqψ
      hfin
  haveI := hred
  have hred' : _root_.IsReduced (TensorProduct ↥(V.residueField (genericPoint V))
      (AlgebraicClosure ↥(V.residueField (genericPoint V)))
      ↥(Q.residueField q)) :=
    isReduced_of_injective
      (Algebra.TensorProduct.comm ↥(V.residueField (genericPoint V))
        (AlgebraicClosure ↥(V.residueField (genericPoint V)))
        ↥(Q.residueField q)).toRingHom
      (Algebra.TensorProduct.comm ↥(V.residueField (genericPoint V))
        (AlgebraicClosure ↥(V.residueField (genericPoint V)))
        ↥(Q.residueField q)).injective
  have hgeo : Algebra.IsGeometricallyReduced
      ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
    ((Stacks.Algebra.isGeometricallyReduced_tfae ↥(V.residueField (genericPoint V))
      (ringExpChar ↥(V.residueField (genericPoint V))) ↥(Q.residueField q)
      (perfectClosure ↥(V.residueField (genericPoint V))
        (AlgebraicClosure ↥(V.residueField (genericPoint V))))
      (AlgebraicClosure ↥(V.residueField (genericPoint V)))).out 4 6
      (by rfl) (by rfl)).mp hred'
  have hsepgen : Algebra.IsSeparablyGenerated
      ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
    (TauCeti.isGeometricallyReduced_iff_isSeparablyGenerated _ _).mp hgeo
  exact (Algebra.isSeparable_iff_isSeparablyGenerated_and_isAlgebraic _ _).mpr
    ⟨hsepgen, inferInstance⟩

end HodgeAtoms.Stack
