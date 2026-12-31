module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_stalk_isField_of_generic
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_residue_finiteSeparable_of_generic
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_chart_lfp_of_generic
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.AtPointCriteria
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Any scheme map to the selected coarse open `V` that factors the coarse
image of the atlas restriction on an open neighbourhood of `u` and sends the
point above `u` to the generic point of `V` is étale at that point. Over
`Spec K` the generic gerbe is étale (Stacks Project Tags 06QK, 0DUT, 06QI,
06QJ, 0CJ1), so the base-changed atlas is étale over `K`; localizing at the
generic point preserves the local rings at points above it. This is step 2 of
`exists_etaleCoarseChartMap_of_generic`. -/
@[blueprint "stack_coarse_generic_chart_etaleAt_of_generic"]
theorem coarseGenericChartEtaleAt_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (u : U)
    (hu : StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) u = ξ) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let w := (t.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    ∀ (U' : Scheme.{u}) (j : U' ⟶ U) (u' : U') (φ : U' ⟶ V),
      j u' = u → φ u' = genericPoint V → IsOpenImmersion j →
      c.2.2.2.1.app (op U') φ = pt c.1.left.obj
        ((c.2.1.left.app (.mk (op U'))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj w)) →
      Stacks.AlgebraicGeometry.EtaleAt φ u' := by
  classical
  dsimp only
  intro U' j u' φ hju hφu' hj hchart
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let w := (t.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  haveI : IsOpenImmersion j := hj
  haveI hlfp : LocallyOfFinitePresentation φ :=
    coarseGenericChartLfp_of_generic X W U t hEtale
      U' j φ hj hchart
  have hstalk : IsField ↥(U'.presheaf.stalk u') :=
    coarseGenericStalkIsField_of_generic X W ξ U t hEtale hSurj hclosure u hu
      U' j u' hju hj
  letI : Algebra ↥(V.residueField (φ u')) ↥(U'.residueField u') :=
    (φ.residueFieldMap u').hom.toAlgebra
  obtain ⟨hfin, hsep⟩ :=
    coarseGenericResidueFiniteSeparable_of_generic X W ξ U t hEtale hSurj
      hclosure u hu U' j u' φ hju hφu' hj hchart
  have hsrcField : IsField ↥(V.presheaf.stalk (φ u')) := by
    rw [hφu']
    exact Stacks.AlgebraicGeometry.isField_stalk_genericPoint V
  have h7 : (φ.stalkMap u').hom.Flat ∧
      Ideal.map (φ.stalkMap u').hom
        (IsLocalRing.maximalIdeal ↥(V.presheaf.stalk (φ u'))) =
        IsLocalRing.maximalIdeal ↥(U'.presheaf.stalk u') ∧
        Module.Finite ↥(V.residueField (φ u')) ↥(U'.residueField u') ∧
        Algebra.IsSeparable ↥(V.residueField (φ u')) ↥(U'.residueField u') := by
    refine ⟨?_, ?_, hfin, hsep⟩
    · exact RingHom.Flat.of_isField hsrcField _
    · rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hsrcField,
        IsLocalRing.isField_iff_maximalIdeal_eq.mp hstalk, Ideal.map_bot]
  exact ((Stacks.AlgebraicGeometry.etaleAt_tfae φ u').out 7 1 (by rfl) (by rfl)).mp h7

end HodgeAtoms.Stack
