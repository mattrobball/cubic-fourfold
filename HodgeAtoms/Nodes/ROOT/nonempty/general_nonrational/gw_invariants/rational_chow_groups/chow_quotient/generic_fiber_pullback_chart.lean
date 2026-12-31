module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_pullback_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_pullback_dominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_pullback_coarse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_dimension_over_field
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Pullback chart for a proper representable finite morphism `q : W ⟶ V` of integral closed
substacks along a representable étale chart `aV : U_V ⟶ V` compatible with a dense open `B` of
the coarse space of `V`, assuming the inverse image of `B` under the coarse map `f` is
contained in the dense open `A` of the coarse space of `W` on points: a reduced scheme `U_W`
with a finite dominant morphism
`h : U_W ⟶ U_V` making the square with `aW`, `q`, `aV` 2-Cartesian, a dominant morphism
`sW : U_W ⟶ A` to a dense open of the coarse space of `W` with `h ≫ sV = sW ≫ g`, and the
coarse compatibility of `aW` with `sW` followed by the open immersion of `A`. -/
@[blueprint "stack_generic_fiber_pullback_chart"]
theorem genericFibrePullbackChart {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdim : W.dimension = V.dimension)
    (hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      q.left)
    (A B : Scheme.{u}) [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B] (g : A ⟶ B) [IsDominant g]
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶ (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjAopen : (@IsOpenImmersion).presheaf jA) (hjAdense : DenseRange (Points.map jA))
    (hjBopen : (@IsOpenImmersion).presheaf jB) (hjBdense : DenseRange (Points.map jB))
    (hsq : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (hmodq : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hpre : (Points.map f.left.hom) ⁻¹' Set.range (Points.map jB) ⊆
      Set.range (Points.map jA))
    (U_V : Scheme.{u}) [AlgebraicGeometry.IsReduced U_V]
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haVet : IsRepresentableWith (HoldsViaSome @Etale) aV) (sV : U_V ⟶ B)
    [IsDominant sV]
    (hmodV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)))) :
    ∃ (U_W : Scheme.{u}) (h : U_W ⟶ U_V) (sW : U_W ⟶ A)
      (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack),
      AlgebraicGeometry.IsReduced U_W ∧ IsDominant h ∧ IsFinite h ∧ IsDominant sW ∧
      (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.Finite B.functionField A.functionField) ∧
      h ≫ sV = sW ≫ g ∧
      IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) := by
  obtain ⟨U_W, h, aW, hred, hhfin, hcart⟩ :=
    genericFibrePullbackScheme W (V.W.toStackOver X) q hfin U_V aV haVet
  haveI : AlgebraicGeometry.IsReduced U_W := hred
  have hdom : IsDominant h :=
    genericFibrePullbackDominant W V q hq hdense U_V aV U_W h aW hcart
  obtain ⟨sW, hsWdom, hcomm, hmodW⟩ :=
    genericFibrePullbackCoarseFactor W V q hq hdense A B g f jA jB hjAopen hjAdense
      hjBopen hjBdense hsq hmodq hpre U_V aV haVet sV hmodV U_W h aW hcart
  refine ⟨U_W, h, sW, aW, hred, hdom, hhfin, hsWdom, ?_, hcomm, hcart, hmodW⟩
  obtain ⟨sA, sB, hsA, hsB, hgs, hdimAB⟩ :=
    coarseOpenDimensionOverField W V hdim A B g (inferInstance : AlgebraicGeometry.IsIntegral A)
      (inferInstance : AlgebraicGeometry.IsIntegral B) (inferInstance : IsDominant g) f jA jB
      hjAopen hjBopen hsq
  letI : A.Over (Spec (CommRingCat.of K)) := ⟨sA⟩
  letI : B.Over (Spec (CommRingCat.of K)) := ⟨sB⟩
  haveI : LocallyOfFiniteType (A ↘ Spec (CommRingCat.of K)) := hsA
  haveI : LocallyOfFiniteType (B ↘ Spec (CommRingCat.of K)) := hsB
  haveI : g.IsOver (Spec (CommRingCat.of K)) := ⟨hgs⟩
  have hfin' := AlgebraicGeometry.Scheme.Hom.finite_functionFieldMap_of_topologicalKrullDim_eq
    K g hdimAB
  letI : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  exact RingHom.finite_algebraMap.mp hfin'

end HodgeAtoms.Stack
