module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_dimension_over_field
import TauCeti.AlgebraicGeometry.Birational.TopologicalDegree.Finiteness

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Finiteness of the coarse function-field extension from a finite generic
fibre: for a proper dense-image `q : W ⟶ V` of equal-dimensional integral
closed substacks, coarse data `A, B, g, f, jA, jB` as in `HasCoarseDegree`
with `[K(A) : K(B)] = d`, and a generic field point `rV` whose scheme fibre
for `q` is finite, the function field `K(A)` is finite over `K(B)` through
`g` (equivalently `d ≠ 0`: the generic fibre being finite and nonempty
forces the coarse map to be generically finite). Step of
`genericFibreCompatibleDiagram_generic_exists`. -/
@[blueprint "generic_coarse_degree_finite"]
theorem genericCoarseDegreeFinite {K : Type u} [Field K]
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
    (A B : Scheme.{u}) (g : A ⟶ B)
    (hA : AlgebraicGeometry.IsIntegral A) (hB : AlgebraicGeometry.IsIntegral B) (hdg : IsDominant g)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hfdense : DenseRange (Points.map f.left.hom))
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (d : ℕ)
    (hdeq : (letI : Algebra B.functionField A.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.finrank B.functionField A.functionField = d))
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (hrep : ∃ (R : SpaceRep q.left rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    (letI : Algebra B.functionField A.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.Finite B.functionField A.functionField) := by
  obtain ⟨sA, sB, hsA, hsB, hgs, hdimAB⟩ :=
    coarseOpenDimensionOverField W V hdim A B g hA hB hdg f jA jB hjA hjB hgcomm
  haveI : AlgebraicGeometry.IsIntegral A := hA
  haveI : AlgebraicGeometry.IsIntegral B := hB
  haveI : IsDominant g := hdg
  letI : A.Over (Spec (CommRingCat.of K)) := ⟨sA⟩
  letI : B.Over (Spec (CommRingCat.of K)) := ⟨sB⟩
  haveI : LocallyOfFiniteType (A ↘ Spec (CommRingCat.of K)) := hsA
  haveI : LocallyOfFiniteType (B ↘ Spec (CommRingCat.of K)) := hsB
  haveI : g.IsOver (Spec (CommRingCat.of K)) := ⟨hgs⟩
  have hfin := AlgebraicGeometry.Scheme.Hom.finite_functionFieldMap_of_topologicalKrullDim_eq
    K g hdimAB
  letI : Algebra B.functionField A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
  exact RingHom.finite_algebraMap.mp hfin

end HodgeAtoms.Stack
