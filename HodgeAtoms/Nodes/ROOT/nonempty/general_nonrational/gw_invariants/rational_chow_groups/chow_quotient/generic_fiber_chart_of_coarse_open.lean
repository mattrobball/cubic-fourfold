module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_chart_coarse_factorisation

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Étale chart of an integral closed substack `V` compatible with a dense open `B` of its
selected coarse space: a reduced scheme `U_V` with a representable étale chart `aV` to `V`,
a dominant morphism `sV : U_V ⟶ B` whose composite with the open immersion `jB` is the coarse
map of `V` composed with `aV`, and `sV` of positive generic rank. -/
@[blueprint "stack_generic_fiber_chart_of_coarse_open"]
theorem genericFibreChart_of_coarse_open {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X) (B : Scheme.{u}) [IsIntegral B]
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjBopen : (@IsOpenImmersion).presheaf jB)
    (hjBdense : DenseRange (Points.map jB)) :
    ∃ (U_V : Scheme.{u})
      (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack) (sV : U_V ⟶ B),
      IsReduced U_V ∧ IsDominant sV ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV ∧
      0 < (letI : Algebra B.functionField
              ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) := by
  obtain ⟨U_V, sV, aV, hInt, -, hdom, haV, hmod, hpos, -⟩ :=
    genericFiberChartCoarseFactorisation_exists V B inferInstance jB hjBopen hjBdense
  haveI : IsIntegral U_V := hInt
  exact ⟨U_V, aV, sV, inferInstance, hdom, haV, hpos, hmod⟩

end HodgeAtoms.Stack
