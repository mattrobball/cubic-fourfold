module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_coarse_open_atlas_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_integral_nbhd_rank

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Étale chart of an integral closed substack factoring through a dense open
of its selected coarse space: start from an affine étale atlas of the substack
(`exists_affine_etale_atlas`), restrict to the preimage of the dense open `B`
of the coarse space, and pass to the integral component over the generic point
(the coarse image of the generic point lies in `B`). The restricted chart is
still representable étale, its map to `B` is dominant of positive generic rank
(generic fibre a nonempty finite étale scheme over `Spec K(B)`), and the
generic point of the chart maps to the generic point of the substack. Step of
`genericFibreCompatibleDiagram_generic_exists`. -/
@[blueprint "generic_fiber_chart_coarse_factorisation"]
theorem genericFiberChartCoarseFactorisation_exists {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (B : Scheme.{u}) (hB : IsIntegral B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjBdense : DenseRange (Points.map jB)) :
    ∃ (U_V : Scheme.{u}) (sV : U_V ⟶ B)
      (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack) (_ : IsIntegral U_V),
      Nonempty U_V ∧ IsDominant sV ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) ∧
      0 < (letI : Algebra B.functionField
              ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) ∧
      closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ := by
  obtain ⟨U, pOver, -, -, hpEt, hpSurj⟩ :=
    exists_affine_etale_atlas (V.W.toStackOver X)
      (closedSubstack_inherits_stack_properties X V).1
      (closedSubstack_inherits_stack_properties X V).2.2
  obtain ⟨U₁, i, s₁, x, -, -, hred₁, hx, hgenx, ha₁, hcoarse₁⟩ :=
    genericChartCoarseOpenAtlasRestrict_exists V B hB jB hjB hjBdense U.left
      pOver.left hpEt hpSurj
  exact genericChartIntegralNbhdRank_exists V B hB jB hjB U₁
    ((schemeStackMap i).vcomp pOver.left) s₁ ha₁ hcoarse₁ hred₁ x hx hgenx

end HodgeAtoms.Stack

