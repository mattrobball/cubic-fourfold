module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.space_rep_point_trans_base_change_rep
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_modification_of_hom
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_generic_common_field

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The fibre of `q` over the generic point of the chart `U_V`, read over a
common field extension `Lf` of the residue field at that generic point and
`F`, is represented by a finite scheme. Route: the two generic field points
of `V` come from a common field point
(`genericChartPullbackFiniteGenericCommonField`); base-change the finite
scheme representation `hrep` over `rV` to `Lf`
(`spaceRep_pointTrans_baseChange_rep`), then transport the representation
across the isomorphism of the two objects of `V` over `Spec Lf`
(`exists_pointTrans_modification`, `spaceRep_of_modification`), keeping the
same representing scheme and finiteness. Step of
`genericChartPullbackCore`. -/
@[blueprint "generic_chart_pullback_generic_fibre_rep"]
theorem genericChartPullbackGenericFibreRep {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (hrep : ∃ (R : SpaceRep q.left rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∃ (Lf : Type u) (_ : Field Lf)
      (a : U_V.residueField (genericPoint U_V) →+* Lf),
      ∃ (R : SpaceRep q.left
          (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
            ((aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
              (ULift.up (Discrete.mk
                (Spec.map (CommRingCat.ofHom a) ≫
                  U_V.fromSpecResidueField (genericPoint U_V)))))))
        (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
  classical
  obtain ⟨Lf, hLf, a, b, ⟨hiso⟩⟩ :=
    genericChartPullbackFiniteGenericCommonField W V q hq U_V hUV hUVne aV haV
      hgenU F rV hgen
  obtain ⟨R0, T0, e0, hfin0⟩ := hrep
  obtain ⟨R_B, eB, hfinB, -⟩ :=
    spaceRep_pointTrans_baseChange_rep q.left (Spec.map (CommRingCat.ofHom b)) rV
      R0 T0 e0 hfin0
  obtain ⟨mX⟩ := exists_pointTrans_modification V.W.toStack.toSchPseudofunctor
    (Spec (CommRingCat.of Lf)) hiso.hom
  obtain ⟨R', ei, htb⟩ := spaceRep_of_modification
    (fun T => V.W.toStack.isGroupoid T) mX R_B
  have hfin' : IsFinite (yoneda.preimage ((eB ≪≫ ei.symm).hom ≫ R'.toBase)) := by
    have heq : (eB ≪≫ ei.symm).hom ≫ R'.toBase = eB.hom ≫ R_B.toBase := by
      erw [htb]
      simp
    rwa [heq]
  exact ⟨Lf, hLf, a, R', _, eB ≪≫ ei.symm, hfin'⟩

end HodgeAtoms.Stack
