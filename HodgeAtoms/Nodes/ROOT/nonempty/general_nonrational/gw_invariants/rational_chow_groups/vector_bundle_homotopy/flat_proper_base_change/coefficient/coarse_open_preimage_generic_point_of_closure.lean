module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A generic chart point lies over the coarse open. The coarse map induces a
homeomorphism on points, and a generic point belongs to every nonempty open. -/
@[blueprint "coarse_open_preimage_generic_point_of_closure"]
theorem coarseOpenPreimageGenericPointOfClosure {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sV : U_V ⟶ B) (g : A ⟶ B)
    (hUW : IsReduced U_W) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (hA : IsIntegral A) (hB : IsIntegral B)
    (hdh : IsDominant h) (hdsV : IsDominant sV) (hdg : IsDominant g)
    (hfinite : IsFinite h)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjAdense : DenseRange (Points.map jA))
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (x : U_W) (hx : h.base x = genericPoint U_V)
    (hclosure : closure {StackPoints.ofScheme aW x} = Set.univ) :
    StackPoints.ofScheme aW x ∈
      coarseOpenPointPreimage (M := (selectedCoarseDenseAffineOpen S W).1.left.obj)
        (selectedCoarseDenseAffineOpen S W).2.1.left jA := by
  classical
  letI := hA
  set π : StackInGroupoids.Hom W.W.toStack
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left) :=
    (selectedCoarseDenseAffineOpen S W).2.1.left with hπdef
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (ofAlgSpace (selectedCoarseDenseAffineOpen S W).1.left)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  obtain ⟨e', he'⟩ := pointsAgreement_coarseOpenPointMap
    (selectedCoarseDenseAffineOpen S W).1.left
  obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (W.W.toStackOver S)
    (selectedCoarseDenseAffineOpen S W).2.2.2.2.1
    (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1
    (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1
    (selectedCoarseDenseAffineOpen S W).1.left π
    (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.2.1
  have hstk : ∀ a : StackPoints W.W.toStack, stackPointsMap π a = ec a := by
    intro a
    refine StackPoints.ind (fun r => ?_) a
    change stackPointsMap π (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
      = ec (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
    rw [stackPointsMap_mk, hec r]
  have hMap : coarseOpenPointMap π = e'.symm ∘ ec := by
    funext a
    apply e'.injective
    change e' (coarseOpenPointMap π a) = e' (e'.symm (ec a))
    rw [e'.apply_symm_apply, he' π a, hstk]
  erw [coarseOpenPointPreimage_eq_preimage (F := W.W.toStack) π jA, hMap]
  have hopen := (e'.symm.continuous.comp ec.continuous).isOpen_preimage _
    (presheafOpen_range_isOpen jA hjA)
  let z := schemePoint A (genericPoint A)
  let y := ec.symm (e' (Points.map jA z))
  have hy : y ∈ (e'.symm ∘ ec) ⁻¹' Set.range (Points.map jA) := by
    exact ⟨z, by simp [y, Function.comp_def]⟩
  have hyclosure : y ∈ closure {StackPoints.ofScheme aW x} := by
    change y ∈ closure ({StackPoints.ofScheme aW x} :
      Set (dmFiniteTypeProperStacks.points W.W.toStack))
    exact hclosure ▸ Set.mem_univ y
  obtain ⟨b, hb, hb'⟩ := mem_closure_iff.mp hyclosure _ hopen hy
  change e'.symm (ec b) ∈ Set.range (Points.map jA) at hb
  change e'.symm (ec (StackPoints.ofScheme aW x)) ∈ Set.range (Points.map jA)
  rwa [Set.mem_singleton_iff.mp hb'] at hb

end HodgeAtoms.Stack
