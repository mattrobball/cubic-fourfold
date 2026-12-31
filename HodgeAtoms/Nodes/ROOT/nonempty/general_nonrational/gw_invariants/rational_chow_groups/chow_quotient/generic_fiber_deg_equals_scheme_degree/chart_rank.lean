module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.coarse_generic_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.cartesian_fiber_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_common_field
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Over the generic point of the coarse space, an etale chart has zero-dimensional
reduced fibres. A finite representable dominant map pulls back to a finite flat map
whose scheme rank is the degree computed from any representative of the generic stack
point. This is a comparison of stack-point degree with scheme rank, before taking
global sections; no coarse degree or function-field tower is involved. -/
@[blueprint "generic_coarse_chart_finite_fiber_rank"]
theorem genericCoarseChart_finite_fiber_rank {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U_W U_V B : Scheme.{u}) (h : U_W ⟶ U_V) (sV : U_V ⟶ B)
    (hUV : IsReduced U_V) (hB : IsIntegral B)
    (hdh : IsDominant h) (hfinite : IsFinite h)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB) (hdjB : DenseRange (Points.map jB))
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (hcoV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)))) :
    let t := B.fromSpecStalk (genericPoint B)
    let k : Limits.pullback (h ≫ sV) t ⟶ Limits.pullback sV t :=
      Limits.pullback.lift
        (Limits.pullback.fst (h ≫ sV) t ≫ h)
        (Limits.pullback.snd (h ≫ sV) t)
        (by simp only [Category.assoc, Limits.pullback.condition])
    IsFinite k ∧ Flat k ∧ IsDominant k ∧
      IsReduced (Limits.pullback sV t) ∧ LocallyQuasiFinite (Limits.pullback.snd sV t) ∧
      ∀ y, k.finrank y = finitePointFiberDegree q.left rV := by
  classical
  letI : IsReduced U_V := hUV
  letI : IsIntegral B := hB
  letI : IsDominant h := hdh
  letI : IsFinite h := hfinite
  let t := B.fromSpecStalk (genericPoint B)
  let Y := Limits.pullback sV t
  let Z := Limits.pullback (h ≫ sV) t
  let b : Y ⟶ U_V := Limits.pullback.fst sV t
  let a : Z ⟶ U_W := Limits.pullback.fst (h ≫ sV) t
  let k : Z ⟶ Y := Limits.pullback.lift (a ≫ h)
    (Limits.pullback.snd (h ≫ sV) t)
    (by simp only [a, Category.assoc, Limits.pullback.condition])
  obtain ⟨hred, hlqf, hcommon⟩ :=
    coarseGenericChart_geometry X V F rV hgen U_V B sV hUV hB jB hjB hdjB aV haV hcoV
  letI : IsReduced Y := hred
  letI : LocallyQuasiFinite (Limits.pullback.snd sV t) := hlqf
  have hsquare : IsPullback a k h b := by
    apply IsPullback.of_bot (v₂₁ := Limits.pullback.snd sV t) (v₂₂ := sV)
    · simpa only [k, a, Category.assoc, Limits.pullback.lift_snd] using
        (IsPullback.of_hasPullback (h ≫ sV) t)
    · simp [k, b]
    · exact IsPullback.of_hasPullback sV t
  letI : IsFinite k := MorphismProperty.of_isPullback hsquare hfinite
  have hsurj : Surjective h := by
    exact ⟨by rw [← Set.range_eq_univ, ← h.isClosedMap.isClosed_range.closure_eq,
      h.denseRange.closure_range]⟩
  letI : Surjective h := hsurj
  letI : Surjective k := MorphismProperty.of_isPullback hsquare hsurj
  letI : IsDominant k := inferInstance
  letI : IsLocallyArtinian Y :=
    IsLocallyArtinian.of_locallyQuasiFinite (Limits.pullback.snd sV t)
  have hfields (y : Y) : IsField (Y.presheaf.stalk y) := by
    apply isField_stalk_of_closure_mem_irreducibleComponents
    have hc : irreducibleComponent y = {y} := by
      apply Set.eq_singleton_iff_unique_mem.mpr
      exact ⟨mem_irreducibleComponent,
        fun z hz => isIrreducible_irreducibleComponent.isPreirreducible.subsingleton
          hz mem_irreducibleComponent⟩
    simpa only [hc, closure_singleton] using irreducibleComponent_mem_irreducibleComponents y
  letI : Flat k := Flat.of_stalkMap k fun z =>
    RingHom.Flat.of_isField (hfields (k z)) _
  refine ⟨inferInstance, inferInstance, inferInstance, hred, hlqf, ?_⟩
  intro y
  let i := Y.fromSpecResidueField y
  let g := i ≫ b
  let r := (HodgeAtoms.schemeStackMap g).vcomp aV
  obtain ⟨R, e, he⟩ := twoCartesian_schemePullback_rep hcart g
  have hp : IsPullback
      (Limits.pullback.fst k i ≫ a) (Limits.pullback.snd k i) h g :=
    (IsPullback.of_hasPullback k i).paste_horiz hsquare
  have hrank : (Limits.pullback.snd h g).finrank
      (IsLocalRing.closedPoint (Y.residueField y)) = k.finrank y := by
    erw [← hp.isoPullback_inv_snd, Scheme.Hom.finrank_comp_left_of_isIso]
    have hiy : i (IsLocalRing.closedPoint (Y.residueField y)) = y :=
      Scheme.fromSpecResidueField_apply y _
    exact (Scheme.Hom.finrank_of_isPullback
        (Limits.pullback.fst k i) (Limits.pullback.snd k i) k i
        (IsPullback.of_hasPullback k i) (IsLocalRing.closedPoint (Y.residueField y))).trans
      (congrArg k.finrank hiy)
  have hrepfin : IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
    rw [he]
    infer_instance
  have hdegree : finitePointFiberDegree q.left r = k.finrank y := by
    rw [finitePointFiberDegree_eq_of_finiteSpaceRep q.left r R _ e hrepfin]
    erw [he]
    exact hrank
  obtain ⟨L, hL, s₁, s₂, hiso⟩ := hcommon y
  have hW := closedSubstack_inherits_stack_properties S W
  have hV := closedSubstack_inherits_stack_properties X V
  exact hdegree.symm.trans (finitePointFiberDegree_common_field q.left
    hW.1.isAlgebraicStack hV.1.isAlgebraicStack hL s₁ s₂ r rV hiso)

end HodgeAtoms.Stack
