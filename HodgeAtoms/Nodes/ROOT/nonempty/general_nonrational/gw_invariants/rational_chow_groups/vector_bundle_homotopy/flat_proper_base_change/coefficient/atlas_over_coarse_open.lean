module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_coarse_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_fibre_rep_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_function_field_of_finite_generic_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_point_fiber_degree_ne_zero_of_nonempty_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import Mathlib.AlgebraicGeometry.AffineScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import TauCeti.Topology.Sober

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Shrink an étale atlas over a coarse open: given the selected coarse
data for `q : W ⟶ V` (integral `A`, `B`, dominant `g`, `f`, presheaf open
immersions `jA`, `jB` with `jB` after `g` equal to `f` after `jA`, an
invertible modification over `q`, and dense image on points for `jA`) and
an integral scheme `U` with a representable étale `aU : U ⟶ W` some
generic point of which maps to the generic point of `W`, such that the
composite `aU ≫ q` has finite scheme fibre of nonzero finite fibre degree
over a generic field-valued point `rV` of `V`, restriction of `U` to the
preimage of the coarse open `A`, shrunk further to an affine open
neighbourhood of the generic point of `U` inside that preimage, is an
affine integral scheme `H` with a dominant
`sU : H ⟶ A` factoring the coarse map of the restricted atlas, finite
function-field extension `A → H`, a generic point of `H` mapping to the
generic point of `W`, and the restricted composite still has finite
scheme fibre of nonzero finite fibre degree over `rV` (the preimage of
`A` contains the whole finite fibre, since its points map to the generic
coarse point). Step of `atlasFiniteFlatPullbackChart_exists`. -/
@[blueprint "atlas_over_coarse_open"]
theorem atlasOverCoarseOpen_exists {K : Type u} [Field K]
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
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjAdense : DenseRange (Points.map jA))
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u}) (_hU : AlgebraicGeometry.IsIntegral U)
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (hgenU : ∃ η : U, η ∈ genericPoints U ∧
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X U
          (aU.vcomp (W.W.inclusionOver S).left) η))
    (hrepU : ∃ (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
      (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)))
    (hdegU : finitePointFiberDegree (aU.vcomp q.left) rV ≠ 0) :
    ∃ (H : Scheme.{u}) (i : H ⟶ U) (sU : H ⟶ A)
      (_ : IsOpenImmersion i) (_ : AlgebraicGeometry.IsIntegral H) (_ : IsAffine H)
      (_ : IsDominant sU),
      IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap i).vcomp aU) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp
            (selectedCoarseDenseAffineOpen S W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sU ≫ jA))) ∧
      (letI : Algebra A.functionField H.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
        Module.Finite A.functionField H.functionField) ∧
      (∃ η : H, η ∈ genericPoints H ∧
        IsSubstackGenericPointImage S.X W.W
          (dmFiniteTypeProperStacks.pointOfScheme S.X H
            ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp
              (W.W.inclusionOver S).left)) η)) ∧
      (∃ (R : SpaceRep ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q.left)) rV)
        (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
        IsFinite (yoneda.preimage (e.hom ≫ R.toBase))) ∧
      finitePointFiberDegree
        ((((HodgeAtoms.schemeStackMap i).vcomp aU).vcomp q.left)) rV ≠ 0 := by
  classical
  obtain ⟨η, hηgen, hηimg⟩ := hgenU
  obtain ⟨O, sO, hηO, hOint, hsOη, hηclosure, hcoarseO⟩ :=
    atlasCoarseRestrict_exists W A hA jA hjA hjAdense U _hU aU η hηimg
  haveI : AlgebraicGeometry.IsIntegral O.toScheme := hOint
  haveI : AlgebraicGeometry.IsIntegral U := _hU
  have hηeq : η = genericPoint U := by
    rw [TauCeti.mem_genericPoints_iff] at hηgen
    exact (hηgen (genericPoint U) (genericPoint_specializes η)).symm
  obtain ⟨Ω, hΩaff, hηΩ, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : O.toScheme.Opens))
      (x := (⟨η, hηO⟩ : O.toScheme)) trivial
  set H : Scheme.{u} := Ω.toScheme with hHdef
  set iH : H ⟶ U := Ω.ι ≫ O.ι with hiHdef
  set ηH : H := ⟨⟨η, hηO⟩, hηΩ⟩ with hηHdef
  have hiHη : iH ηH = η := rfl
  have hiHopen : IsOpenImmersion iH := inferInstance
  haveI : Nonempty H := ⟨ηH⟩
  have hHint : AlgebraicGeometry.IsIntegral H := inferInstance
  haveI : AlgebraicGeometry.IsIntegral H := hHint
  have hHaff : IsAffine H := hΩaff
  set sU : H ⟶ A := Ω.ι ≫ sO with hsUdef
  have hsUη : sU ηH = genericPoint A := hsOη
  have hdomsU : IsDominant sU := by
    refine ⟨?_⟩
    rw [denseRange_iff_closure_range]
    apply Set.Subset.antisymm (Set.subset_univ _)
    rw [← genericPoint_closure A]
    exact closure_mono (Set.singleton_subset_iff.mpr ⟨ηH, hsUη⟩)
  have haHetale : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.schemeStackMap iH).vcomp aU) :=
    compositionRepresentableEtale _ _
      (schemeStackMap_openImmersion_representableEtale iH) haU
  have hcoarseH : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((((HodgeAtoms.schemeStackMap iH).vcomp aU).vcomp
          (selectedCoarseDenseAffineOpen S W).2.1.left))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sU ≫ jA))) := by
    obtain ⟨hmO⟩ := hcoarseO
    have hrhs : yoneda.map sU ≫ jA =
        yoneda.map Ω.ι ≫ (yoneda.map sO ≫ jA) := by
      simp only [hsUdef, Functor.map_comp, Category.assoc]
    rw [hrhs, show iH = Ω.ι ≫ O.ι from rfl, schemeStackMap_comp_eq]
    have step1 := (Pseudofunctor.StrongTrans.whiskerRight
      (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap Ω.ι)
        (HodgeAtoms.schemeStackMap O.ι) aU).hom
      (selectedCoarseDenseAffineOpen S W).2.1.left).as
    have step2 := (Pseudofunctor.StrongTrans.associator
      (HodgeAtoms.schemeStackMap Ω.ι)
      ((HodgeAtoms.schemeStackMap O.ι).vcomp aU)
      (selectedCoarseDenseAffineOpen S W).2.1.left).hom.as
    have step3 := (Pseudofunctor.StrongTrans.whiskerLeft
      (HodgeAtoms.schemeStackMap Ω.ι) ⟨hmO⟩).as
    have step4 := (Pseudofunctor.ofPresheafMapComp (yoneda.map Ω.ι)
      (yoneda.map sO ≫ jA)).inv.as
    exact ⟨step1.vcomp (step2.vcomp (step3.vcomp step4))⟩
  have hWprops : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S) :=
    ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1⟩
  obtain ⟨R, T, eT, hfinT, hTne⟩ :=
    exists_nonempty_finite_fiber_of_ne_zero (aU.vcomp q.left) rV hdegU
  set τ : T ⟶ U := yoneda.preimage (eT.hom ≫ R.toSource) with hτdef
  have hτgen : ∀ t : T, closure {StackPoints.ofScheme aU (τ t)} = Set.univ :=
    flatProperAtlasFibreGenericPoint W V q hq hdense hdim F rV hgen U aU R T eT τ
      (yoneda.map_preimage _)
  have hτeq : ∀ t : T, τ t = η := by
    intro t
    have hpt : StackPoints.ofScheme aU (τ t) = StackPoints.ofScheme aU η :=
      rationalCycleBasisT0 (W.W.toStackOver S) hWprops
        (StackPoints.ofScheme aU η) (StackPoints.ofScheme aU (τ t))
        ((hτgen t).trans hηclosure.symm)
    have hsp : η ⤳ τ t := hηeq ▸ genericPoint_specializes (τ t)
    exact (etaleChart_eq_of_specializes_of_map_eq (W.W.toStackOver S) hWprops
      aU haU η (τ t) hsp hpt.symm).symm
  have hτrange : Set.range τ ⊆ Set.range iH := by
    intro x hx
    obtain ⟨t, rfl⟩ := hx
    rw [hτeq t]
    exact ⟨ηH, hiHη⟩
  set τH : T ⟶ H := IsOpenImmersion.lift iH τ hτrange with hτHdef
  have hτH : τH ≫ iH = τ := IsOpenImmersion.lift_fac ..
  obtain ⟨R', e', hfin'⟩ :=
    atlasFibreRepRestrict iH aU q.left rV R T eT hfinT τH hτH
  have hdegH : finitePointFiberDegree
      ((((HodgeAtoms.schemeStackMap iH).vcomp aU).vcomp q.left)) rV ≠ 0 :=
    finitePointFiberDegree_ne_zero_of_nonempty_rep _ rV R' T e' hfin' hTne
  have hiHgen : iH (genericPoint H) = η := by
    rw [AlgebraicGeometry.genericPoint_eq_of_isOpenImmersion iH, ← hηeq]
  have hgenconcl : ∃ η' : H, η' ∈ genericPoints H ∧
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X H
          ((((HodgeAtoms.schemeStackMap iH).vcomp aU).vcomp
            (W.W.inclusionOver S).left)) η') := by
    refine ⟨genericPoint H, ?_, ?_⟩
    · rw [TauCeti.mem_genericPoints_iff]
      intro y hy
      exact (hy.antisymm (genericPoint_specializes y)).eq
    have hptH : dmFiniteTypeProperStacks.pointOfScheme S.X H
        ((((HodgeAtoms.schemeStackMap iH).vcomp aU).vcomp
          (W.W.inclusionOver S).left)) (genericPoint H) =
        dmFiniteTypeProperStacks.pointOfScheme S.X U
          (aU.vcomp (W.W.inclusionOver S).left) η := by
      have step1 : StackPoints.ofScheme
          ((((HodgeAtoms.schemeStackMap iH).vcomp aU).vcomp
            (W.W.inclusionOver S).left)) (genericPoint H) =
          stackPointsMap (W.W.inclusionOver S).left
            (StackPoints.ofScheme ((HodgeAtoms.schemeStackMap iH).vcomp aU)
              (genericPoint H)) :=
        (stackPointsMap_ofScheme_comp _ _ _).symm
      have step2 : StackPoints.ofScheme ((HodgeAtoms.schemeStackMap iH).vcomp aU)
          (genericPoint H) =
          StackPoints.ofScheme aU (iH (genericPoint H)) :=
        StackPoints.ofScheme_precomp aU iH _
      have step3 : stackPointsMap (W.W.inclusionOver S).left
          (StackPoints.ofScheme aU (iH (genericPoint H))) =
          StackPoints.ofScheme (aU.vcomp (W.W.inclusionOver S).left)
            (iH (genericPoint H)) :=
        stackPointsMap_ofScheme_comp _ _ _
      rw [dmFiniteTypeProperStacks_pointOfScheme]
      exact step1.trans ((congrArg _ step2).trans (step3.trans
        ((congrArg _ hiHgen).trans (dmFiniteTypeProperStacks_pointOfScheme _ _).symm)))
    rw [hptH]
    exact hηimg
  haveI : AlgebraicGeometry.IsIntegral A := hA
  haveI : IsDominant sU := hdomsU
  have hgenfin : IsFinite (Limits.pullback.snd sU
      (A.fromSpecStalk (genericPoint A))) :=
    genericFibreFiniteOfEtaleChart W A hA jA hjA H hHint
      ((HodgeAtoms.schemeStackMap iH).vcomp aU) sU haHetale hcoarseH
  have hfinFF : (letI : Algebra A.functionField H.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
      Module.Finite A.functionField H.functionField) :=
    finiteDimensional_functionField_of_isFinite_pullback_snd sU hgenfin
  exact ⟨H, iH, sU, hiHopen, hHint, hHaff, hdomsU, haHetale, hcoarseH,
    hfinFF, hgenconcl, ⟨R', T, e', hfin'⟩, hdegH⟩

end HodgeAtoms.Stack
