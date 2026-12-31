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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_function_field_of_finite_generic_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_point_map_scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_decent_dense_open_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Coarse lift of a finite pullback chart of a composite with an étale
atlas: given a finite dominant `h : U_W ⟶ U_V` with `U_W` the 2-fibre
product of `aH ≫ q` and the étale chart `aV`, a dominant projection
`ρ : U_W ⟶ H`, the coarse factorisation of `aH` through `A` by `sU`,
and the selected coarse compatibility data for `q`, shrink `U_V` to the
open complementing the finite image of the complement of the preimage
of `A` in `U_W` (and `U_W` to its preimage). The shrunk square is still
2-Cartesian over `aH ≫ q`, `h` is still finite and dominant, `sV`
restricted still has positive generic rank, the coarse map of
`ρ ≫ aH` now factors through `A` giving a dominant `sW` with
`h ≫ sV = sW ≫ g` and `ρ ≫ sU = sW`, and the function field of `A` is
finite over that of `B` (a point of `U_W` over the generic point of
`U_V` pulls back to a finite scheme over `Spec B.functionField`
whose image in `A` contains the generic point). Step of
`atlasFiniteFlatPullbackChart_exists`, analogue for the composite of
`genericFiberCoarseLiftChart_exists`. -/
@[blueprint "atlas_composite_coarse_lift_chart"]
theorem atlasCompositeCoarseLiftChart_exists {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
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
    (H : Scheme.{u}) (hHint : AlgebraicGeometry.IsIntegral H)
    (sU : H ⟶ A) (hdsU : IsDominant sU)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hcoarseH : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aH.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sU ≫ jA))))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (ρ : U_W ⟶ H) (sV : U_V ⟶ B)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hredUW : AlgebraicGeometry.IsReduced U_W) (hintUV : AlgebraicGeometry.IsIntegral U_V) (hneUV : Nonempty U_V)
    (hfin : IsFinite h) (hdh : IsDominant h) (hdρ : IsDominant ρ)
    (hdsV : IsDominant sV) (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ)
      (HodgeAtoms.schemeStackMap h) (aH.vcomp q.left) aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenV : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (hx : ∃ x : U_W, h.base x = genericPoint U_V) :
    ∃ (U_W' U_V' : Scheme.{u}) (h' : U_W' ⟶ U_V') (ρ' : U_W' ⟶ H)
      (sV' : U_V' ⟶ B) (sW : U_W' ⟶ A)
      (aV' : StackInGroupoids.Hom (schemeStack U_V') V.W.toStack)
      (_ : AlgebraicGeometry.IsReduced U_W') (_ : AlgebraicGeometry.IsReduced U_V') (_ : AlgebraicGeometry.IsIntegral U_V'),
      Nonempty U_V' ∧ IsFinite h' ∧ IsDominant h' ∧ IsDominant ρ' ∧
      IsDominant sV' ∧ IsDominant sW ∧
      h' ≫ sV' = sW ≫ g ∧ ρ' ≫ sU = sW ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV' ∧
      IsTwoCartesian (HodgeAtoms.schemeStackMap ρ') (HodgeAtoms.schemeStackMap h')
        (aH.vcomp q.left) aV' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV' ≫ jB))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((((HodgeAtoms.schemeStackMap ρ').vcomp aH).vcomp
            (selectedCoarseDenseAffineOpen S W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) ∧
      0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV' (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV' (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)) ∧
      closure {StackPoints.ofScheme aV' (genericPoint U_V')} = Set.univ ∧
      (letI : Algebra B.functionField A.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.Finite B.functionField A.functionField) ∧
      (∃ x : U_W', h'.base x = genericPoint U_V') := by
  classical
  haveI : AlgebraicGeometry.IsIntegral A := hA
  haveI : AlgebraicGeometry.IsIntegral B := hB
  haveI : AlgebraicGeometry.IsIntegral H := hHint
  haveI : AlgebraicGeometry.IsIntegral U_V := hintUV
  haveI : IsDominant h := hdh
  haveI : IsDominant sV := hdsV
  haveI : IsDominant g := hdg
  haveI : IsDominant ρ := hdρ
  haveI : IsDominant sU := hdsU
  haveI : IsFinite h := hfin
  obtain ⟨x, hx⟩ := hx
  have hcoarseW : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
          (selectedCoarseDenseAffineOpen S W).2.1.left))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ρ ≫ sU) ≫ jA))) := by
    obtain ⟨μH⟩ := hcoarseH
    have hμ1 := (Pseudofunctor.StrongTrans.whiskerLeft (HodgeAtoms.schemeStackMap ρ)
      ⟨μH⟩).as
    have hμ2 := (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ) aH
      (selectedCoarseDenseAffineOpen S W).2.1.left).hom.as.vcomp hμ1
    have hμ3 : Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.schemeStackMap ρ).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sU ≫ jA)))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ρ ≫ sU) ≫ jA)) := by
      rw [HodgeAtoms.schemeStackMap_def, Functor.map_comp]
      simp only [Category.assoc]
      exact (Pseudofunctor.ofPresheafMapComp (yoneda.map ρ)
        (yoneda.map sU ≫ jA)).inv.as
    exact ⟨hμ2.vcomp hμ3⟩
  have heq : h ≫ sV = (ρ ≫ sU) ≫ g := by
    obtain ⟨μW⟩ := hcoarseW
    have hβeq : (((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
        (selectedCoarseDenseAffineOpen S W).2.1.left) =
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ρ ≫ sU) ≫ jA) := by
      apply strongTrans_eq_of_pt (P := (selectedCoarseDenseAffineOpen S W).1.left.obj)
      intro T x
      exact hom_eq _ ((μW.app ⟨op T⟩).toNatTrans.app x)
    obtain ⟨mπ⟩ := hπf
    obtain ⟨mV⟩ := hcoarseV
    obtain ⟨mc⟩ := hcart.twoCell
    have hstart : Pseudofunctor.StrongTrans.Modification
        (HodgeAtoms.Stack.ofPresheafHom ((yoneda.map (ρ ≫ sU) ≫ jA) ≫ f.left.hom))
        ((((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
          (selectedCoarseDenseAffineOpen S W).2.1.left).vcomp
          (HodgeAtoms.Stack.ofPresheafHom f.left.hom)) :=
      hβeq.symm ▸ (Pseudofunctor.ofPresheafMapComp (yoneda.map (ρ ≫ sU) ≫ jA)
        f.left.hom).hom.as
    have h₁ := (Pseudofunctor.StrongTrans.associator
      ((HodgeAtoms.schemeStackMap ρ).vcomp aH)
      (selectedCoarseDenseAffineOpen S W).2.1.left
      (HodgeAtoms.Stack.ofPresheafHom f.left.hom)).hom.as.vcomp
      ((Pseudofunctor.StrongTrans.whiskerLeft
        ((HodgeAtoms.schemeStackMap ρ).vcomp aH) ⟨mπ⟩).as)
    have h₂ := (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ) aH
        (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)).hom.as.vcomp
      (((Pseudofunctor.StrongTrans.whiskerLeft (HodgeAtoms.schemeStackMap ρ)
          (Pseudofunctor.StrongTrans.associator aH q.left
            (selectedCoarseDenseAffineOpen X V).2.1.left).inv).as).vcomp
        ((Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap ρ)
            (aH.vcomp q.left) (selectedCoarseDenseAffineOpen X V).2.1.left).inv.as.vcomp
          ((Pseudofunctor.StrongTrans.whiskerRight mc.hom
              (selectedCoarseDenseAffineOpen X V).2.1.left).as.vcomp
            (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap h) aV
              (selectedCoarseDenseAffineOpen X V).2.1.left).hom.as)))
    have h₃ := (Pseudofunctor.StrongTrans.whiskerLeft (HodgeAtoms.schemeStackMap h)
      ⟨mV⟩).as
    have h₄ : Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.schemeStackMap h).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (h ≫ sV) ≫ jB)) := by
      rw [HodgeAtoms.schemeStackMap_def, Functor.map_comp]
      simp only [Category.assoc]
      exact (Pseudofunctor.ofPresheafMapComp (yoneda.map h)
        (yoneda.map sV ≫ jB)).inv.as
    have hβcomm : (yoneda.map (ρ ≫ sU) ≫ jA) ≫ f.left.hom =
        yoneda.map (h ≫ sV) ≫ jB :=
      Pseudofunctor.eq_of_ofPresheafMap_modification
        (hstart.vcomp (h₁.vcomp (h₂.vcomp (h₃.vcomp h₄))))
    have hjBmono : Mono jB :=
      MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
        (MorphismProperty.relative_monotone (fun _ _ k hk => by
          haveI : IsOpenImmersion k := hk
          exact inferInstance) _ hjB)
    apply yoneda.map_injective
    apply (cancel_mono jB).mp
    calc yoneda.map (h ≫ sV) ≫ jB = (yoneda.map (ρ ≫ sU) ≫ jA) ≫ f.left.hom :=
          hβcomm.symm
      _ = yoneda.map ((ρ ≫ sU) ≫ g) ≫ jB := by
          simp only [Functor.map_comp, Category.assoc]
          rw [hgcomm]
  have hsWx : (ρ ≫ sU) x = genericPoint A := by
    haveI : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
    let hW : IsDeligneMumford (W.W.toStackOver S).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S) :=
      ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
        (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
        (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1⟩
    haveI : QuasiSober (StackPoints W.W.toStack) :=
      stackPoints_quasiSober (W.W.toStackOver S) hW
    let MW := (selectedCoarseDenseAffineOpen S W).1.left
    let πW : StackInGroupoids.Hom W.W.toStack (ofAlgSpace MW) :=
      (selectedCoarseDenseAffineOpen S W).2.1.left
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X) :=
      dmFiniteTypeProperStacks.pointsTopology _
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace MW)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hρet : IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap ρ) :=
      isRepresentableWith_etale_of_twoCartesian h (aH.vcomp q.left)
        (HodgeAtoms.schemeStackMap ρ) aV haV hcart
    have haWet : IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap ρ).vcomp aH) :=
      compositionRepresentableEtale _ _ hρet haH
    have hη : genericPoint (StackPoints W.W.toStack) ⤳
        StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρ).vcomp aH) x := by
      rw [specializes_iff_mem_closure, genericPoint_closure]
      exact Set.mem_univ _
    obtain ⟨x', hsp, himage⟩ := etaleChart_lift_generization (W.W.toStackOver S) hW
      ((HodgeAtoms.schemeStackMap ρ).vcomp aH) haWet x
      (genericPoint (StackPoints W.W.toStack)) hη
    have hYη : h x' ⤳ genericPoint U_V := by
      simpa only [hx] using hsp.map h.continuous
    have hηY : genericPoint U_V ⤳ h x' := by
      rw [specializes_iff_mem_closure, genericPoint_closure]
      exact Set.mem_univ _
    have hη' : h x' = genericPoint U_V := (hYη.antisymm hηY).eq
    have hxx : x' = x :=
      (h.isDiscrete_preimage_singleton (genericPoint U_V)).eq_of_specializes hsp hη' hx
    rw [hxx] at himage
    obtain ⟨μW⟩ := hcoarseW
    have hβeq : (((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
        (selectedCoarseDenseAffineOpen S W).2.1.left) =
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ρ ≫ sU) ≫ jA) := by
      apply strongTrans_eq_of_pt (P := (selectedCoarseDenseAffineOpen S W).1.left.obj)
      intro T x
      exact hom_eq _ ((μW.app ⟨op T⟩).toNatTrans.app x)
    have hβpoints (y : U_W) :
        coarseOpenPointMap πW
            (StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρ).vcomp aH) y) =
          Points.map (yoneda.map (ρ ≫ sU) ≫ jA) (schemePoint U_W y) := by
      obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap MW
      apply e.injective
      rw [he πW _, stackPointsMap_ofScheme_comp ((HodgeAtoms.schemeStackMap ρ).vcomp aH) πW]
      let m : StackInGroupoids.Hom (schemeStack U_W) (schemeStack U_W) :=
        HodgeAtoms.schemeStackMap (𝟙 U_W)
      let k : StackInGroupoids.Hom (schemeStack U_W) (ofAlgSpace MW) :=
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ρ ≫ sU) ≫ jA)
      have hm₀ : Pseudofunctor.StrongTrans.Modification (m.vcomp k) k := by
        dsimp only [m]
        rw [HodgeAtoms.schemeStackMap_def]
        have h₀ : yoneda.map (𝟙 U_W) ≫ (yoneda.map (ρ ≫ sU) ≫ jA) =
            (yoneda.map (ρ ≫ sU) ≫ jA) :=
          (congrArg (fun n : yoneda.obj U_W ⟶ yoneda.obj U_W => n ≫ (yoneda.map (ρ ≫ sU) ≫ jA))
            (yoneda.map_id U_W)).trans (Category.id_comp _)
        dsimp only [k]
        exact h₀ ▸ (Pseudofunctor.ofPresheafMapComp (yoneda.map (𝟙 U_W))
          (yoneda.map (ρ ≫ sU) ≫ jA)).inv.as
      have hm : Pseudofunctor.StrongTrans.Modification (m.vcomp k)
          (((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp πW) := hβeq.symm ▸ hm₀
      rw [← StackPoints.ofScheme_eq_of_modification hm y,
        ← stackPointsMap_ofScheme_comp m k]
      have hv := coarseOpenPointMap_schemeStackMap_ofPresheafHom
        (yoneda.map (ρ ≫ sU) ≫ jA) (𝟙 U_W) y
      have hid : (𝟙 U_W : U_W ⟶ U_W) y = y := rfl
      exact (he k _).symm.trans
        (congrArg e (hv.trans (congrArg
          (fun z : U_W => Points.map (yoneda.map (ρ ≫ sU) ≫ jA) (schemePoint U_W z)) hid)))
    have haPt : Points.map jA (schemePoint A ((ρ ≫ sU) x)) =
        Points.map (yoneda.map (ρ ≫ sU) ≫ jA) (schemePoint U_W x) := by
      rw [pointsMap_comp, schemePoint_map]
    obtain ⟨e', he'⟩ := pointsAgreement_coarseOpenPointMap MW
    obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (W.W.toStackOver S)
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.1
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1 MW πW
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.2.1
    have hstk (y : StackPoints W.W.toStack) : stackPointsMap πW y = ec y := by
      refine StackPoints.ind (fun u => ?_) y
      change stackPointsMap πW (Quot.mk _ ⟨u.S, u.isSpecOfField, u.x⟩) =
        ec (Quot.mk _ ⟨u.S, u.isSpecOfField, u.x⟩)
      rw [stackPointsMap_mk, hec u]
    have himage2 : Points.map jA (schemePoint A ((ρ ≫ sU) x)) =
        e'.symm (ec (StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρ).vcomp aH) x)) := by
      apply e'.injective
      rw [haPt, ← hβpoints, e'.apply_symm_apply, he' πW, hstk] <;> rfl
    have hGen : IsGenericPoint
        (e'.symm (ec (StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρ).vcomp aH) x)))
        Set.univ := by
      have H : IsGenericPoint
          (StackPoints.ofScheme ((HodgeAtoms.schemeStackMap ρ).vcomp aH) x) Set.univ := by
        have hcl := genericPoint_closure (StackPoints W.W.toStack)
        rwa [← himage] at hcl
      let E : StackPoints W.W.toStack ≃ₜ Points MW.obj := ec.trans e'.symm
      have hImage : E '' (Set.univ : Set (StackPoints W.W.toStack)) = Set.univ :=
        Set.image_univ.trans E.surjective.range_eq
      have hE : closure (E '' (Set.univ : Set (StackPoints W.W.toStack))) = Set.univ :=
        (congrArg closure hImage).trans closure_univ
      exact hE ▸ H.image E.continuous
    have hopen := isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion jA hjA
    have hsp' := hGen.specializes
      (Set.mem_univ (Points.map jA (schemePoint A (genericPoint A))))
    rw [← himage2] at hsp'
    have hsp : (ρ ≫ sU) x ⤳ genericPoint A := hopen.isInducing.specializes_iff.mp hsp'
    exact (hsp.antisymm (genericPoint_specializes _)).eq
  have hfinFF : (letI : Algebra B.functionField A.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.Finite B.functionField A.functionField) := by
    let i := B.fromSpecStalk (genericPoint B)
    let t := h ≫ sV
    let P : Scheme.{u} := Limits.pullback t i
    let l : P ⟶ U_W := Limits.pullback.fst t i
    let p : P ⟶ Spec B.functionField := Limits.pullback.snd t i
    have hfQ : IsFinite (Limits.pullback.snd sV i) :=
      genericFibreFiniteOfEtaleChart V B hB jB hjB U_V hintUV aV sV haV hcoarseV
    haveI : IsFinite (Limits.pullback.snd sV i) := hfQ
    have hp : IsFinite p := by
      haveI : IsFinite (Limits.pullback.snd h (Limits.pullback.fst sV i)) := inferInstance
      have he : (pullbackRightPullbackFstIso sV i h).inv ≫
            Limits.pullback.snd h (Limits.pullback.fst sV i) ≫
            Limits.pullback.snd sV i = p :=
        pullbackRightPullbackFstIso_inv_snd_snd sV i h
      rw [← he]
      infer_instance
    haveI : IsFinite p := hp
    have htx : t x = genericPoint B := by
      change sV (h x) = genericPoint B
      rw [show h x = genericPoint U_V from hx]
      exact sV.genericPoint_eq_of_isDominant
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := t) (g := i)
      x (IsLocalRing.closedPoint B.functionField)
      (htx.trans Scheme.fromSpecStalk_closedPoint.symm)
    have haGeneric : (l ≫ (ρ ≫ sU)) w = genericPoint A := by
      change (ρ ≫ sU) (l w) = genericPoint A
      rw [hw]
      exact hsWx
    have hcomm : (l ≫ (ρ ≫ sU)) ≫ g = p ≫ i := by
      have he2 : (l ≫ (ρ ≫ sU)) ≫ g = l ≫ t := by
        calc (l ≫ (ρ ≫ sU)) ≫ g = l ≫ ((ρ ≫ sU) ≫ g) := Category.assoc _ _ _
          _ = l ≫ (h ≫ sV) := congrArg (fun k => l ≫ k) heq.symm
          _ = l ≫ t := rfl
      rw [he2]
      exact Limits.pullback.condition
    exact finiteDimensional_functionField_of_finite_generic_lift g p (l ≫ (ρ ≫ sU)) w
      haGeneric hcomm
  have hdomW : IsDominant (ρ ≫ sU) := (IsDominant.comp_iff ρ sU).2 hdsU
  have hredV : AlgebraicGeometry.IsReduced U_V := by infer_instance
  exact ⟨U_W, U_V, h, ρ, sV, ρ ≫ sU, aV, hredUW, hredV, hintUV,
    hneUV, hfin, hdh, hdρ, hdsV, hdomW, heq, rfl, haV, hcart, hcoarseV,
    hcoarseW, hposV, hgenV, hfinFF, ⟨x, hx⟩⟩

end HodgeAtoms.Stack
