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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_open_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.FiniteDominant

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Generic flatness shrink of a finite coarse pullback chart of a
composite with an étale atlas: given a finite dominant `h : U_W ⟶ U_V`
with `U_W` the 2-fibre product of `aH ≫ q` and the étale chart `aV`,
where `aH` is representable étale, dominant `ρ : U_W ⟶ H`, `sV`, `sW`
with `h ≫ sV = sW ≫ g` and `ρ ≫ sU = sW`, the coarse factorisations
through `A` and `B`, positive generic rank of `sV`, and the generic
point of `U_V` mapping to the generic point of `V` under `aV`,
restriction to a dense open of `U_V`
over which `h` is flat (and to its full preimage in `U_W`) gives a
finite flat dominant chart, still 2-Cartesian over `aH ≫ q`, still
with the coarse factorisations and equations, the restricted `sV`
still of positive generic rank, and `ρ` restricted still dominant.
Step of `atlasFiniteFlatPullbackChart_exists`, the dense-open flat
shrink of `flatProperFiniteFlatChartOverImage` for the composite. -/
@[blueprint "atlas_composite_flat_shrink"]
theorem atlasCompositeFlatShrink_exists {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (A B : Scheme.{u}) (g : A ⟶ B) (hB : AlgebraicGeometry.IsIntegral B)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) (hjB : (@IsOpenImmersion).presheaf jB)
    (H : Scheme.{u}) (sU : H ⟶ A)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (ρ : U_W ⟶ H)
    (sV : U_V ⟶ B) (sW : U_W ⟶ A)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hredUW : AlgebraicGeometry.IsReduced U_W) (hredUV : AlgebraicGeometry.IsReduced U_V) (hintUV : AlgebraicGeometry.IsIntegral U_V)
    (hneUV : Nonempty U_V)
    (hfin : IsFinite h) (hdh : IsDominant h) (hdρ : IsDominant ρ)
    (hdsV : IsDominant sV) (hdsW : IsDominant sW)
    (heq1 : h ≫ sV = sW ≫ g) (heq2 : ρ ≫ sU = sW)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ)
      (HodgeAtoms.schemeStackMap h) (aH.vcomp q.left) aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hcoarseW : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
          (selectedCoarseDenseAffineOpen S W).2.1.left))
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenV : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ) :
    ∃ (U_W' U_V' : Scheme.{u}) (h' : U_W' ⟶ U_V') (ρ' : U_W' ⟶ H)
      (sV' : U_V' ⟶ B) (sW' : U_W' ⟶ A)
      (aV' : StackInGroupoids.Hom (schemeStack U_V') V.W.toStack),
      AlgebraicGeometry.IsReduced U_W' ∧ AlgebraicGeometry.IsIntegral U_V' ∧ IsDominant ρ' ∧ IsDominant h' ∧
      IsDominant sW' ∧ IsDominant sV' ∧
      Nonempty U_V' ∧ IsFinite h' ∧ Flat h' ∧
      h' ≫ sV' = sW' ≫ g ∧ ρ' ≫ sU = sW' ∧
      IsRepresentableWith (HoldsViaSome @Etale) aV' ∧
      IsTwoCartesian (HodgeAtoms.schemeStackMap ρ') (HodgeAtoms.schemeStackMap h')
        (aH.vcomp q.left) aV' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV' ≫ jB))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((((HodgeAtoms.schemeStackMap ρ').vcomp aH).vcomp
            (selectedCoarseDenseAffineOpen S W).2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW' ≫ jA))) ∧
      0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV' (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV' (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral U_V := hintUV
  haveI : AlgebraicGeometry.IsReduced U_W := hredUW
  haveI : AlgebraicGeometry.IsReduced U_V := hredUV
  haveI : IsFinite h := hfin
  haveI : IsDominant h := hdh
  haveI : Nonempty U_V := hneUV
  obtain ⟨ΩV, hΩVdense, hflat⟩ := Scheme.Hom.exists_dense_open_flat_of_isIntegral h
  have hΩVne : Nonempty ΩV.toScheme := by
    obtain ⟨x, hx⟩ := hΩVdense.nonempty
    exact ⟨⟨x, hx⟩⟩
  haveI : Nonempty ΩV.toScheme := hΩVne
  have hintΩV : AlgebraicGeometry.IsIntegral ΩV.toScheme := inferInstance
  have hgenmem : genericPoint U_V ∈ ΩV := by
    obtain ⟨x, hx⟩ := hΩVdense.nonempty
    exact (genericPoint_specializes x).mem_open ΩV.isOpen hx
  -- Every generic point of `U_W` lies over the generic point of `U_V`.
  have hgenW : ∀ ξ : U_W, ξ ∈ genericPoints U_W → h ξ = genericPoint U_V := by
    have haρ : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap ρ) :=
      isRepresentableWith_etale_of_twoCartesian h (aH.vcomp q.left)
        (schemeStackMap ρ) aV haV hcart
    have haW : IsRepresentableWith (HoldsViaSome @Etale)
        ((schemeStackMap ρ).vcomp aH) :=
      compositionRepresentableEtale _ _ haρ haH
    haveI : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
    haveI : QuasiSober (StackPoints W.W.toStack) :=
      stackPoints_quasiSober (W.W.toStackOver S)
        (closedSubstack_inherits_stack_properties S W)
    haveI : IrreducibleSpace (StackPoints V.W.toStack) := V.irreducible
    haveI : QuasiSober (StackPoints V.W.toStack) :=
      stackPoints_quasiSober (V.W.toStackOver X)
        (closedSubstack_inherits_stack_properties X V)
    have hcomm : ∀ η : U_W, StackPoints.ofScheme aV (h η) =
        StackPoints.ofScheme (((schemeStackMap ρ).vcomp aH).vcomp q.left) η := by
      intro η
      obtain ⟨⟨_, _, _, P, k, l, β, _⟩, hP, hk, hl⟩ := hcart
      change P = (schemeStack U_W).toSchPseudofunctor at hP
      subst P
      change HEq k (schemeStackMap ρ) at hk
      change HEq l (schemeStackMap h) at hl
      cases eq_of_heq hk
      cases eq_of_heq hl
      exact (StackPoints.ofScheme_precomp aV h η).symm.trans
        ((StackPoints.ofScheme_eq_of_modification β.hom.as η).symm.trans
          (StackPoints.ofScheme_eq_of_modification
            (Pseudofunctor.StrongTrans.associator (schemeStackMap ρ) aH q.left).inv.as η))
    have hgmem : genericPoint U_V ∈ genericPoints U_V := by
      rw [TauCeti.mem_genericPoints_iff]
      intro y hy
      exact (hy.antisymm (genericPoint_specializes y)).eq
    have hgenptV : StackPoints.ofScheme aV (genericPoint U_V) =
        genericPoint (StackPoints V.W.toStack) := by
      have hη : genericPoint (StackPoints V.W.toStack) ⤳
          StackPoints.ofScheme aV (genericPoint U_V) :=
        genericPoint_specializes _
      obtain ⟨η', hsp, himage⟩ := etaleChart_lift_generization (V.W.toStackOver X)
        (closedSubstack_inherits_stack_properties X V) aV haV (genericPoint U_V) _ hη
      have hηeq : η' = genericPoint U_V :=
        TauCeti.mem_genericPoints_iff.mp hgmem η' hsp
      rw [← hηeq]
      exact himage
    obtain ⟨ξ0, hξ0, haWξ0⟩ : ∃ ξ0 : U_W, h ξ0 = genericPoint U_V ∧
        StackPoints.ofScheme ((schemeStackMap ρ).vcomp aH) ξ0 =
          genericPoint (StackPoints W.W.toStack) := by
      have hsurj : AlgebraicGeometry.Surjective h :=
        Stacks.AlgebraicGeometry.surjective_of_isIntegralHom_of_isDominant h
      obtain ⟨ξ0, hξ0⟩ := hsurj.surj (genericPoint U_V)
      refine ⟨ξ0, hξ0, ?_⟩
      have hη : genericPoint (StackPoints W.W.toStack) ⤳
          StackPoints.ofScheme ((schemeStackMap ρ).vcomp aH) ξ0 := by
        rw [specializes_iff_mem_closure, genericPoint_closure]
        exact Set.mem_univ _
      obtain ⟨ξ', hsp, himage⟩ := etaleChart_lift_generization (W.W.toStackOver S)
        (closedSubstack_inherits_stack_properties S W) ((schemeStackMap ρ).vcomp aH)
        haW ξ0 _ hη
      have hx : h.base ξ0 = genericPoint U_V := hξ0
      have hYη : h.base ξ' ⤳ genericPoint U_V := by
        have hmap := hsp.map h.continuous
        rwa [hx] at hmap
      have hηY : genericPoint U_V ⤳ h.base ξ' := by
        rw [specializes_iff_mem_closure, genericPoint_closure]
        exact Set.mem_univ _
      have hη' : h.base ξ' = genericPoint U_V := (hYη.antisymm hηY).eq
      have hξ'eq : ξ' = ξ0 :=
        (h.isDiscrete_preimage_singleton (genericPoint U_V)).eq_of_specializes hsp hη' hx
      rw [← hξ'eq]
      exact himage
    have hqgen : StackPoints.ofScheme (((schemeStackMap ρ).vcomp aH).vcomp q.left) ξ0 =
        genericPoint (StackPoints V.W.toStack) := by
      rw [← hcomm ξ0, hξ0]
      exact hgenptV
    intro ξ hξgen
    have haWξ : StackPoints.ofScheme ((schemeStackMap ρ).vcomp aH) ξ =
        genericPoint (StackPoints W.W.toStack) := by
      have hη : genericPoint (StackPoints W.W.toStack) ⤳
          StackPoints.ofScheme ((schemeStackMap ρ).vcomp aH) ξ := by
        rw [specializes_iff_mem_closure, genericPoint_closure]
        exact Set.mem_univ _
      obtain ⟨ξ', hsp, himage⟩ := etaleChart_lift_generization (W.W.toStackOver S)
        (closedSubstack_inherits_stack_properties S W) ((schemeStackMap ρ).vcomp aH)
        haW ξ _ hη
      have hξ'eq : ξ' = ξ := TauCeti.mem_genericPoints_iff.mp hξgen ξ' hsp
      rw [← hξ'eq]
      exact himage
    have hVξ : StackPoints.ofScheme aV (h ξ) =
        genericPoint (StackPoints V.W.toStack) := by
      have e1 : StackPoints.ofScheme (((schemeStackMap ρ).vcomp aH).vcomp q.left) ξ =
          StackPoints.ofScheme (((schemeStackMap ρ).vcomp aH).vcomp q.left) ξ0 := by
        have c1 := stackPointsMap_ofScheme_comp ((schemeStackMap ρ).vcomp aH) q.left ξ
        have c2 := stackPointsMap_ofScheme_comp ((schemeStackMap ρ).vcomp aH) q.left ξ0
        have c3 := congrArg (stackPointsMap q.left) (haWξ.trans haWξ0.symm)
        exact c1.symm.trans (c3.trans c2)
      exact (hcomm ξ).trans (e1.trans hqgen)
    exact (etaleChart_eq_of_specializes_of_map_eq (V.W.toStackOver X)
      (closedSubstack_inherits_stack_properties X V) aV haV (genericPoint U_V) (h ξ)
      (genericPoint_specializes (h ξ)) (hgenptV.trans hVξ.symm)).symm
  have hsub : genericPoints U_W ⊆ ((h ⁻¹ᵁ ΩV : U_W.Opens) : Set U_W) := by
    intro ξ hξ
    show h ξ ∈ ΩV
    rw [hgenW ξ hξ]
    exact hgenmem
  have hdenseΩW : Dense ((h ⁻¹ᵁ ΩV : U_W.Opens) : Set U_W) := by
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_univ_subset
    rw [← genericPoints.closure (α := U_W)]
    exact closure_mono hsub
  haveI : IsDominant (h ⁻¹ᵁ ΩV).ι := ⟨by
    show Dense (Set.range (h ⁻¹ᵁ ΩV).ι)
    rw [Scheme.Opens.range_ι]
    exact hdenseΩW⟩
  have hdρ' : IsDominant ((h ⁻¹ᵁ ΩV).ι ≫ ρ) :=
    (IsDominant.comp_iff (h ⁻¹ᵁ ΩV).ι ρ).mpr hdρ
  have hdsW' : IsDominant ((h ⁻¹ᵁ ΩV).ι ≫ sW) :=
    (IsDominant.comp_iff (h ⁻¹ᵁ ΩV).ι sW).mpr hdsW
  have hdh' : IsDominant (h ∣_ ΩV) :=
    (isDominant_morphismRestrict_iff h hΩVdense).mpr hdh
  have haV' : IsRepresentableWith (HoldsViaSome @Etale)
      ((schemeStackMap ΩV.ι).vcomp aV) :=
    compositionRepresentableEtale _ _
      (schemeStackMap_openImmersion_representableEtale ΩV.ι) haV
  have hcart' : IsTwoCartesian (schemeStackMap ((h ⁻¹ᵁ ΩV).ι ≫ ρ))
      (schemeStackMap (h ∣_ ΩV)) (aH.vcomp q.left)
      ((schemeStackMap ΩV.ι).vcomp aV) := by
    rw [schemeStackMap_comp_eq]
    exact isTwoCartesian_paste_left hcart
      (schemePullbackIsTwoCartesian (isPullback_morphismRestrict h ΩV).flip) rfl rfl
  have hcoarseV' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap ΩV.ι).vcomp aV).vcomp
        (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (ΩV.ι ≫ sV) ≫ jB))) := by
    obtain ⟨μ⟩ := hcoarseV
    have μ2 := (Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap ΩV.ι)
      (θ := aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (ι := HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)) ⟨μ⟩).as
    refine ⟨?_⟩
    have hcomp : yoneda.map (ΩV.ι ≫ sV) ≫ jB =
        yoneda.map ΩV.ι ≫ (yoneda.map sV ≫ jB) := by
      rw [yoneda.map_comp, CategoryTheory.Category.assoc]
    rw [hcomp]
    exact ((Pseudofunctor.StrongTrans.associator (schemeStackMap ΩV.ι) aV
        (selectedCoarseDenseAffineOpen X V).2.1.left).hom.as.vcomp μ2).vcomp
      (Pseudofunctor.ofPresheafMapComp (yoneda.map ΩV.ι) (yoneda.map sV ≫ jB)).inv.as
  have hcoarseW' : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((((schemeStackMap ((h ⁻¹ᵁ ΩV).ι ≫ ρ)).vcomp aH).vcomp
          (selectedCoarseDenseAffineOpen S W).2.1.left))
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map ((h ⁻¹ᵁ ΩV).ι ≫ sW) ≫ jA))) := by
    obtain ⟨μ⟩ := hcoarseW
    have μ2 := (Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap (h ⁻¹ᵁ ΩV).ι)
      (θ := (((schemeStackMap ρ).vcomp aH).vcomp
        (selectedCoarseDenseAffineOpen S W).2.1.left))
      (ι := HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA)) ⟨μ⟩).as
    refine ⟨?_⟩
    rw [schemeStackMap_comp_eq]
    have hcomp : yoneda.map ((h ⁻¹ᵁ ΩV).ι ≫ sW) ≫ jA =
        yoneda.map (h ⁻¹ᵁ ΩV).ι ≫ (yoneda.map sW ≫ jA) := by
      rw [yoneda.map_comp, CategoryTheory.Category.assoc]
    rw [hcomp]
    exact ((((Pseudofunctor.StrongTrans.associator
        ((schemeStackMap (h ⁻¹ᵁ ΩV).ι).vcomp (schemeStackMap ρ)) aH
        (selectedCoarseDenseAffineOpen S W).2.1.left).hom.as.vcomp
      (Pseudofunctor.StrongTrans.associator (schemeStackMap (h ⁻¹ᵁ ΩV).ι) (schemeStackMap ρ)
        (aH.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)).hom.as).vcomp
      (Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap (h ⁻¹ᵁ ΩV).ι)
        (θ := (schemeStackMap ρ).vcomp
          (aH.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left))
        (ι := ((schemeStackMap ρ).vcomp aH).vcomp
          (selectedCoarseDenseAffineOpen S W).2.1.left)
        ⟨(Pseudofunctor.StrongTrans.associator (schemeStackMap ρ) aH
          (selectedCoarseDenseAffineOpen S W).2.1.left).inv.as⟩).as).vcomp μ2).vcomp
      (Pseudofunctor.ofPresheafMapComp (yoneda.map (h ⁻¹ᵁ ΩV).ι)
        (yoneda.map sW ≫ jA)).inv.as
  have hfinV : IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))) :=
    genericFibreFiniteOfEtaleChart V B hB jB hjB U_V hintUV aV sV haV hcoarseV
  obtain ⟨hdsV', hposV'⟩ :=
    genericRankOpenRestrict (K := K) B hB U_V hintUV sV hdsV hfinV hposV ΩV hgenmem
      hintΩV (ΩV.ι ≫ sV) rfl
  refine ⟨(h ⁻¹ᵁ ΩV).toScheme, ΩV.toScheme, h ∣_ ΩV, (h ⁻¹ᵁ ΩV).ι ≫ ρ, ΩV.ι ≫ sV,
    (h ⁻¹ᵁ ΩV).ι ≫ sW, (schemeStackMap ΩV.ι).vcomp aV, inferInstance, hintΩV, hdρ',
    hdh', hdsW', hdsV', hΩVne, inferInstance, hflat, ?_, ?_, haV', hcart', hcoarseV',
    hcoarseW', ?_⟩
  · rw [← CategoryTheory.Category.assoc, morphismRestrict_ι, CategoryTheory.Category.assoc,
      heq1, ← CategoryTheory.Category.assoc]
  · rw [CategoryTheory.Category.assoc, heq2]
  · exact hposV'

end HodgeAtoms.Stack
