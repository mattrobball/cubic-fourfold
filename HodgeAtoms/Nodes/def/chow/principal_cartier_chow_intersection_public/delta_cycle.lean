module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.rational_chow_finsupp_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

/-! # The supported Cartier intersection on cycles -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- A closed substack of `X` which is the fibre product of `X` with a closed substack `W` of `Y` is the
inverse image of `W`. -/
theorem closedSubstack_eq_inverseImage_of_isTwoCartesian {S : Scheme.{u}} {X Y : StackOver S}
    (g : StackOver.Hom X Y) (W : ClosedSubstack Y.X) (F : ClosedSubstack X.X)
    (f : StackInGroupoids.Hom F.toStack W.toStack)
    (h : IsTwoCartesian f (F.inclusionOver X).left (W.inclusionOver Y).left g.left) :
    F = W.inverseImage g.left := by
  obtain ⟨cell, hE⟩ := h.exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (W.inclusionOver Y).left g.left f (F.inclusionOver X).left cell
  refine le_antisymm ?_ ?_
  · refine ClosedSubstack.le_iff.2 fun T x hx => (W.mem_inverseImage_iff g.left T x).2 ?_
    let v : (F.objects.prop T).FullSubcategory := ⟨x, hx⟩
    let e := ((L.app T).toFunctor.obj v).iso
    haveI : (W.objects.prop T).IsClosedUnderIsomorphisms :=
      W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (W.objects.prop T).prop_of_iso e ((L.app T).toFunctor.obj v).fst.property
  · refine ClosedSubstack.le_iff.2 fun T x hx' => ?_
    have hx := (W.mem_inverseImage_iff g.left T x).1 hx'
    let w : (W.objects.prop T).FullSubcategory := ⟨(g.left.app T).toFunctor.obj x, hx⟩
    let p : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (W.inclusionOver Y).left g.left).obj T :=
      ⟨w, x, Iso.refl _⟩
    letI : ((L.app T).toFunctor).EssSurj := (hE T.as).essSurj
    let v := (L.app T).toFunctor.objPreimage p
    let e := (L.app T).toFunctor.objObjPreimageIso p
    have eX : ((F.inclusionOver X).left.app T).toFunctor.obj v ≅ x :=
      ⟨e.hom.snd, e.inv.snd,
        congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd e.hom_inv_id,
        congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd e.inv_hom_id⟩
    haveI : (F.objects.prop T).IsClosedUnderIsomorphisms :=
      F.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (F.objects.prop T).prop_of_iso eX v.property

open Classical in
/-- The supported Cartier intersection `δ` of a cycle class is the class of the cycle obtained by
intersecting every component not contained in the zero fibre `C` with `C`. -/
theorem principalCartierChowIntersection_mk
    {K : Type u} [Field K] {D : StackOver (Spec (CommRingCat.of K))}
    (hD : IsSeparatedDMFiniteType D) (C : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D)) (a : ℤ)
    (δ : rationalChowGroup D.X (a + 1) →ₗ[ℚ] rationalChowGroup C.toStack a)
    (hδ : ∀ V : IntegralSubstack.IntegralClosedSubstack D,
        V.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) → 0 ≤ a + 1 →
          let cl := closedSubstackFundamentalChowClass D hD V.W (a + 1)
          (V.W ≤ C → δ cl = 0) ∧
          (¬ V.W ≤ C →
            ∃ F : ClosedSubstack C.toStack,
            ∃ f : StackInGroupoids.Hom F.toStack V.W.toStack,
              IsTwoCartesian f (F.inclusionOver (C.toStackOver D)).left
                (V.W.inclusionOver D).left (C.inclusionOver D).left ∧
              δ cl = closedSubstackFundamentalChowClass (C.toStackOver D) hC F a))
    (c : rationalCycleGroupDMStack D hD.1 hD.2.1 hD.2.2 (a + 1)) :
    δ ((rationalChowQuotientComparison D hD (a + 1)).exists.choose (Submodule.Quotient.mk c)) =
      (rationalChowQuotientComparison (C.toStackOver D) hC a).exists.choose
        (Submodule.Quotient.mk
          (Finsupp.linearCombination ℚ (fun V : {W : IntegralSubstack.IntegralClosedSubstack D //
              W.dimension = WithBot.some (Int.toNat (a + 1) : ℕ∞) ∧ 0 ≤ a + 1} =>
            if V.1.W ≤ C then 0 else
              (closedSubstackFundamentalCycle_existsUnique (C.toStackOver D) hC
                (V.1.W.inverseImage (C.inclusionOver D).left) a).exists.choose) c)) := by
  let RD := rationalEquivalenceSubspace K D hD (a + 1)
  let RC := rationalEquivalenceSubspace K (C.toStackOver D) hC a
  let eD := (rationalChowQuotientComparison D hD (a + 1)).exists.choose
  let eC := (rationalChowQuotientComparison (C.toStackOver D) hC a).exists.choose
  let L : rationalCycleGroupDMStack D hD.1 hD.2.1 hD.2.2 (a + 1) →ₗ[ℚ]
      rationalCycleGroupDMStack (C.toStackOver D) hC.1 hC.2.1 hC.2.2 a :=
    Finsupp.linearCombination ℚ fun V =>
      if V.1.W ≤ C then 0 else
        (closedSubstackFundamentalCycle_existsUnique (C.toStackOver D) hC
          (V.1.W.inverseImage (C.inclusionOver D).left) a).exists.choose
  suffices h : δ ∘ₗ eD.toLinearMap ∘ₗ RD.mkQ = eC.toLinearMap ∘ₗ RC.mkQ ∘ₗ L from
    LinearMap.congr_fun h c
  refine Finsupp.lhom_ext' fun V => LinearMap.ext_ring ?_
  have hcl := closedSubstackFundamentalChowClass_eq_quotient_single hD V.1 (a + 1) V.2
  have hL : L (Finsupp.single V 1) = if V.1.W ≤ C then 0 else
        (closedSubstackFundamentalCycle_existsUnique (C.toStackOver D) hC
          (V.1.W.inverseImage (C.inclusionOver D).left) a).exists.choose :=
    (Finsupp.linearCombination_single ℚ 1 V).trans (one_smul ℚ _)
  refine (congrArg δ hcl.symm).trans (Eq.trans ?_
    (congrArg (fun m => eC (Submodule.Quotient.mk m)) hL.symm))
  by_cases hVC : V.1.W ≤ C
  · rw [ite_eq_left hVC]
    refine ((hδ V.1 V.2.1 V.2.2).1 hVC).trans ?_
    exact ((congrArg eC (Submodule.Quotient.mk_zero RC)).trans (map_zero eC)).symm
  · rw [ite_eq_right hVC]
    obtain ⟨F, f, hsq, hval⟩ := (hδ V.1 V.2.1 V.2.2).2 hVC
    have hF := closedSubstack_eq_inverseImage_of_isTwoCartesian (C.inclusionOver D) V.1.W F f hsq
    exact hval.trans (congrArg
      (fun G => closedSubstackFundamentalChowClass (C.toStackOver D) hC G a) hF)

end HodgeAtoms.Stack
