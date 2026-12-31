module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.two_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.restriction_map_to_space
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.two_fibre_product_equivalence_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.Swap

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The restricted 2-pullback square: for a stack map `πOver` to an algebraic
space `M` over `S` and a space map `k : A ⟶ M` over `S`, the restriction to `B`
of the native product `X ×_M A` is the 2-fibre product over `B` of the
associated map of the restricted `k` and the restricted `πOver`, with first
leg representing the native second projection to `A`. Here the restricted
spaces `M` and `A` over `B` are the objects `spaceRestriction` supplies,
while the restricted map is `spaceRestrictionMap` applied to `k`. No
flatness or moduli hypotheses are used. -/
@[blueprint "restriction_two_fibre_product"]
theorem exists_isTwoFibreProduct_restriction {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (M A : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (πOver : StackOver.Hom X (StackOver.ofAlgSpace M))
    (kSpace : A.left ⟶ M.left)
    (hkS : kSpace.hom ≫ M.hom.hom = A.hom.hom)
    (kOver : StackOver.Hom (StackOver.ofAlgSpace A) (StackOver.ofAlgSpace M))
    (hkOver : kOver.left = HodgeAtoms.Stack.ofPresheafHom kSpace.hom) :
    ∃ (f : toCatFiberedInGroupoids B S hS X ⟶
        Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor)
      (eAmap : toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace A) ⟶
        Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS A.left.obj A.hom.hom).toFunctor)
      (isoQ : (toCatFiberedInGroupoidsMap B S hS
            (StackOver.twoFibreProductSnd πOver kOver) ≫ eAmap) ≫
          (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS
            (spaceRestrictionMap kSpace.hom hkS)).val ≅
        toCatFiberedInGroupoidsMap B S hS
            (StackOver.twoFibreProductFst πOver kOver) ≫ f),
      (∀ a : ToBigFppfObj B S hS X,
        ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj
            (op a.base),
          x.1 = pt M.left.obj
              ((πOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj
                a.fiber) ∧
            f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) =
              ⟨a.base, Discrete.mk x⟩) ∧
      (∀ p : ToBigFppfObj B S hS (StackOver.twoFibreProduct πOver kOver),
        ∃ x : (spaceRestriction B S hS A.left.obj A.hom.hom).toFunctor.obj
            (op p.base),
          x.1 = pt A.left.obj
              (((StackOver.twoFibreProductSnd πOver kOver).left.app
                  (.mk (op p.base.left.obj))).toFunctor.obj p.fiber) ∧
            (toCatFiberedInGroupoidsMap B S hS
                (StackOver.twoFibreProductSnd πOver kOver) ≫
              eAmap).hom.obj (toCatFiberedInGroupoidsObj B S hS p) =
              ⟨p.base, Discrete.mk x⟩) ∧
      Nonempty (Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct
        (⟨toCatFiberedInGroupoids B S hS
            (StackOver.twoFibreProduct πOver kOver),
          toCatFiberedInGroupoidsMap B S hS
              (StackOver.twoFibreProductSnd πOver kOver) ≫ eAmap,
          toCatFiberedInGroupoidsMap B S hS
            (StackOver.twoFibreProductFst πOver kOver), isoQ⟩ :
          Stacks.CategoryTheory.Bicategory.TwoCommSq
            (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS
              (spaceRestrictionMap kSpace.hom hkS)).val f)) := by
  classical
  have pt_ofPresheafHom : ∀ {F G : SchemePresheaf.{u}} (α : F ⟶ G) (W : Scheme.{u})
      (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op W⟩),
      pt G (((HodgeAtoms.Stack.ofPresheafHom α).app ⟨op W⟩).toFunctor.obj x) =
        α.app (op W) (pt F x) := fun _ _ _ => rfl
  -- The equivalence in `CatFiberedInGroupoids` between the restriction of an
  -- algebraic space over `S` as a stack and as a space, for `N` over `S`.
  have mkSpaceEquiv : ∀ (N : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S)),
      ∃ e : Bicategory.Equivalence
          (toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N))
          (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
            (spaceRestriction B S hS N.left.obj N.hom.hom).toFunctor),
        e.hom.hom.toFunctor =
          toCatFiberedInGroupoidsToObj B S hS (StackOver.ofAlgSpace N) ⋙
            toSpaceRestrictionFunctor B hS N := by
    intro N
    have hw : (toCatFiberedInGroupoidsToObj B S hS (StackOver.ofAlgSpace N) ⋙
        toSpaceRestrictionFunctor B hS N) ⋙
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS N.left.obj N.hom.hom).toFunctor).val.p =
        (toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N)).val.p := by
      rw [Functor.assoc, (toSpaceRestrictionFunctor_isEquivalence B hS N).2.1,
        toCatFiberedInGroupoidsToObj_comp_proj]
    have hEquiv : (toCatFiberedInGroupoidsToObj B S hS (StackOver.ofAlgSpace N) ⋙
        toSpaceRestrictionFunctor B hS N).IsEquivalence := by
      haveI := (toSpaceRestrictionFunctor_isEquivalence B hS N).1
      infer_instance
    obtain ⟨F, hF, η, ε, hη, hε⟩ :=
      Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.isEquivalence_over
        (toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N)).val.p
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS N.left.obj N.hom.hom).toFunctor).val.p
        (toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N)).isFiberedInGroupoids
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS N.left.obj N.hom.hom).toFunctor).isFiberedInGroupoids
        _ hw hEquiv
    let hom1 : toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N) ⟶
        Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS N.left.obj N.hom.hom).toFunctor :=
      Bicategory.InducedBicategory.mkHom
        { toFunctor := toCatFiberedInGroupoidsToObj B S hS (StackOver.ofAlgSpace N) ⋙
            toSpaceRestrictionFunctor B hS N, w := hw }
    let inv1 : Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS N.left.obj N.hom.hom).toFunctor ⟶
        toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N) :=
      Bicategory.InducedBicategory.mkHom { toFunctor := F, w := hF }
    have hunit : 𝟙 (toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N)) ≅
        hom1 ≫ inv1 :=
      Bicategory.InducedBicategory.isoMk (BasedNatIso.mkNatIso η.symm (fun a => by
        simp only [Iso.symm_hom, ← Iso.app_inv]
        exact @CategoryTheory.IsHomLift.lift_id_inv _ _ _ _
          (toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N)).val.p
          ((toCatFiberedInGroupoids B S hS (StackOver.ofAlgSpace N)).val.p.obj a)
          _ _ (η.app a) (hη a)))
    have hcounit : inv1 ≫ hom1 ≅
        𝟙 (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS N.left.obj N.hom.hom).toFunctor) :=
      Bicategory.InducedBicategory.isoMk (BasedNatIso.mkNatIso ε hε)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit hunit hcounit, rfl⟩
  obtain ⟨eM, heM⟩ := mkSpaceEquiv M
  obtain ⟨eA, heA⟩ := mkSpaceEquiv A
  let πcat := toCatFiberedInGroupoidsMap B S hS πOver
  let kcat := toCatFiberedInGroupoidsMap B S hS kOver
  let assocMap := (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS
    (spaceRestrictionMap kSpace.hom hkS)).val
  let f : toCatFiberedInGroupoids B S hS X ⟶
      Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
        (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor :=
    πcat ≫ eM.hom
  -- The two underlying functors agree on objects.
  have hαobj : ∀ a : ToBigFppfObj B S hS (StackOver.ofAlgSpace A),
      ((eA.hom ≫ assocMap).hom.toFunctor).obj
          (toCatFiberedInGroupoidsObj B S hS a) =
        ((kcat ≫ eM.hom).hom.toFunctor).obj
          (toCatFiberedInGroupoidsObj B S hS a) := by
    intro a
    obtain ⟨xA, hxA1, hxA2⟩ := (toSpaceRestrictionFunctor_isEquivalence B hS A).2.2 a
    obtain ⟨xM, hxM1, hxM2⟩ := (toSpaceRestrictionFunctor_isEquivalence B hS M).2.2
      { base := a.base,
        fiber := (kOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber,
        str_eq := (kOver.str_app a.base.left.obj a.fiber).trans a.str_eq }
    have hsec : (spaceRestrictionMap kSpace.hom hkS).app (op a.base) xA = xM := by
      apply Subtype.ext
      have e1 : ((spaceRestrictionMap kSpace.hom hkS).app (op a.base) xA).1 =
          kSpace.hom.app (op a.base.left.obj) xA.1 :=
        spaceRestrictionMap_app kSpace.hom hkS (op a.base) xA
      rw [e1, hxA1, hxM1]
      have hpt : pt M.left.obj
            ((kOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) =
          kSpace.hom.app (op a.base.left.obj) (pt A.left.obj a.fiber) := by
        rw [hkOver]
        exact pt_ofPresheafHom kSpace.hom a.base.left.obj a.fiber
      exact hpt.symm
    have hL : ((eA.hom ≫ assocMap).hom.toFunctor).obj
          (toCatFiberedInGroupoidsObj B S hS a) =
        ⟨a.base, Discrete.mk ((spaceRestrictionMap kSpace.hom hkS).app
          (op a.base) xA)⟩ := by
      change (assocMap.hom.toFunctor).obj
        ((eA.hom.hom.toFunctor).obj (toCatFiberedInGroupoidsObj B S hS a)) = _
      rw [heA]
      change (Stacks.AlgebraicGeometry.Stack.associatedMap B S hS
          (spaceRestrictionMap kSpace.hom hkS)).val.hom.toFunctor.obj
        ((toSpaceRestrictionFunctor B hS A).obj
          ((toCatFiberedInGroupoidsToObj B S hS (StackOver.ofAlgSpace A)).obj
            (toCatFiberedInGroupoidsObj B S hS a))) = _
      rw [toCatFiberedInGroupoidsToObj_obj, hxA2]
      exact Stacks.AlgebraicGeometry.Stack.associatedMap_obj B S hS _ _
    have hR : ((kcat ≫ eM.hom).hom.toFunctor).obj
          (toCatFiberedInGroupoidsObj B S hS a) =
        ⟨a.base, Discrete.mk xM⟩ := by
      change (eM.hom.hom.toFunctor).obj
        ((kcat.hom.toFunctor).obj (toCatFiberedInGroupoidsObj B S hS a)) = _
      rw [heM]
      change (toSpaceRestrictionFunctor B hS M).obj
        ((toCatFiberedInGroupoidsToObj B S hS (StackOver.ofAlgSpace M)).obj
          ((kcat.hom.toFunctor).obj (toCatFiberedInGroupoidsObj B S hS a))) = _
      have hkobj : (kcat.hom.toFunctor).obj (toCatFiberedInGroupoidsObj B S hS a) =
          toCatFiberedInGroupoidsObj B S hS ((toBigFppfFunctor B S hS kOver).obj a) := by
        show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (toCatFiberedInGroupoidsMap B S hS kOver)).obj _ = _
        rw [homFunctor_toCatFiberedInGroupoidsMap_obj,
          toCatFiberedInGroupoidsToObj_obj]
      rw [hkobj, toCatFiberedInGroupoidsToObj_obj, toBigFppfFunctor_obj, hxM2]
    rw [hL, hR, hsec]
  have hαobj' : ∀ x : (toCatFiberedInGroupoids B S hS
        (StackOver.ofAlgSpace A)).val.obj,
      ((eA.hom ≫ assocMap).hom.toFunctor).obj x =
        ((kcat ≫ eM.hom).hom.toFunctor).obj x := by
    intro x
    rw [← toCatFiberedInGroupoidsObj_toCatFiberedInGroupoidsToObj_obj B S hS x]
    exact hαobj _
  have hα : eA.hom ≫ assocMap = kcat ≫ eM.hom :=
    Stacks.AlgebraicGeometry.Stack.hom_ext_of_obj B S hS hαobj'
  let α : eA.hom ≫ assocMap ≅ kcat ≫ eM.hom := eqToIso hα
  -- The native square, swapped.
  obtain ⟨eNat, ⟨hNat⟩⟩ := exists_isTwoFibreProduct_toCatFiberedInGroupoids
    B S hS πOver kOver
  let Pnat : Stacks.CategoryTheory.Bicategory.TwoCommSq πcat kcat := ⟨_, _, _, eNat⟩
  have hPswap : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct Pnat.swap :=
    Stacks.CategoryTheory.Bicategory.isTwoFibreProduct_swap hNat
  obtain ⟨isoQ, ⟨hQ⟩⟩ := isTwoFibreProduct_transportEquivalences hPswap eA eM α
    (Iso.refl _)
  -- The object formula for `f`.
  have hfform : ∀ a : ToBigFppfObj B S hS X,
      ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj
          (op a.base),
        x.1 = pt M.left.obj
            ((πOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj
              a.fiber) ∧
          f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) =
            ⟨a.base, Discrete.mk x⟩ := by
    intro a
    obtain ⟨xM, hxM1, hxM2⟩ := (toSpaceRestrictionFunctor_isEquivalence B hS M).2.2
      { base := a.base,
        fiber := (πOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber,
        str_eq := (πOver.str_app a.base.left.obj a.fiber).trans a.str_eq }
    refine ⟨⟨pt M.left.obj
        ((πOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber),
      (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op a.base) _).2
        ((πOver.str_app a.base.left.obj a.fiber).trans a.str_eq)⟩, rfl, ?_⟩
    have hxMeq : xM = ⟨pt M.left.obj
        ((πOver.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber),
      (mem_spaceRestriction_iff B S hS M.left.obj M.hom.hom (op a.base) _).2
        ((πOver.str_app a.base.left.obj a.fiber).trans a.str_eq)⟩ :=
      Subtype.ext hxM1
    change (eM.hom.hom.toFunctor).obj
      ((πcat.hom.toFunctor).obj (toCatFiberedInGroupoidsObj B S hS a)) = _
    rw [heM]
    change (toSpaceRestrictionFunctor B hS M).obj
      ((toCatFiberedInGroupoidsToObj B S hS (StackOver.ofAlgSpace M)).obj
        ((πcat.hom.toFunctor).obj (toCatFiberedInGroupoidsObj B S hS a))) = _
    have hπobj : (πcat.hom.toFunctor).obj (toCatFiberedInGroupoidsObj B S hS a) =
        toCatFiberedInGroupoidsObj B S hS
          ((toBigFppfFunctor B S hS πOver).obj a) := by
      show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (toCatFiberedInGroupoidsMap B S hS πOver)).obj _ = _
      rw [homFunctor_toCatFiberedInGroupoidsMap_obj,
        toCatFiberedInGroupoidsToObj_obj]
    rw [hπobj, toCatFiberedInGroupoidsToObj_obj, toBigFppfFunctor_obj, hxM2,
      hxMeq]
  -- The object formula for the first leg, representing the native `snd`.
  have hfstform : ∀ p : ToBigFppfObj B S hS (StackOver.twoFibreProduct πOver kOver),
      ∃ x : (spaceRestriction B S hS A.left.obj A.hom.hom).toFunctor.obj
          (op p.base),
        x.1 = pt A.left.obj
            (((StackOver.twoFibreProductSnd πOver kOver).left.app
                (.mk (op p.base.left.obj))).toFunctor.obj p.fiber) ∧
          (toCatFiberedInGroupoidsMap B S hS
              (StackOver.twoFibreProductSnd πOver kOver) ≫ eA.hom).hom.obj
            (toCatFiberedInGroupoidsObj B S hS p) =
            ⟨p.base, Discrete.mk x⟩ := by
    intro p
    obtain ⟨xA, hxA1, hxA2⟩ := (toSpaceRestrictionFunctor_isEquivalence B hS A).2.2
      { base := p.base,
        fiber := ((StackOver.twoFibreProductSnd πOver kOver).left.app
          (.mk (op p.base.left.obj))).toFunctor.obj p.fiber,
        str_eq := ((StackOver.twoFibreProductSnd πOver kOver).str_app p.base.left.obj
          p.fiber).trans p.str_eq }
    refine ⟨⟨pt A.left.obj
        (((StackOver.twoFibreProductSnd πOver kOver).left.app
            (.mk (op p.base.left.obj))).toFunctor.obj p.fiber),
      (mem_spaceRestriction_iff B S hS A.left.obj A.hom.hom (op p.base) _).2
        (((StackOver.twoFibreProductSnd πOver kOver).str_app p.base.left.obj
          p.fiber).trans p.str_eq)⟩, rfl, ?_⟩
    have hxAeq : xA = ⟨pt A.left.obj
        (((StackOver.twoFibreProductSnd πOver kOver).left.app
            (.mk (op p.base.left.obj))).toFunctor.obj p.fiber),
      (mem_spaceRestriction_iff B S hS A.left.obj A.hom.hom (op p.base) _).2
        (((StackOver.twoFibreProductSnd πOver kOver).str_app p.base.left.obj
          p.fiber).trans p.str_eq)⟩ :=
      Subtype.ext hxA1
    change (eA.hom.hom.toFunctor).obj
      (((toCatFiberedInGroupoidsMap B S hS
        (StackOver.twoFibreProductSnd πOver kOver)).hom.toFunctor).obj
        (toCatFiberedInGroupoidsObj B S hS p)) = _
    rw [heA]
    change (toSpaceRestrictionFunctor B hS A).obj
      ((toCatFiberedInGroupoidsToObj B S hS (StackOver.ofAlgSpace A)).obj
        (((toCatFiberedInGroupoidsMap B S hS
          (StackOver.twoFibreProductSnd πOver kOver)).hom.toFunctor).obj
          (toCatFiberedInGroupoidsObj B S hS p))) = _
    have hsndobj : ((toCatFiberedInGroupoidsMap B S hS
          (StackOver.twoFibreProductSnd πOver kOver)).hom.toFunctor).obj
          (toCatFiberedInGroupoidsObj B S hS p) =
        toCatFiberedInGroupoidsObj B S hS
          ((toBigFppfFunctor B S hS
            (StackOver.twoFibreProductSnd πOver kOver)).obj p) := by
      show (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (toCatFiberedInGroupoidsMap B S hS
          (StackOver.twoFibreProductSnd πOver kOver))).obj _ = _
      rw [homFunctor_toCatFiberedInGroupoidsMap_obj,
        toCatFiberedInGroupoidsToObj_obj]
    rw [hsndobj, toCatFiberedInGroupoidsToObj_obj, toBigFppfFunctor_obj, hxA2,
      hxAeq]
  exact ⟨f, eA.hom, isoQ, hfform, hfstform, ⟨hQ⟩⟩

end HodgeAtoms.Stack.StacksBridge
