module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.mixed_torsor_canonical_map_gen
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.presentation_forget_iso
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-! # Canonical torsor morphism on an Edidin–Graham mixed quotient -/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

private theorem discrete_hom_eq {α : Type*} {a b : Discrete α} (f g : a ⟶ b) : f = g := by
  cases f
  cases g
  rfl

private theorem natTrans_to_const_naturality {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {c₀ : C} (nu : 𝟭 C ⟶ (Functor.const C).obj c₀) {d₀ : D} (toD : F.obj c₀ ⟶ d₀)
    {x y : C} (f : x ⟶ y) :
    F.map f ≫ (F.map (nu.app y) ≫ toD) = (F.map (nu.app x) ≫ toD) ≫ 𝟙 d₀ := by
  rw [Category.comp_id, ← Category.assoc, ← F.map_comp]
  have h : f ≫ nu.app y = nu.app x :=
    (nu.naturality f).trans (Category.comp_id (f := (nu.app x : x ⟶ c₀)))
  rw [h]

private def natTrans_to_const {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {c₀ : C} (nu : 𝟭 C ⟶ (Functor.const C).obj c₀) {d₀ : D} (toD : F.obj c₀ ⟶ d₀) :
    F ⟶ (Functor.const C).obj d₀ where
  app x := F.map (nu.app x) ≫ toD
  naturality {_ _} f := natTrans_to_const_naturality nu toD f

private def natTrans_whiskerRight_const {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ D} {d₀ : D} (α : F ⟶ (Functor.const C).obj d₀) (G : D ⥤ E) :
    F ⋙ G ⟶ (Functor.const C).obj (G.obj d₀) where
  app x := G.map (α.app x)
  naturality {_ _} f := by
    change G.map (F.map f) ≫ G.map (α.app _) = G.map (α.app _) ≫ 𝟙 (G.obj d₀)
    rw [← G.map_comp, ← G.map_id, ← G.map_comp]
    exact congrArg G.map (α.naturality f)

/-- `stackActionQuotientForget` equals `StackOver.ofSliceMap` of `stackActionQuotientSliceForget`. -/
theorem stackActionQuotientForget_eq {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let hP := stackActionQuotient_isStack G F A P.1 P.2.val P.2.property
    let hHgrp : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := fun U =>
      inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop))
    let hHs : H.IsStack (Scheme.fppfTopology.over S) := quotientSlice_isStack G.X (Over.mk (𝟙 S))
    stackActionQuotientForget G F A =
      StackOver.ofSliceMap hP.1 hHgrp hP.2 hHs (stackActionQuotientSliceForget G F A) := by
  rfl

/-- Canonical natural transformation sending every scheme-valued point of the algebraic-space
stack of a scheme `B` over `S` to the identity point `𝟙 B`. -/
def schemeToIdNat {S B : Scheme.{0}} (p : B ⟶ S) :
    𝟭 (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map p))).X.toSchPseudofunctor.CoGrothendieck ⟶
      (Functor.const _).obj ⟨B, ⟨⟨𝟙 B⟩⟩⟩ where
  app x := ⟨x.fiber.down.as, Discrete.eqToHom (Category.comp_id x.fiber.down.as).symm⟩
  naturality {x y} f := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ ?_
    · change f.base ≫ y.fiber.down.as = x.fiber.down.as
      exact (Discrete.eq_of_hom f.fiber).symm
    · exact discrete_hom_eq _ _

/-- The base morphism of `schemeToIdNat p` at `x` is `x.fiber.down.as`. -/
theorem schemeToIdNat_app_base {S B : Scheme.{0}} (p : B ⟶ S)
    (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map p))).X.toSchPseudofunctor.CoGrothendieck) :
    ((schemeToIdNat p).app x).base = x.fiber.down.as := by
  rfl

/-- Canonical natural transformation in `(sliceExtension H).CoGrothendieck` from the torsor
classified by `a.classifying` to the pair's universal torsor over `a.pair.quotient.left`. -/
private def classifyingToPairTorsorSlice {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    Pseudofunctor.CoGrothendieck.map a.classifying.left ⟶
      (Functor.const _).obj
        (⟨a.pair.quotient.left,
          SliceExtension.mk a.pair.quotient.hom a.pair.torsorObject⟩ :
          (sliceExtension (quotientSlice
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
            (Over.mk (𝟙 (Spec (CommRingCat.of k)))))).CoGrothendieck) :=
  let H := quotientSlice (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  natTrans_to_const (schemeToIdNat a.pair.quotient.hom)
    ((Pseudofunctor.CoGrothendieck.ι (sliceExtension H) a.pair.quotient.left).map
      a.classifies.some.hom)

/-- Canonical natural transformation from the torsor classified by `a.classifying` on any test
scheme to the pair's universal torsor `t = ⟨B, a.pair.torsorObject⟩`. -/
def classifyingToPairTorsor {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    Pseudofunctor.CoGrothendieck.map a.classifying.left ⋙
        sliceExtensionTotalComparison
          (quotientSlice (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
            (Over.mk (𝟙 (Spec (CommRingCat.of k))))) ⟶
      (Functor.const _).obj ⟨a.pair.quotient, a.pair.torsorObject⟩ :=
  let H := quotientSlice (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
    (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  natTrans_whiskerRight_const (classifyingToPairTorsorSlice a) (sliceExtensionTotalComparison H)

/-- `classifyingToPairTorsor` lifts the scheme morphism `y.fiber.down.as : y.base ⟶ a.pair.quotient.left`. -/
theorem classifyingToPairTorsor_isHomLift {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (y : (StackOver.ofAlgSpace
      (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor.CoGrothendieck) :
    let H := quotientSlice (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
      (Over.mk (𝟙 (Spec (CommRingCat.of k))))
    (totalProj H).IsHomLift (show y.base ⟶ a.pair.quotient.left from y.fiber.down.as)
      ((classifyingToPairTorsor a).app y) := by
  intro H
  refine IsHomLift.of_fac (p := totalProj H)
    (show y.base ⟶ a.pair.quotient.left from y.fiber.down.as) _
    ((Pseudofunctor.CoGrothendieck.map a.classifying.left).obj y).fiber.2 rfl ?_
  have hb := sliceExtensionTotalComparison_map_base_left H ((classifyingToPairTorsorSlice a).app y)
  have hbase : ((classifyingToPairTorsorSlice a).app y).base = y.fiber.down.as := by
    change y.fiber.down.as ≫ 𝟙 a.pair.quotient.left = y.fiber.down.as
    exact Category.comp_id _
  rw [hbase] at hb
  exact hb.symm

/-- Transport `StackOver.ofSliceMapComparison` along an equality `hq : q = StackOver.ofSliceMap ...`
without unfolding `StackOver.ofSliceMap`. -/
def ofSliceMapComparisonTransport {S : Scheme.{0}}
    {F_P H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F_P.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F_P.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F_P ⟶ H)
    (q : StackOver.Hom (StackOver.ofSlice F_P hFG hFS) (StackOver.ofSlice H hHG hHS))
    (hq : q = StackOver.ofSliceMap hFG hHG hFS hHS α) :
    Pseudofunctor.CoGrothendieck.map q.left ⋙ sliceExtensionTotalComparison H ≅
      sliceExtensionTotalComparison F_P ⋙ Pseudofunctor.CoGrothendieck.map α :=
  eqToIso (congrArg (fun M => Pseudofunctor.CoGrothendieck.map M.left ⋙
      sliceExtensionTotalComparison H) hq) ≪≫
    StackOver.ofSliceMapComparison hFG hHG hFS hHS α

/-- When `hq = rfl`, `ofSliceMapComparisonTransport` simplifies to `StackOver.ofSliceMapComparison`. -/
theorem ofSliceMapComparisonTransport_rfl {S : Scheme.{0}}
    {F_P H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F_P.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F_P.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F_P ⟶ H) :
    ofSliceMapComparisonTransport hFG hHG hFS hHS α (StackOver.ofSliceMap hFG hHG hFS hHS α) rfl =
      StackOver.ofSliceMapComparison hFG hHG hFS hHS α := by
  dsimp only [ofSliceMapComparisonTransport, eqToIso_refl]
  exact Iso.refl_trans _

/-- Total-category comparison isomorphism for `stackActionQuotientForget`, transported cleanly
from `StackOver.ofSliceMapComparison` without unfolding `StackOver.ofSliceMap`. -/
def stackActionQuotientForgetComparison {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget G F A).left ⋙
      sliceExtensionTotalComparison H ≅
    sliceExtensionTotalComparison P.1 ⋙
      Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A) :=
  let S := Spec (CommRingCat.of k)
  let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
  let P := stackActionQuotientSlicePresentation G F A
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  let hP := stackActionQuotient_isStack G F A P.1 P.2.val P.2.property
  let hHgrp : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := fun U =>
    inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop))
  let hHs : H.IsStack (Scheme.fppfTopology.over S) := quotientSlice_isStack G.X (Over.mk (𝟙 S))
  ofSliceMapComparisonTransport hP.1 hHgrp hP.2 hHs
    (stackActionQuotientSliceForget G F A) (stackActionQuotientForget G F A)
    (stackActionQuotientForget_eq (r := r) F A)

/-- Definitional unfolding of `stackActionQuotientForgetComparison`. -/
theorem stackActionQuotientForgetComparison_eq {k : Type} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let hP := stackActionQuotient_isStack G F A P.1 P.2.val P.2.property
    let hHgrp : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := fun U =>
      inferInstanceAs (IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U.unop))
    let hHs : H.IsStack (Scheme.fppfTopology.over S) := quotientSlice_isStack G.X (Over.mk (𝟙 S))
    stackActionQuotientForgetComparison (r := r) F A =
      ofSliceMapComparisonTransport hP.1 hHgrp hP.2 hHs
        (stackActionQuotientSliceForget G F A) (stackActionQuotientForget G F A)
        (stackActionQuotientForget_eq (r := r) F A) := by
  rfl

/-- The canonical torsor morphism on the total category of the mixed quotient `a.mixed q`,
obtained by following the presentation-forget isomorphism, the 2-fibre-product commutation
2-cell, and the classifying isomorphism `a.classifies` to `t = ⟨B, a.pair.torsorObject⟩`. -/
def mixedCanonicalTorsorMap {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    (Pseudofunctor.CoGrothendieck.map
        (a.toQuotient (stackActionQuotientForget
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F A)).left ⋙
      sliceExtensionTotalComparison
        (stackActionQuotientSlicePresentation
          (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F A).1 ⋙
      (stackActionQuotientSlicePresentation
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) F A).2.val.functor) ⋙
      Pseudofunctor.CoGrothendieck.forget _ ⟶
    (Functor.const _).obj
      (⟨a.pair.quotient, a.pair.torsorObject⟩ :
        (quotientSlice (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X
          (Over.mk (𝟙 (Spec (CommRingCat.of k))))).CoGrothendieck) :=
  let S := Spec (CommRingCat.of k)
  let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
  let P := stackActionQuotientSlicePresentation G F A
  let H := quotientSlice G.X (Over.mk (𝟙 S))
  mixedCanonicalTorsorMapGen
    (stackActionQuotientForget G F A).left
    a.classifying.left
    (sliceExtensionTotalComparison P.1)
    (sliceExtensionTotalComparison H)
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A))
    (stackActionQuotientForgetComparison (r := r) F A).inv
    P.2.val.functor
    (Pseudofunctor.CoGrothendieck.forget _)
    (stackActionQuotientSlicePresentationForgetIso G F A).inv
    ⟨a.pair.quotient, a.pair.torsorObject⟩
    (classifyingToPairTorsor a)

/-- Definitional unfolding of `mixedCanonicalTorsorMap` into `mixedCanonicalTorsorMapGen`. -/
theorem mixedCanonicalTorsorMap_eq {k : Type} [Field k] {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d)
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))) F.val) :
    let S := Spec (CommRingCat.of k)
    let G := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let P := stackActionQuotientSlicePresentation G F A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    mixedCanonicalTorsorMap a F A =
      mixedCanonicalTorsorMapGen
        (stackActionQuotientForget G F A).left
        a.classifying.left
        (sliceExtensionTotalComparison P.1)
        (sliceExtensionTotalComparison H)
        (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G F A))
        (stackActionQuotientForgetComparison (r := r) F A).inv
        P.2.val.functor
        (Pseudofunctor.CoGrothendieck.forget _)
        (stackActionQuotientSlicePresentationForgetIso G F A).inv
        ⟨a.pair.quotient, a.pair.torsorObject⟩
        (classifyingToPairTorsor a) := by
  rfl

end HodgeAtoms.Stack
