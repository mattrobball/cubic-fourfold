module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionOnArrow
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp

import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import StacksFrontier.CategoryTheory.Monoidal.BraidedEquivalenceInverse
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionOnArrow_map_inclusion

public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L

local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

variable (K : PicardStackScalarCompatibility LP LQ F)

set_option hygiene false in
local notation "point(" P ", " s ", " e ")" =>
  (CategoricalPullback.mk (Discrete.mk (s), (e).base) (e) (Iso.refl _) : (D(P)).obj _)

local notation "at(" f ", " T ")" => ((f).app (T)).toFunctor
local notation "component(" i ", " T ", " a ")" => ((i).hom.as.app (T)).toNatTrans.app (a)
local notation "act(" L ", " T ", " s ", " e ")" => at(γ(L), T).obj (point(_, s, e))

local notation "Gₑ(" G ")" => totalStackMorphism (G).toStrongTrans
local notation "βG(" G ", " K ")" => totalStackEquivariance LQ LP (G) (K)
local notation "ζG(" G ", " T ", " x ")" => (totalStackZeroComparisonApp LQ LP (G) (T) (x)).hom


set_option backward.isDefEq.respectTransparency false in
/-- Transport a scalar comparison across a fibre equivalence by lifting the
conjugated comparison through the forward functor. -/
private noncomputable def totalStackScalarEquivalence_inverseScalarIso
    (K : PicardStackScalarCompatibility LP LQ F)
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence)
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c)) :
    LQ.scalar c s ⋙ ((G).toStrongTrans.app ⟨op c⟩).toFunctor ≅ ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ LP.scalar c s := by
  letI : F₀(c).IsEquivalence := hF c
  let eC := F₀(c).asEquivalence
  let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
  refine NatIso.ofComponents (fun q =>
    eC.fullyFaithfulFunctor.preimageIso
      (εc.app ((LQ.scalar c s).obj q) ≪≫
        (LQ.scalar c s).mapIso (εc.app q).symm ≪≫
        ((K.scalarIso c s).app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q)).symm)) ?_
  intro q q' f
  apply eC.functor.map_injective
  simp only [Functor.map_comp, Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.map_preimage, Functor.comp_obj, Functor.comp_map,
    Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom]
  have hmid :
      (LQ.scalar c s).map f ≫ (LQ.scalar c s).map (εc.inv.app q') =
        (LQ.scalar c s).map (εc.inv.app q) ≫
          (LQ.scalar c s).map ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map f) := by
    calc
      _ = (LQ.scalar c s).map (f ≫ εc.inv.app q') :=
        (LQ.scalar c s).map_comp f (εc.inv.app q') |>.symm
      _ = (LQ.scalar c s).map (εc.inv.app q ≫ (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map f) := by
        congr 1
        simpa only [Functor.id_map] using εc.inv.naturality f
      _ = _ := (LQ.scalar c s).map_comp (εc.inv.app q) ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map f)
  have hK :
      (LQ.scalar c s).map ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map f) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q') =
        (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
          F₀(c).map ((LP.scalar c s).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map f)) := by
    simpa only [Functor.comp_map] using
      (K.scalarIso c s).inv.naturality (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map f)
  have h1 := congrArg
    (fun g => g ≫ (LQ.scalar c s).map (εc.inv.app q') ≫
      (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q'))
    (εc.hom.naturality ((LQ.scalar c s).map f))
  have h2 := congrArg
    (fun g => εc.hom.app ((LQ.scalar c s).obj q) ≫ g ≫
      (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q')) hmid
  have h3 := congrArg
    (fun g => (εc.hom.app ((LQ.scalar c s).obj q) ≫
      (LQ.scalar c s).map (εc.inv.app q)) ≫ g) hK
  have h1' := by
    simpa only [Functor.comp_map, Functor.id_map, Category.assoc] using h1
  have h2' := by
    simpa only [Category.assoc] using h2
  have h3' := by
    simpa only [Category.assoc] using h3
  simpa only [eC, Functor.asEquivalence_functor, Functor.comp_map,
    Functor.id_map, Category.assoc] using
    h1'.trans (h2'.trans h3')

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- For linear Picard-stack pseudofunctors on the Grothendieck category of a
test-category pseudofunctor, a fibrewise equivalence has an additive inverse.
The induced total pseudofunctors on the test category are projected to the base
pseudofunctor, and the unit and counit are invertible modifications over that
base. -/
def IsTotalStackScalarEquivalence
    (K : PicardStackScalarCompatibility LP LQ F)
    (β : γ(LP) ≫ Fₑ ≅ Dₑ ≫ γ(LQ)) (ζ : z(LP) ≫ Fₑ ≅ z(LQ)) : Prop :=
  ∃ (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (KG : PicardStackScalarCompatibility LQ LP G)
    (η : 𝟙 (totalStack P) ≅ Fₑ ≫ Gₑ(G)) (ε : Gₑ(G) ≫ Fₑ ≅ 𝟙 (totalStack Q)),
    leftZigzagIso η ε = λ_ Fₑ ≪≫ (ρ_ Fₑ).symm ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
      (component(η, T, e)).base = 𝟙 e.base) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
      (component(ε, T, e)).base = 𝟙 e.base) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (totalStack P).obj T),
      component(η, T, act(LP, T, s, e)) ≫
          at(Gₑ(G), T).map (component(β, T, point(P, s, e))) ≫
          component(βG(G, KG), T, point(Q, s, at(Fₑ, T).obj e)) =
        scalarActionOnArrow LP T s (component(η, T, e))) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (totalStack Q).obj T),
      at(Fₑ, T).map (component(βG(G, KG), T, point(Q, s, e))) ≫
          component(β, T, point(P, s, at(Gₑ(G), T).obj e)) ≫
          scalarActionOnArrow LQ T s (component(ε, T, e)) =
        component(ε, T, act(LQ, T, s, e))) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
      component(η, T, at(z(LP), T).obj x) ≫
          at(Gₑ(G), T).map (component(ζ, T, x)) ≫ ζG(G, T, x) = 𝟙 _) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
      at(Fₑ, T).map (ζG(G, T, x)) ≫ component(ζ, T, x) =
        component(ε, T, at(z(LQ), T).obj x))

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_scalar_inverse_picard"]
private theorem totalStackScalarEquivalence_inversePicard
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence) :
    ∃ (G : PicardStackMorphism Q P
        (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
      (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
      (εP : @CategoryTheory.Iso (Q ⟶ Q) _ (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q)),
      leftZigzagIso ηP εP =
        CategoryTheory.Pseudofunctor.StrongTrans.leftUnitor F.toStrongTrans ≪≫
          (CategoryTheory.Pseudofunctor.StrongTrans.rightUnitor F.toStrongTrans).symm ∧
      (∀ c : X.CoGrothendieck,
        letI := LP.monoidal c; letI := LQ.monoidal c
        letI := LP.symmetric c; letI := LQ.symmetric c
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 P) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (P.obj ⟨op c⟩)).LaxMonoidal)
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (F.toStrongTrans.vcomp G.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((F.comp G).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        NatTrans.IsMonoidal ((ηP.hom.as.app ⟨op c⟩).toNatTrans)) ∧
      (∀ c : X.CoGrothendieck,
        letI := LP.monoidal c; letI := LQ.monoidal c
        letI := LP.symmetric c; letI := LQ.symmetric c
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
        NatTrans.IsMonoidal ((εP.hom.as.app ⟨op c⟩).toNatTrans)) := by
  haveI : ∀ a : LocallyDiscrete X.CoGrothendieckᵒᵖ,
      (F.toStrongTrans.app a).toFunctor.IsEquivalence := fun a => hF a.as.unop
  let e := F.toStrongTrans.equivalenceOfIsEquivalence
  let G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f) :=
    { toStrongTrans := e.inv
      braided := by
              intro X
              let c := X.as.unop
              letI := LP.monoidal c
              letI := LQ.monoidal c
              letI := LP.symmetric c
              letI := LQ.symmetric c
              letI := F.braided ⟨op c⟩
              haveI : (F₀(c).asEquivalence).functor.Braided := F.braided ⟨op c⟩
              letI : (F₀(c).asEquivalence).functor.Monoidal :=
                CategoryTheory.Functor.Braided.toMonoidal
              exact @Stacks.CategoryTheory.Equivalence.inverseBraided
                _ _ _ _ _ _ _ _ (F₀(c).asEquivalence) (F.braided X)
      naturalityMonoidal := by
              intro X Y f
              let cX := X.as.unop
              let cY := Y.as.unop
              letI := LP.monoidal cX
              letI := LP.monoidal cY
              letI := LQ.monoidal cX
              letI := LQ.monoidal cY
              letI := LP.symmetric cX
              letI := LP.symmetric cY
              letI := LQ.symmetric cX
              letI := LQ.symmetric cY
              letI := LP.restrictionMonoidal f
              letI := LQ.restrictionMonoidal f
              letI : F₀(cX).LaxMonoidal := (F.braided X).toMonoidal.toLaxMonoidal
              letI : F₀(cY).LaxMonoidal := (F.braided Y).toMonoidal.toLaxMonoidal
              letI : (P.map f).toFunctor.LaxMonoidal :=
                (LP.restrictionMonoidal f).toLaxMonoidal
              letI : (Q.map f).toFunctor.LaxMonoidal :=
                (LQ.restrictionMonoidal f).toLaxMonoidal
              haveI : (F₀(cX).asEquivalence).functor.Braided := F.braided X
              haveI : (F₀(cY).asEquivalence).functor.Braided := F.braided Y
              letI hMX : (F₀(cX).asEquivalence).functor.Monoidal :=
                CategoryTheory.Functor.Braided.toMonoidal (self := F.braided X)
              letI hMY : (F₀(cY).asEquivalence).functor.Monoidal :=
                CategoryTheory.Functor.Braided.toMonoidal (self := F.braided Y)
              letI hMinvX : (F₀(cX).asEquivalence).inverse.Monoidal :=
                @CategoryTheory.Equivalence.inverseMonoidal _ _ _ _ _ _
                  (F₀(cX).asEquivalence) hMX
              letI hMinvY : (F₀(cY).asEquivalence).inverse.Monoidal :=
                @CategoryTheory.Equivalence.inverseMonoidal _ _ _ _ _ _
                  (F₀(cY).asEquivalence) hMY
              haveI hIsX : (F₀(cX).asEquivalence).IsMonoidal :=
                @Stacks.CategoryTheory.Equivalence.isMonoidal_inverseMonoidal _ _ _ _ _ _
                  (F₀(cX).asEquivalence) hMX
              haveI hIsY : (F₀(cY).asEquivalence).IsMonoidal :=
                @Stacks.CategoryTheory.Equivalence.isMonoidal_inverseMonoidal _ _ _ _ _ _
                  (F₀(cY).asEquivalence) hMY
              letI : (F₀(cX).asEquivalence).inverse.Braided :=
                @Stacks.CategoryTheory.Equivalence.inverseBraided _ _ _ _ _ _ _ _
                  (F₀(cX).asEquivalence) (F.braided X)
              letI : (F₀(cY).asEquivalence).inverse.Braided :=
                @Stacks.CategoryTheory.Equivalence.inverseBraided _ _ _ _ _ _ _ _
                  (F₀(cY).asEquivalence) (F.braided Y)
              letI : (e.inv.app X).toFunctor.LaxMonoidal :=
                (show (F₀(cX).asEquivalence).inverse.Braided from
                  @Stacks.CategoryTheory.Equivalence.inverseBraided _ _ _ _ _ _ _ _
                    (F₀(cX).asEquivalence) (F.braided X)).toMonoidal.toLaxMonoidal
              letI : (e.inv.app Y).toFunctor.LaxMonoidal :=
                (show (F₀(cY).asEquivalence).inverse.Braided from
                  @Stacks.CategoryTheory.Equivalence.inverseBraided _ _ _ _ _ _ _ _
                    (F₀(cY).asEquivalence) (F.braided Y)).toMonoidal.toLaxMonoidal
              haveI : F₀(cY).Faithful := (F₀(cY).asEquivalence).faithful_functor
              letI : (P.map f ≫ F.toStrongTrans.app Y).toFunctor.LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : (Q.map f ≫ e.inv.app Y).toFunctor.LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : (F.toStrongTrans.app X ≫ Q.map f).toFunctor.LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : (e.inv.app X ≫ P.map f).toFunctor.LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              haveI : NatTrans.IsMonoidal
                  (Cat.Hom.toNatIso (F.toStrongTrans.naturality f)).hom :=
                F.naturalityMonoidal f
              have heq : Functor.whiskerRight ((e.inv.naturality f).hom.toNatTrans) F₀(cY) =
                  (Functor.associator ((Q.map f).toFunctor)
                      ((e.inv.app Y).toFunctor) F₀(cY)).hom ≫
                    Functor.whiskerLeft ((Q.map f).toFunctor)
                      (e.counit.hom.as.app Y).toNatTrans ≫
                    (Functor.rightUnitor ((Q.map f).toFunctor)).hom ≫
                    (Functor.leftUnitor ((Q.map f).toFunctor)).inv ≫
                    Functor.whiskerRight (e.counit.inv.as.app X).toNatTrans
                      ((Q.map f).toFunctor) ≫
                    (Functor.associator ((e.inv.app X).toFunctor) F₀(cX)
                      ((Q.map f).toFunctor)).hom ≫
                    Functor.whiskerLeft ((e.inv.app X).toFunctor)
                      (Cat.Hom.toNatIso (F.toStrongTrans.naturality f)).inv ≫
                    (Functor.associator ((e.inv.app X).toFunctor)
                      ((P.map f).toFunctor) F₀(cY)).inv := by
                ext t
                have h := Pseudofunctor.StrongTrans.map_equivalenceOfIsEquivalence_inv_naturality_hom_app_comp
                  F.toStrongTrans f t
                simp only [e, Functor.whiskerRight_app, Functor.comp_map, Functor.comp_obj,
                  Functor.whiskerLeft_app, Functor.associator_hom_app,
                  Functor.associator_inv_app, Functor.rightUnitor_hom_app,
                  Functor.leftUnitor_inv_app, NatTrans.comp_app,
                  Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_hom_as_app,
                  Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_inv_as_app,
                  Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, NatTrans.toCatHom₂_toNatTrans,
                  Category.comp_id, Category.id_comp, Category.assoc]
                rw [← h]
                set D0 := (Q.map f).toFunctor.map
                  ((F.toStrongTrans.app X).toFunctor.asEquivalence.counitIso.inv.app t)
                set E0 := (Cat.Hom.toNatIso (F.toStrongTrans.naturality f)).inv.app
                  ((F.toStrongTrans.equivalenceOfIsEquivalence.inv.app X).toFunctor.obj t)
                have hCD : (Q.map f).toFunctor.map
                      ((F.toStrongTrans.app X).toFunctor.asEquivalence.counit.app t) ≫ D0 = 𝟙 _ := by
                  dsimp [D0]
                  simp only [← Functor.map_comp, ← NatTrans.comp_app, Iso.hom_inv_id,
                    NatTrans.id_app, Cat.Hom.comp_obj]
                  exact (Q.map f).toFunctor.map_id _
                have hBE : (F.toStrongTrans.naturality f).hom.toNatTrans.app
                      ((F.toStrongTrans.app X).toFunctor.inv.obj t) ≫ E0 = 𝟙 _ := by
                  dsimp [E0]
                  change (Cat.Hom.toNatIso (F.toStrongTrans.naturality f)).hom.app _ ≫
                    (Cat.Hom.toNatIso (F.toStrongTrans.naturality f)).inv.app _ = _
                  rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
                  rfl
                erw [Category.id_comp (D0 ≫
                  𝟙 ((Q.map f).toFunctor.obj ((F.toStrongTrans.app X).toFunctor.obj
                    ((F.toStrongTrans.equivalenceOfIsEquivalence.inv.app X).toFunctor.obj t))) ≫
                  E0 ≫ 𝟙 _)]
                erw [Category.id_comp (E0 ≫ 𝟙 _)]
                erw [Category.comp_id]
                erw [Category.id_comp]
                simp only [Category.assoc]
                rw [← Category.assoc ((Q.map f).toFunctor.map
                  ((F.toStrongTrans.app X).toFunctor.asEquivalence.counit.app t)) D0 E0, hCD]
                erw [Category.id_comp E0]
                rw [hBE]
                erw [Category.comp_id]
              letI : (Pseudofunctor.StrongTrans.app (𝟙 Q) X).toFunctor.LaxMonoidal :=
                inferInstanceAs ((𝟭 (Q.obj X)).LaxMonoidal)
              letI : (Pseudofunctor.StrongTrans.app (𝟙 Q) Y).toFunctor.LaxMonoidal :=
                inferInstanceAs ((𝟭 (Q.obj Y)).LaxMonoidal)
              letI : MonoidalCategory (P.toOplax.obj Y) := LP.monoidal Y.as.unop
              letI : MonoidalCategory (Q.toOplax.obj Y) := LQ.monoidal Y.as.unop
              letI : MonoidalCategory (P.toOplax.obj X) := LP.monoidal X.as.unop
              letI : MonoidalCategory (Q.toOplax.obj X) := LQ.monoidal X.as.unop
              letI : (e.inv.app Y).toFunctor.LaxMonoidal :=
                (show (F₀(cY).asEquivalence).inverse.Monoidal from hMinvY).toLaxMonoidal
              letI : (e.inv.app X).toFunctor.LaxMonoidal :=
                (show (F₀(cX).asEquivalence).inverse.Monoidal from hMinvX).toLaxMonoidal
              letI : (e.hom.app Y).toFunctor.LaxMonoidal :=
                (F.braided Y).toMonoidal.toLaxMonoidal
              letI : (e.hom.app X).toFunctor.LaxMonoidal :=
                (F.braided X).toMonoidal.toLaxMonoidal
              letI : ((Pseudofunctor.StrongTrans.toOplax e.inv).toOplax.app Y).toFunctor.LaxMonoidal :=
                (show (F₀(cY).asEquivalence).inverse.Monoidal from hMinvY).toLaxMonoidal
              letI : ((Pseudofunctor.StrongTrans.toOplax e.inv).toOplax.app X).toFunctor.LaxMonoidal :=
                (show (F₀(cX).asEquivalence).inverse.Monoidal from hMinvX).toLaxMonoidal
              letI : ((Pseudofunctor.StrongTrans.toOplax e.hom).toOplax.app Y).toFunctor.LaxMonoidal :=
                (F.braided Y).toMonoidal.toLaxMonoidal
              letI : ((Pseudofunctor.StrongTrans.toOplax e.hom).toOplax.app X).toFunctor.LaxMonoidal :=
                (F.braided X).toMonoidal.toLaxMonoidal
              letI : (Pseudofunctor.StrongTrans.app (e.inv ≫ e.hom) Y).toFunctor.LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : (Pseudofunctor.StrongTrans.app (e.inv ≫ e.hom) X).toFunctor.LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : ((Q.map f).toFunctor ⋙
                  (Pseudofunctor.StrongTrans.app (e.inv ≫ e.hom) Y).toFunctor).LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : ((Pseudofunctor.StrongTrans.app (e.inv ≫ e.hom) X).toFunctor ⋙
                  (Q.map f).toFunctor).LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : ((Q.map f).toFunctor ⋙
                  (Pseudofunctor.StrongTrans.app (𝟙 Q) Y).toFunctor).LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : ((Pseudofunctor.StrongTrans.app (𝟙 Q) X).toFunctor ⋙
                  (Q.map f).toFunctor).LaxMonoidal :=
                CategoryTheory.Functor.LaxMonoidal.comp _ _
              letI : (F₀(cY).asEquivalence).functor.LaxMonoidal :=
                (F.braided Y).toMonoidal.toLaxMonoidal
              letI : (F₀(cY).asEquivalence).inverse.LaxMonoidal :=
                hMinvY.toLaxMonoidal
              haveI hAssoc1 : NatTrans.IsMonoidal
                  ((Q.map f).toFunctor.associator (e.inv.app Y).toFunctor F₀(cY)).hom := by
                infer_instance
              haveI hCounitY0 : NatTrans.IsMonoidal
                  (F₀(cY).asEquivalence.counitIso.hom) := by
                let eY := F₀(cY).asEquivalence
                let hGY := @Stacks.CategoryTheory.Equivalence.inverseBraided
                  _ _ _ _ _ _ _ _ eY (F.braided Y)
                letI : eY.functor.Monoidal := (F.braided Y).toMonoidal
                letI : eY.inverse.Monoidal := hGY.toMonoidal
                letI : eY.functor.LaxMonoidal :=
                  (F.braided Y).toMonoidal.toLaxMonoidal
                letI : eY.inverse.Braided := hGY
                letI : eY.inverse.LaxMonoidal :=
                  hGY.toMonoidal.toLaxMonoidal
                haveI : eY.IsMonoidal := inferInstance
                exact CategoryTheory.Adjunction.Equivalence.instIsMonoidalCounit eY
              haveI hCounitY : NatTrans.IsMonoidal
                  ((Q.map f).toFunctor.whiskerLeft (e.counit.hom.as.app Y).toNatTrans) := by
                rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_hom_as_app,
                  Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
                infer_instance
              haveI hRightU : NatTrans.IsMonoidal
                  (Q.map f).toFunctor.rightUnitor.hom := by
                infer_instance
              haveI hLeftU : NatTrans.IsMonoidal
                  (Q.map f).toFunctor.leftUnitor.inv := by
                infer_instance
              haveI hCounitX : NatTrans.IsMonoidal
                  (Functor.whiskerRight (e.counit.inv.as.app X).toNatTrans
                    ((Q.map f).toFunctor)) := by
                rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_inv_as_app,
                  Cat.Hom.isoMk_inv, NatTrans.toCatHom₂_toNatTrans]
                infer_instance
              haveI hAssoc2 : NatTrans.IsMonoidal
                  ((e.inv.app X).toFunctor.associator F₀(cX) ((Q.map f).toFunctor)).hom := by
                infer_instance
              haveI hNatInv : NatTrans.IsMonoidal
                  ((e.inv.app X).toFunctor.whiskerLeft
                    (Cat.Hom.toNatIso (F.toStrongTrans.naturality f)).inv) := by
                infer_instance
              haveI hAssoc3 : NatTrans.IsMonoidal
                  ((e.inv.app X).toFunctor.associator ((P.map f).toFunctor) F₀(cY)).inv := by
                infer_instance
              haveI : NatTrans.IsMonoidal
                  (Functor.whiskerRight ((e.inv.naturality f).hom.toNatTrans) F₀(cY)) := by
                rw [heq]
                infer_instance
              apply NatTrans.IsMonoidal.of_whiskerRight _ F₀(cY)
    }
  refine ⟨G, e.unit, e.counit, ?_, ?_, ?_⟩
  · exact e.left_triangle
  · intro c
    intros
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := F.braided ⟨op c⟩
    let eC := F₀(c).asEquivalence
    letI : eC.functor.Braided := F.braided ⟨op c⟩
    let hGC := Stacks.CategoryTheory.Equivalence.inverseBraided eC
    letI : eC.inverse.Braided := hGC
    letI : (F₀(c).asEquivalence).functor.Monoidal :=
      CategoryTheory.Functor.Braided.toMonoidal
    letI : eC.inverse.Monoidal := hGC.toMonoidal
    letI : eC.inverse.LaxMonoidal := hGC.toLaxBraided.toLaxMonoidal
    haveI : eC.IsMonoidal := inferInstance
    haveI hUnit0 : NatTrans.IsMonoidal eC.unitIso.hom :=
      CategoryTheory.Adjunction.Equivalence.instIsMonoidalUnit eC
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_unit_hom_as_app]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    letI : (G.toStrongTrans.app ⟨op c⟩).toFunctor.Monoidal :=
      (F₀(c).asEquivalence).inverseMonoidal
    letI : (G.toStrongTrans.app ⟨op c⟩).toFunctor.Braided := G.braided ⟨op c⟩
    letI : (G.toStrongTrans.app ⟨op c⟩).toFunctor.LaxMonoidal :=
      (G.braided ⟨op c⟩).toLaxBraided.toLaxMonoidal
    have hcomp : ((F.comp G).braided ⟨op c⟩).toLaxMonoidal =
        Functor.LaxMonoidal.comp F₀(c) (G.toStrongTrans.app ⟨op c⟩).toFunctor := by
      rfl
    rw [hcomp]
    simpa only [G, e, Stacks.CategoryTheory.Equivalence.inverseBraided,
      Stacks.CategoryTheory.Equivalence.inverseLaxBraided,
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app] using hUnit0
  · intro c
    intros
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := F.braided ⟨op c⟩
    let eC := F₀(c).asEquivalence
    letI : eC.functor.Braided := F.braided ⟨op c⟩
    let hGC := Stacks.CategoryTheory.Equivalence.inverseBraided eC
    letI : eC.inverse.Braided := hGC
    letI : (F₀(c).asEquivalence).functor.Monoidal :=
      CategoryTheory.Functor.Braided.toMonoidal
    letI : eC.inverse.Monoidal := hGC.toMonoidal
    letI : eC.inverse.LaxMonoidal := hGC.toLaxBraided.toLaxMonoidal
    haveI : eC.IsMonoidal := inferInstance
    haveI hCounit0 : NatTrans.IsMonoidal eC.counitIso.hom :=
      CategoryTheory.Adjunction.Equivalence.instIsMonoidalCounit eC
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_counit_hom_as_app]
    simp only [Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    letI : (G.toStrongTrans.app ⟨op c⟩).toFunctor.Monoidal :=
      (F₀(c).asEquivalence).inverseMonoidal
    letI : (G.toStrongTrans.app ⟨op c⟩).toFunctor.Braided := G.braided ⟨op c⟩
    letI : (G.toStrongTrans.app ⟨op c⟩).toFunctor.LaxMonoidal :=
      (G.braided ⟨op c⟩).toLaxBraided.toLaxMonoidal
    have hcomp : ((G.comp F).braided ⟨op c⟩).toLaxMonoidal =
        Functor.LaxMonoidal.comp (G.toStrongTrans.app ⟨op c⟩).toFunctor F₀(c) := by
      rfl
    rw [hcomp]
    simpa only [G, e, Stacks.CategoryTheory.Equivalence.inverseBraided,
      Stacks.CategoryTheory.Equivalence.inverseLaxBraided,
      Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app] using hCounit0

/-- The associator in the left triangle, with both whiskerings explicit. -/
@[blueprint "left_zigzag_iso_associator"]
private theorem leftZigzagIso_hom_associator {D : Type*} [Bicategory D]
    {s t : D} {f : s ⟶ t} {g : t ⟶ s}
    (η : 𝟙 s ≅ f ≫ g) (ε : g ≫ f ≅ 𝟙 t) :
    (leftZigzagIso η ε).hom = η.hom ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε.hom := by
  rw [leftZigzagIso_hom, leftZigzag]
  bicategory

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_scalar_inverse_total_transport"]
private theorem totalStackScalarEquivalence_inverseTransport
    (G : PicardStackMorphism Q P
        (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _ (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (htriP : leftZigzagIso ηP εP =
        CategoryTheory.Pseudofunctor.StrongTrans.leftUnitor F.toStrongTrans ≪≫
          (CategoryTheory.Pseudofunctor.StrongTrans.rightUnitor F.toStrongTrans).symm) :
    ∃ (η : 𝟙 (totalStack P) ≅ Fₑ ≫ Gₑ(G)) (ε : Gₑ(G) ≫ Fₑ ≅ 𝟙 (totalStack Q)),
      leftZigzagIso η ε = λ_ Fₑ ≪≫ (ρ_ Fₑ).symm ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
        ((totalStackProj P).app T).toFunctor.map (component(η, T, e)) =
          𝟙 (((totalStackProj P).app T).toFunctor.obj e)) ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
        ((totalStackProj Q).app T).toFunctor.map (component(ε, T, e)) =
          𝟙 (((totalStackProj Q).app T).toFunctor.obj e)) ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
        component(η, T, e) =
          (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
            (((ηP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber)) ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
        component(ε, T, e) =
          (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map
            (((εP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber)) := by
  obtain ⟨η, hη⟩ := totalStackMorphism_isoFromId F.toStrongTrans G.toStrongTrans ηP
  obtain ⟨ε, hε⟩ := totalStackMorphism_isoFromId G.toStrongTrans F.toStrongTrans εP.symm
  refine ⟨η, ε.symm, ?_, ?_, ?_, fun T e => (hη T e).1, fun T e => (hε T e).2⟩
  · let a : P ⟶ Q := F.toStrongTrans
    let b : Q ⟶ P := G.toStrongTrans
    have hbase : ηP.hom ▷ a ≫ (α_ a b a).hom ≫ a ◁ εP.hom =
        (λ_ a).hom ≫ (ρ_ a).inv := by
      exact (leftZigzagIso_hom_associator (f := a) (g := b) ηP εP).symm.trans
        (congrArg Iso.hom htriP)
    apply Iso.ext
    refine (leftZigzagIso_hom_associator η ε.symm).trans ?_
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext e
    let x := (ι X T.as.unop).obj e.base
    have h := congrArg (fun i => (i.as.app ⟨op x⟩).toNatTrans.app e.fiber) hbase
    change F₀(x).map (component(ηP, ⟨op x⟩, e.fiber)) ≫ 𝟙 _ ≫
        component(εP, ⟨op x⟩, F₀(x).obj e.fiber) = 𝟙 _ ≫ 𝟙 _ at h
    change at(Fₑ, T).map (component(η, T, e)) ≫ 𝟙 _ ≫
        (ε.inv.as.app T).toNatTrans.app (at(Fₑ, T).obj e) = 𝟙 _ ≫ 𝟙 _
    simp only [Category.id_comp] at h ⊢
    rw [(hη T e).1, (hε T _).2]
    let _ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := X) T.as.unop
    let JQ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.forgetComp Q (ι X T.as.unop)
    apply JQ.map_injective
    erw [JQ.map_id]
    refine (JQ.map_comp _ _).trans ?_
    erw [totalStackMorphism_app_map,
      totalStackJHom_ι, totalStackJHom_ι, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
    exact ((ι Q x).map_comp _ _).symm.trans
      ((congrArg (ι Q x).map h).trans ((ι Q x).map_id _))
  · intro T e
    erw [(hη T e).1, totalStackProj_app_map]
    exact Pseudofunctor.CoGrothendieck.ι_map_base _ _ _
  · intro T e
    erw [Iso.symm_hom, (hε T e).2, totalStackProj_app_map]
    exact Pseudofunctor.CoGrothendieck.ι_map_base _ _ _

set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_scalar_inverse_zero_compat"]
private theorem totalStackScalarEquivalence_inverseZeroCompat
    (G : PicardStackMorphism Q P
        (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _ (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (hmonoηP : ∀ c : X.CoGrothendieck,
        letI := LP.monoidal c; letI := LQ.monoidal c
        letI := LP.symmetric c; letI := LQ.symmetric c
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 P) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (P.obj ⟨op c⟩)).LaxMonoidal)
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (F.toStrongTrans.vcomp G.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((F.comp G).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        NatTrans.IsMonoidal ((ηP.hom.as.app ⟨op c⟩).toNatTrans))
    (hmonoεP : ∀ c : X.CoGrothendieck,
        letI := LP.monoidal c; letI := LQ.monoidal c
        letI := LP.symmetric c; letI := LQ.symmetric c
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
        NatTrans.IsMonoidal ((εP.hom.as.app ⟨op c⟩).toNatTrans))
    (η : 𝟙 (totalStack P) ≅ Fₑ ≫ Gₑ(G))
    (ε : Gₑ(G) ≫ Fₑ ≅ 𝟙 (totalStack Q))
    (hηzeroP : ∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
        component(η, T, at(z(LP), T).obj x) =
          (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
            (((ηP.hom.as.app ⟨op ((ι X T.as.unop).obj x)⟩).toNatTrans).app
              ((at(z(LP), T).obj x).fiber)))
    (hεzeroP : ∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
        component(ε, T, at(z(LQ), T).obj x) =
          (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
            (((εP.hom.as.app ⟨op ((ι X T.as.unop).obj x)⟩).toNatTrans).app
              ((at(z(LQ), T).obj x).fiber))) :
    (∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
        component(η, T, at(z(LP), T).obj x) ≫
            at(Gₑ(G), T).map (component((totalStackZeroComparison LP LQ F K).val, T, x)) ≫
              ζG(G, T, x) = 𝟙 _) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
        at(Fₑ, T).map (ζG(G, T, x)) ≫
          component((totalStackZeroComparison LP LQ F K).val, T, x) =
          component(ε, T, at(z(LQ), T).obj x)) := by
  constructor
  · intro T x
    let c := (ι X T.as.unop).obj x
    let iP := ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x
    let iQ := ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := F.braided ⟨op c⟩
    letI := G.braided ⟨op c⟩
    letI : (Pseudofunctor.StrongTrans.app (𝟙 P) ⟨op c⟩).toFunctor.LaxMonoidal :=
      inferInstanceAs ((𝟭 (P.obj ⟨op c⟩)).LaxMonoidal)
    letI : (Pseudofunctor.StrongTrans.app
        (F.toStrongTrans.vcomp G.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
      ((F.comp G).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
    haveI : NatTrans.IsMonoidal ((ηP.hom.as.app ⟨op c⟩).toNatTrans) := hmonoηP c
    have hunit : ((ηP.hom.as.app ⟨op c⟩).toNatTrans).app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) =
        Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor ≫
          ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.LaxMonoidal.ε F₀(c)) := by
      have h := NatTrans.IsMonoidal.unit (τ := (ηP.hom.as.app ⟨op c⟩).toNatTrans)
      have h' : Functor.LaxMonoidal.ε (𝟭 (P.obj ⟨op c⟩)) ≫
            ((ηP.hom.as.app ⟨op c⟩).toNatTrans).app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) =
          Functor.LaxMonoidal.ε (F₀(c) ⋙ ((G).toStrongTrans.app ⟨op c⟩).toFunctor) := h
      rw [Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.comp_ε] at h'
      erw [Category.id_comp] at h'
      exact h'
    have hη : component(η, T, at(z(LP), T).obj x) =
        iP.map (((ηP.hom.as.app ⟨op c⟩).toNatTrans).app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩))) := hηzeroP T x
    have hζF : component((totalStackZeroComparison LP LQ F K).val, T, x) =
        iQ.map (Functor.OplaxMonoidal.η F₀(c)) := by
      calc
        component((totalStackZeroComparison LP LQ F K).val, T, x) =
            (totalStackZeroComparisonApp LP LQ F T x).hom :=
          totalStackZeroComparison_val_component LP LQ F K T x
        _ = iQ.map (Functor.OplaxMonoidal.η F₀(c)) :=
          by
            rw [← Functor.Monoidal.εIso_inv]
            exact totalStackZeroComparisonApp_hom LP LQ F T x
    have hG : at(Gₑ(G), T).map (iQ.map (Functor.OplaxMonoidal.η F₀(c))) =
        iP.map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η F₀(c))) := by
      let α := Pseudofunctor.whiskerLeft
        (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) G.toStrongTrans
      exact cgMap_ι_map α _
    have hζG : ζG(G, T, x) = iP.map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) := by
      rw [← Functor.Monoidal.εIso_inv]
      exact totalStackZeroComparisonApp_hom LQ LP G T x
    have hfibre : (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor ≫
          ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.LaxMonoidal.ε F₀(c))) ≫
          ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η F₀(c)) ≫
            Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor = 𝟙 _ := by
      have h1 : ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.LaxMonoidal.ε F₀(c)) ≫
            ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η F₀(c)) = 𝟙 _ := by
        simp [← Functor.map_comp]
      calc (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor ≫
              ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.LaxMonoidal.ε F₀(c))) ≫
              ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η F₀(c)) ≫
                Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor
          = Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor ≫
              (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.LaxMonoidal.ε F₀(c)) ≫
                ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η F₀(c))) ≫
                  Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor := by
            simp only [Category.assoc]
        _ = Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor ≫ Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor := by
            rw [h1]
            simp
        _ = 𝟙 _ := by simp
    rw [hη, hζF, hζG]
    erw [hG]
    have hcomp : iP.map (((ηP.hom.as.app ⟨op c⟩).toNatTrans).app
          ((at(z(LP), T).obj x).fiber)) ≫
          iP.map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η F₀(c))) ≫
          iP.map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) =
        iP.map ((((ηP.hom.as.app ⟨op c⟩).toNatTrans).app
            ((at(z(LP), T).obj x).fiber)) ≫
            ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η F₀(c)) ≫
            Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) := by
      simp only [iP.map_comp]
    have ha : ((ηP.hom.as.app ⟨op c⟩).toNatTrans).app
          ((at(z(LP), T).obj x).fiber) =
        (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor ≫
          ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.LaxMonoidal.ε F₀(c))) := by
      change ((ηP.hom.as.app ⟨op c⟩).toNatTrans).app
        (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) = _
      exact hunit
    have hunit' : iP.map ((((ηP.hom.as.app ⟨op c⟩).toNatTrans).app
          ((at(z(LP), T).obj x).fiber)) ≫
          ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η F₀(c)) ≫
          Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) =
        iP.map (𝟙 ((at(z(LP), T).obj x).fiber)) := by
      rw [ha]
      congr 1 <;> exact hfibre
    exact hcomp.trans (hunit'.trans (iP.map_id _))
  · intro T x
    let c := (ι X T.as.unop).obj x
    let iP := ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x
    let iQ := ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := F.braided ⟨op c⟩
    letI := G.braided ⟨op c⟩
    letI : (Pseudofunctor.StrongTrans.app (𝟙 Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
      inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
    letI : (Pseudofunctor.StrongTrans.app
        (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
      ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
    haveI : NatTrans.IsMonoidal ((εP.hom.as.app ⟨op c⟩).toNatTrans) := hmonoεP c
    have hunitε : (Functor.LaxMonoidal.ε F₀(c) ≫
          F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
          ((εP.hom.as.app ⟨op c⟩).toNatTrans).app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) = 𝟙 _ := by
      have h := NatTrans.IsMonoidal.unit (τ := (εP.hom.as.app ⟨op c⟩).toNatTrans)
      have h' : Functor.LaxMonoidal.ε (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)) ≫
            ((εP.hom.as.app ⟨op c⟩).toNatTrans).app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) =
          Functor.LaxMonoidal.ε (𝟭 (Q.obj ⟨op c⟩)) := h
      rw [Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.comp_ε] at h'
      exact h'
    have hε : component(ε, T, at(z(LQ), T).obj x) =
        iQ.map (((εP.hom.as.app ⟨op c⟩).toNatTrans).app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) := hεzeroP T x
    have hζF : component((totalStackZeroComparison LP LQ F K).val, T, x) =
        iQ.map (Functor.OplaxMonoidal.η F₀(c)) := by
      calc
        component((totalStackZeroComparison LP LQ F K).val, T, x) =
            (totalStackZeroComparisonApp LP LQ F T x).hom :=
          totalStackZeroComparison_val_component LP LQ F K T x
        _ = iQ.map (Functor.OplaxMonoidal.η F₀(c)) :=
          by
            rw [← Functor.Monoidal.εIso_inv]
            exact totalStackZeroComparisonApp_hom LP LQ F T x
    have hFmap : at(Fₑ, T).map (iP.map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) =
        iQ.map (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) := by
      let α := Pseudofunctor.whiskerLeft
        (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) F.toStrongTrans
      exact cgMap_ι_map α _
    have hζG : ζG(G, T, x) = iP.map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) := by
      rw [← Functor.Monoidal.εIso_inv]
      exact totalStackZeroComparisonApp_hom LQ LP G T x
    have hfibre : F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
          Functor.OplaxMonoidal.η F₀(c) =
        ((εP.hom.as.app ⟨op c⟩).toNatTrans).app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
      apply (cancel_epi (Functor.LaxMonoidal.ε F₀(c) ≫
        F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor))).mp
      have hL : (Functor.LaxMonoidal.ε F₀(c) ≫
            F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
            (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
              Functor.OplaxMonoidal.η F₀(c)) = 𝟙 _ := by
        have h1 : F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
              F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) = 𝟙 _ := by
          simp [← Functor.map_comp]
        calc (Functor.LaxMonoidal.ε F₀(c) ≫
                F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                  Functor.OplaxMonoidal.η F₀(c))
            = Functor.LaxMonoidal.ε F₀(c) ≫
                (F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                  F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                    Functor.OplaxMonoidal.η F₀(c) := by
              simp only [Category.assoc]
          _ = Functor.LaxMonoidal.ε F₀(c) ≫ Functor.OplaxMonoidal.η F₀(c) := by
              rw [h1]
              simp
          _ = 𝟙 _ := by simp
      exact hL.trans hunitε.symm
    rw [hζG, hζF, hε]
    erw [hFmap]
    have hcomp : iQ.map (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
          iQ.map (Functor.OplaxMonoidal.η F₀(c)) =
        iQ.map (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
          Functor.OplaxMonoidal.η F₀(c)) := by
      simp only [iQ.map_comp]
    have hunit' : iQ.map (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
          Functor.OplaxMonoidal.η F₀(c)) =
        iQ.map (((εP.hom.as.app ⟨op c⟩).toNatTrans).app
          ((at(z(LQ), T).obj x).fiber)) := by
      congr 1 <;> exact hfibre
    exact hcomp.trans hunit'

@[blueprint "total_stack_scalar_equivalence_inverse_additive"]
private theorem totalStackScalarEquivalence_inverseAdditive
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence) :
    ∃ (G : PicardStackMorphism Q P
        (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
      (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
      (εP : @CategoryTheory.Iso (Q ⟶ Q) _
        (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
      (η : 𝟙 (totalStack P) ≅ Fₑ ≫ Gₑ(G))
      (ε : Gₑ(G) ≫ Fₑ ≅ 𝟙 (totalStack Q)),
      leftZigzagIso η ε = λ_ Fₑ ≪≫ (ρ_ Fₑ).symm ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
        ((totalStackProj P).app T).toFunctor.map (component(η, T, e)) =
          𝟙 (((totalStackProj P).app T).toFunctor.obj e)) ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
        ((totalStackProj Q).app T).toFunctor.map (component(ε, T, e)) =
          𝟙 (((totalStackProj Q).app T).toFunctor.obj e)) ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
        component(η, T, at(z(LP), T).obj x) ≫
            at(Gₑ(G), T).map (component((totalStackZeroComparison LP LQ F K).val, T, x)) ≫
              ζG(G, T, x) = 𝟙 _) ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
        at(Fₑ, T).map (ζG(G, T, x)) ≫
          component((totalStackZeroComparison LP LQ F K).val, T, x) =
          component(ε, T, at(z(LQ), T).obj x)) ∧
      (∀ c : X.CoGrothendieck,
        letI := LP.monoidal c; letI := LQ.monoidal c
        letI := LP.symmetric c; letI := LQ.symmetric c
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 P) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (P.obj ⟨op c⟩)).LaxMonoidal)
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (F.toStrongTrans.vcomp G.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((F.comp G).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        NatTrans.IsMonoidal ((ηP.hom.as.app ⟨op c⟩).toNatTrans)) ∧
      (∀ c : X.CoGrothendieck,
        letI := LP.monoidal c; letI := LQ.monoidal c
        letI := LP.symmetric c; letI := LQ.symmetric c
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
        NatTrans.IsMonoidal ((εP.hom.as.app ⟨op c⟩).toNatTrans)) ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
        component(η, T, e) =
          (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
            (((ηP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber)) ∧
      (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
        component(ε, T, e) =
          (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map
          (((εP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber)) := by
  obtain ⟨G, ηP, εP, htriP, hmonoηP, hmonoεP⟩ :=
    totalStackScalarEquivalence_inversePicard (LP := LP) (LQ := LQ) (F := F) hF
  obtain ⟨η, ε, htri, hηbase, hεbase, hηcomp, hεcomp⟩ :=
    totalStackScalarEquivalence_inverseTransport (LP := LP) (LQ := LQ) (F := F) G ηP εP htriP
  obtain ⟨hηzero, hεzero⟩ :=
    totalStackScalarEquivalence_inverseZeroCompat (LP := LP) (LQ := LQ) (F := F) K G ηP εP
      hmonoηP hmonoεP η ε
      (fun T x => hηcomp T (at(z(LP), T).obj x)) (fun T x => hεcomp T (at(z(LQ), T).obj x))
  exact ⟨G, ηP, εP, η, ε, htri, hηbase, hεbase, hηzero, hεzero,
    hmonoηP, hmonoεP, hηcomp, hεcomp⟩


set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency false in
private theorem totalStackScalarEquivalence_fibreTriangle
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (η : 𝟙 (totalStack P) ≅ Fₑ ≫ Gₑ(G)) (ε : Gₑ(G) ≫ Fₑ ≅ 𝟙 (totalStack Q))
    (htri : leftZigzagIso η ε = λ_ Fₑ ≪≫ (ρ_ Fₑ).symm)
    (hηcomp : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
      component(η, T, e) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
          (((ηP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber))
    (hεcomp : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
      component(ε, T, e) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map
          (((εP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber))
    (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T) (q' : P.obj ⟨op ((ι X T.as.unop).obj x)⟩) :
    F₀((ι X T.as.unop).obj x).map
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηP
          ⟨op ((ι X T.as.unop).obj x)⟩)).hom.app q') ≫
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP
        ⟨op ((ι X T.as.unop).obj x)⟩)).hom.app
        (F₀((ι X T.as.unop).obj x).obj q') = 𝟙 _ := by
  let c := (ι X T.as.unop).obj x
  let iP := ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x
  let iQ := ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x
  let ηc : 𝟭 (P.obj ⟨op c⟩) ≅ F₀(c) ⋙ ((G).toStrongTrans.app ⟨op c⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩)
  let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
  have hηapp (q'' : P.obj ⟨op c⟩) :
      ηc.hom.app q'' = ((ηP.hom.as.app ⟨op c⟩).toNatTrans).app q'' := by
    have h₁ : ηc.hom.app q'' =
        (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩).hom.toNatTrans.app q'' :=
      congrArg (fun τ => τ.app q'') (Cat.Hom.toNatIso_hom
        (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩))
    have h₂ : (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩).hom.toNatTrans.app q'' =
        ((ηP.hom.as.app ⟨op c⟩).toNatTrans).app q'' :=
      congrArg (fun θ => θ.toNatTrans.app q'')
        (Pseudofunctor.StrongTrans.isoApp_hom ηP ⟨op c⟩)
    exact h₁.trans h₂
  have hεapp (q'' : Q.obj ⟨op c⟩) :
      εc.hom.app q'' = ((εP.hom.as.app ⟨op c⟩).toNatTrans).app q'' := by
    have h₁ : εc.hom.app q'' =
        (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩).hom.toNatTrans.app q'' :=
      congrArg (fun τ => τ.app q'') (Cat.Hom.toNatIso_hom
        (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩))
    have h₂ : (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩).hom.toNatTrans.app q'' =
        ((εP.hom.as.app ⟨op c⟩).toNatTrans).app q'' :=
      congrArg (fun θ => θ.toNatTrans.app q'')
        (Pseudofunctor.StrongTrans.isoApp_hom εP ⟨op c⟩)
    exact h₁.trans h₂
  have htriTot : at(Fₑ, T).map (component(η, T, iP.obj q')) ≫
        component(ε, T, at(Fₑ, T).obj (iP.obj q')) = 𝟙 _ := by
    have h := congrArg (fun i => ((i.hom.as.app T).toNatTrans).app (iP.obj q')) htri
    rw [leftZigzagIso_hom_associator] at h
    change at(Fₑ, T).map (component(η, T, iP.obj q')) ≫ 𝟙 _ ≫
        component(ε, T, at(Fₑ, T).obj (iP.obj q')) = 𝟙 _ ≫ 𝟙 _ at h
    simpa using h
  haveI : (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful x
  apply (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map_injective
  simp only [Functor.map_comp, Functor.map_id]
  have hηq : component(η, T, iP.obj q') = iP.map (ηc.hom.app q') := by
    have h1 : component(η, T, iP.obj q') =
        iP.map (((ηP.hom.as.app ⟨op c⟩).toNatTrans).app q') := by
      change component(η, T, iP.obj q') =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) x).map
          (((ηP.hom.as.app ⟨op c⟩).toNatTrans).app q')
      exact hηcomp T (iP.obj q')
    exact h1.trans (congrArg iP.map (hηapp q').symm)
  have hεq : component(ε, T, at(Fₑ, T).obj (iP.obj q')) =
      iQ.map (εc.hom.app (F₀(c).obj q')) := by
    have h1 : component(ε, T, at(Fₑ, T).obj (iP.obj q')) =
        iQ.map (((εP.hom.as.app ⟨op c⟩).toNatTrans).app (F₀(c).obj q')) := by
      change component(ε, T, at(Fₑ, T).obj (iP.obj q')) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map
          (((εP.hom.as.app ⟨op c⟩).toNatTrans).app (F₀(c).obj q'))
      exact hεcomp T (at(Fₑ, T).obj (iP.obj q'))
    exact h1.trans (congrArg iQ.map (hεapp (F₀(c).obj q')).symm)
  have hFmapq : at(Fₑ, T).map (iP.map (ηc.hom.app q')) =
      iQ.map (F₀(c).map (ηc.hom.app q')) := by
    let α := Pseudofunctor.whiskerLeft
      (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) F.toStrongTrans
    exact cgMap_ι_map α _
  rw [← hFmapq, ← hηq, ← hεq]
  rw [(ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).map_id]
  exact htriTot

set_option backward.isDefEq.respectTransparency false in
private theorem totalStackScalarEquivalence_etaFibre
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence)
    (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c)) (p : P.obj ⟨op c⟩)
    (htriFibre : ∀ q' : P.obj ⟨op c⟩,
      F₀(c).map ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩)).hom.app q') ≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app
          (F₀(c).obj q') = 𝟙 _) :
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩)).hom.app
        ((LP.scalar c s).obj p) ≫
      ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((K.scalarIso c s).hom.app p) ≫
      (totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
        (F := F) (K := K) G hF εP c s).hom.app (F₀(c).obj p) =
    (LP.scalar c s).map
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩)).hom.app p) := by
  let ηc : 𝟭 (P.obj ⟨op c⟩) ≅ F₀(c) ⋙ ((G).toStrongTrans.app ⟨op c⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩)
  let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
  have htriFibre' : ∀ q' : P.obj ⟨op c⟩,
      F₀(c).map (ηc.hom.app q') ≫ εc.hom.app (F₀(c).obj q') = 𝟙 _ :=
    fun q' => htriFibre q'
  have hKG : F₀(c).map ((totalStackScalarEquivalence_inverseScalarIso
        (LP := LP) (LQ := LQ) (F := F) (K := K) G hF εP c s).hom.app (F₀(c).obj p)) =
      εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj p)) ≫
        (LQ.scalar c s).map (εc.inv.app (F₀(c).obj p)) ≫
        (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) := by
    letI : F₀(c).IsEquivalence := hF c
    let eC := F₀(c).asEquivalence
    simp only [εc, eC, Functor.asEquivalence_functor,
      totalStackScalarEquivalence_inverseScalarIso,
      NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
      Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
      Functor.comp_map, Category.assoc]
  have htriPs := htriFibre' ((LP.scalar c s).obj p)
  have htriP := htriFibre' p
  have hεinv : εc.inv.app (F₀(c).obj p) = F₀(c).map (ηc.hom.app p) := by
    apply (cancel_mono (εc.hom.app (F₀(c).obj p))).mp
    rw [Iso.inv_hom_id_app, htriP]
    simp only [Functor.id_obj]
  have hεnatK :
      ∀ {Z : Q.obj ⟨op c⟩} (Y : (LQ.scalar c s).obj (F₀(c).obj p) ⟶ Z),
        (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((K.scalarIso c s).hom.app p) ≫
          εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj p)) ≫ Y =
        εc.hom.app (F₀(c).obj ((LP.scalar c s).obj p)) ≫
          (K.scalarIso c s).hom.app p ≫ Y := by
    intro Z Y
    simpa only [Category.assoc, Functor.id_map, Functor.comp_obj] using
      congrArg (· ≫ Y) (εc.hom.naturality ((K.scalarIso c s).hom.app p))
  have htriPs' :
      ∀ {Z : Q.obj ⟨op c⟩} (Y : F₀(c).obj ((LP.scalar c s).obj p) ⟶ Z),
        F₀(c).map (ηc.hom.app ((LP.scalar c s).obj p)) ≫
          εc.hom.app (F₀(c).obj ((LP.scalar c s).obj p)) ≫ Y = Y := by
    intro Z Y
    rw [← Category.assoc, htriPs, Category.id_comp]
  have hcancelK :
      (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) ≫
        (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) = 𝟙 _ :=
    (Iso.app (K.scalarIso c s) (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p))).inv_hom_id
  have hnatK :
      F₀(c).map ((LP.scalar c s).map (ηc.hom.app p)) ≫
        (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) =
      (K.scalarIso c s).hom.app p ≫ (LQ.scalar c s).map (F₀(c).map (ηc.hom.app p)) := by
    simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using
      (K.scalarIso c s).hom.naturality (ηc.hom.app p)
  letI : F₀(c).IsEquivalence := hF c
  let eC := F₀(c).asEquivalence
  apply eC.functor.map_injective
  apply (cancel_mono ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)))).mp
  simp only [eC, Functor.asEquivalence_functor, Functor.map_comp]
  calc
    _ = F₀(c).map (ηc.hom.app ((LP.scalar c s).obj p)) ≫
        (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((K.scalarIso c s).hom.app p) ≫
        εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj p)) ≫
        (LQ.scalar c s).map (εc.inv.app (F₀(c).obj p)) ≫
        (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) ≫
        (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) := by
      rw [hKG]
      simp only [Functor.comp_map, Category.assoc] <;> rfl
    _ = F₀(c).map (ηc.hom.app ((LP.scalar c s).obj p)) ≫
        εc.hom.app (F₀(c).obj ((LP.scalar c s).obj p)) ≫
        (K.scalarIso c s).hom.app p ≫
        (LQ.scalar c s).map (εc.inv.app (F₀(c).obj p)) ≫
        (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) ≫
        (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) :=
      congrArg (fun u => F₀(c).map (ηc.hom.app ((LP.scalar c s).obj p)) ≫ u)
        (hεnatK ((LQ.scalar c s).map (εc.inv.app (F₀(c).obj p)) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) ≫
          (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p))))
    _ = F₀(c).map (ηc.hom.app ((LP.scalar c s).obj p)) ≫
        εc.hom.app (F₀(c).obj ((LP.scalar c s).obj p)) ≫
        (K.scalarIso c s).hom.app p ≫
        (LQ.scalar c s).map (εc.inv.app (F₀(c).obj p)) := by
      rw [hcancelK]
      simp only [Functor.comp_obj, Category.comp_id]
    _ = (K.scalarIso c s).hom.app p ≫
        (LQ.scalar c s).map (εc.inv.app (F₀(c).obj p)) :=
      htriPs' ((K.scalarIso c s).hom.app p ≫
        (LQ.scalar c s).map (εc.inv.app (F₀(c).obj p)))
    _ = (K.scalarIso c s).hom.app p ≫
        (LQ.scalar c s).map (F₀(c).map (ηc.hom.app p)) := by
      rw [hεinv]
    _ = F₀(c).map ((LP.scalar c s).map (ηc.hom.app p)) ≫
        (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (F₀(c).obj p)) := by
      rw [← hnatK]

set_option backward.isDefEq.respectTransparency false in
private theorem totalStackScalarEquivalence_restriction
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence)
    (hKG : ∀ (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c))
        (q : Q.obj ⟨op c⟩),
      F₀(c).map ((totalStackScalarEquivalence_inverseScalarIso
          (LP := LP) (LQ := LQ) (F := F) (K := K) G hF εP c s).hom.app q) =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app
            ((LQ.scalar c s).obj q) ≫
          (LQ.scalar c s).map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).inv.app q) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q))
    {c d : X.CoGrothendieck} (f : d ⟶ c) (s : ((forget X).op ⋙ R).obj (op c))
    (p : Q.obj ⟨op c⟩) :
    ((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p) ≫
      (totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
        (F := F) (K := K) G hF εP d ((((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map f.op) s)).hom.app
        ((Q.map f.op.toLoc).toFunctor.obj p) ≫
      (LP.scalar d ((((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map f.op) s)).map
        ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p) =
    (G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p) ≫
      (P.map f.op.toLoc).toFunctor.map
        ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
          (F := F) (K := K) G hF εP c s).hom.app p) ≫
      (LP.scalarRestriction f s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) := by
        set s' := (((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map f.op) s with hs'
        letI : F₀(c).IsEquivalence := hF c
        letI : F₀(d).IsEquivalence := hF d
        let eC := F₀(d).asEquivalence
        let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
        let εd : ((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ F₀(d) ≅ 𝟭 (Q.obj ⟨op d⟩) :=
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op d⟩)
        have hεapp (q'' : Q.obj ⟨op c⟩) :
            εc.hom.app q'' = ((εP.hom.as.app ⟨op c⟩).toNatTrans).app q'' := by
          have h₁ : εc.hom.app q'' =
              (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩).hom.toNatTrans.app q'' :=
            congrArg (fun τ => τ.app q'') (Cat.Hom.toNatIso_hom
              (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩))
          have h₂ : (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩).hom.toNatTrans.app q'' =
              ((εP.hom.as.app ⟨op c⟩).toNatTrans).app q'' :=
            congrArg (fun θ => θ.toNatTrans.app q'')
              (Pseudofunctor.StrongTrans.isoApp_hom εP ⟨op c⟩)
          exact h₁.trans h₂
        have hεrestr (q : Q.obj ⟨op c⟩) :
            εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj q) =
              F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
                (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
                (Q.map f.op.toLoc).toFunctor.map (εc.hom.app q) := by
          have hεnat := congrArg (fun τ => τ.toNatTrans.app q)
            (εP.hom.as.naturality f.op.toLoc)
          have hvcomp : ((G.toStrongTrans.vcomp F.toStrongTrans).naturality
                f.op.toLoc).hom.toNatTrans.app q =
              F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
                (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) :=
            Pseudofunctor.StrongTrans.comp_naturality_hom_app
              G.toStrongTrans F.toStrongTrans f.op.toLoc q
          calc
            εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj q) =
                (εP.hom.as.app ⟨op d⟩).toNatTrans.app ((Q.map f.op.toLoc).toFunctor.obj q) :=
              congrArg (fun τ => τ.app ((Q.map f.op.toLoc).toFunctor.obj q))
                (Cat.Hom.toNatIso_hom (Pseudofunctor.StrongTrans.isoApp εP ⟨op d⟩)) |>.trans
                  (congrArg (fun θ => θ.toNatTrans.app ((Q.map f.op.toLoc).toFunctor.obj q))
                    (Pseudofunctor.StrongTrans.isoApp_hom εP ⟨op d⟩))
            _ = ((G.toStrongTrans.vcomp F.toStrongTrans).naturality f.op.toLoc).hom.toNatTrans.app q ≫
                  (Q.map f.op.toLoc).toFunctor.map ((εP.hom.as.app ⟨op c⟩).toNatTrans.app q) := by
              simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
                Pseudofunctor.StrongTrans.id_naturality_hom_app, Category.comp_id] using hεnat
            _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
                  (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
                  (Q.map f.op.toLoc).toFunctor.map (εc.hom.app q) := by
              rw [hvcomp, ← hεapp q]
              simp only [Category.assoc]
        have hεrestrInv (q : Q.obj ⟨op c⟩) :
            εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj q) ≫
              F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app q) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) =
            (Q.map f.op.toLoc).toFunctor.map (εc.inv.app q) := by
          apply (cancel_mono ((Q.map f.op.toLoc).toFunctor.map (εc.hom.app q))).mp
          simp only [Category.assoc, ← hεrestr q, ← Functor.map_comp,
            Iso.inv_hom_id_app, Functor.map_id, Functor.id_obj]
          exact ((Q.map f.op.toLoc).toFunctor.map_id q).symm
        have hKrestr := K.restriction f s (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)
        simp only [← hs'] at hKrestr
        have hL2 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (LQ.scalar d s').obj ((Q.map f.op.toLoc).toFunctor.obj p) ⟶ Z),
              F₀(d).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
                εd.hom.app ((LQ.scalar d s').obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫ Y =
              εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
                (LQ.scalarRestriction f s).hom.app p ≫ Y := by
          intro Z Y
          show F₀(d).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
              εd.hom.app ((LQ.scalar d (((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s)).obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫ Y =
            εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫ Y
          simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_map] using
            congrArg (· ≫ Y)
              (εd.hom.naturality ((LQ.scalarRestriction f s).hom.app p))
        have hL3 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : ((LP.scalar d s') ⋙ F₀(d)).obj ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ⟶ Z),
              (K.scalarIso d s').inv.app (((G).toStrongTrans.app ⟨op d⟩).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                F₀(d).map ((LP.scalar d s').map
                  ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫ Y =
              (LQ.scalar d s').map (F₀(d).map
                  ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
                (K.scalarIso d s').inv.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y := by
          intro Z Y
          simpa using
            congrArg (· ≫ Y)
              ((K.scalarIso d s').inv.naturality
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)).symm
        have hL4 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (F₀(d) ⋙ LQ.scalar d s').obj
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ⟶ Z),
              (K.scalarIso d s').inv.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                (K.scalarIso d s').hom.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y = Y :=
          fun Y => (Iso.app (K.scalarIso d s')
            ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))).inv_hom_id_assoc Y
        have hL6 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (LQ.scalar d s').obj ((Q.map f.op.toLoc).toFunctor.obj
                (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              (LQ.scalarRestriction f s).hom.app p ≫
                (LQ.scalar d s').map ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) ≫ Y =
              (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
                (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y := by
          intro Z Y
          show (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d (((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s)).map ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) ≫ Y =
            (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y
          simpa only [← Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_obj] using
            congrArg (· ≫ Y)
              ((LQ.scalarRestriction f s).hom.naturality (εc.inv.app p)).symm
        have hL7 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
                (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫ Y =
              (((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ F₀(d)).map
                  ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p))) ≫
                εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj
                  ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y := by
          intro Z Y
          simpa only [Category.assoc, Functor.id_map, Functor.comp_obj, Functor.id_obj] using
            congrArg (· ≫ Y)
              (εd.hom.naturality
                ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)))).symm
        have hL8 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj
                  ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y =
                F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                    ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
                  (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                    (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
                  (Q.map f.op.toLoc).toFunctor.map
                    (εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y := by
          intro Z Y
          simpa only [Category.assoc] using
            congrArg (· ≫ Y) (hεrestr ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))
        have hL9 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : F₀(d).obj ((P.map f.op.toLoc).toFunctor.obj
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))) ⟶ Z),
              (((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ F₀(d)).map
                  ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p : p ⟶ F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
                F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y =
              F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  ((LQ.scalar c s).obj p)) ≫
                F₀(d).map ((P.map f.op.toLoc).toFunctor.map
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p : p ⟶ F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))) ≫ Y := by
          intro Z Y
          have hnat := congrArg (fun u => F₀(d).map u)
            ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.naturality
              ((LQ.scalar c s).map (εc.inv.app p : p ⟶ F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))
          simp only [Functor.map_comp, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
            Cat.Hom.comp_toFunctor, Category.assoc] at hnat
          simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
            Cat.Hom.comp_toFunctor] using congrArg (· ≫ Y) hnat
        have hL10 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))) ⟶ Z),
              F₀(d).map ((P.map f.op.toLoc).toFunctor.map
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p : p ⟶ F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))))) ≫
                (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y =
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
                (Q.map f.op.toLoc).toFunctor.map ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map
                  ((LQ.scalar c s).map (εc.inv.app p : p ⟶ F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y := by
          intro Z Y
          simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
              Cat.Hom.comp_toFunctor] using
            congrArg (· ≫ Y)
              ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.naturality
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p : p ⟶ F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))))
        have hmidc :
            F₀(c).map ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                (F := F) (K := K) G hF εP c s).hom.app p) ≫
              (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) =
            εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p) := by
          calc
            _ = εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p) ≫
                (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) := by
              rw [hKG c s p]
              simp only [Category.assoc, εc] <;> rfl
            _ = εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p) := by
              rw [Iso.inv_hom_id_app, ← Category.assoc]
              exact Category.comp_id _
        have hR3 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                (F₀(c).obj ((LP.scalar c s).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              F₀(d).map ((P.map f.op.toLoc).toFunctor.map
                  ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                    (F := F) (K := K) G hF εP c s).hom.app p)) ≫
                (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  ((LP.scalar c s).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y =
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                  (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
                (Q.map f.op.toLoc).toFunctor.map (F₀(c).map
                  ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                    (F := F) (K := K) G hF εP c s).hom.app p)) ≫ Y := by
          intro Z Y
          simpa only [Category.assoc, Functor.comp_map, Functor.comp_obj, Functor.id_obj,
              Cat.Hom.comp_toFunctor] using
            congrArg (· ≫ Y)
              ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.naturality
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c s).hom.app p))
        have hR4 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              (Q.map f.op.toLoc).toFunctor.map (F₀(c).map
                  ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                    (F := F) (K := K) G hF εP c s).hom.app p)) ≫
                (Q.map f.op.toLoc).toFunctor.map
                  ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫ Y =
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p)) ≫ Y :=
          fun Y => by rw [← Category.assoc, ← Functor.map_comp, hmidc]
        have hR5 :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p)) ≫ Y =
              (Q.map f.op.toLoc).toFunctor.map
                ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalar c s).map (εc.inv.app p)) ≫
                  εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y :=
          fun Y => congrArg (fun u => (Q.map f.op.toLoc).toFunctor.map u ≫ Y)
            (by simpa only [Functor.id_map, Functor.comp_obj, Functor.id_obj] using
              (εc.hom.naturality ((LQ.scalar c s).map (εc.inv.app p))).symm)
        have hcomb :
            ∀ {Z : Q.obj ⟨op d⟩}
              (Y : (Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) ⟶ Z),
              (Q.map f.op.toLoc).toFunctor.map
                  ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalar c s).map (εc.inv.app p))) ≫
                (Q.map f.op.toLoc).toFunctor.map
                  (εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y =
              (Q.map f.op.toLoc).toFunctor.map
                ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalar c s).map (εc.inv.app p)) ≫
                  εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫ Y :=
          fun Y => by rw [← Category.assoc, ← Functor.map_comp]
        have h6base :
            (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) =
            (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          show (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d (((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s)).map
                ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) =
            (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))
          simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using
            ((LQ.scalarRestriction f s).hom.naturality (εc.inv.app p)).symm
        apply eC.functor.map_injective
        apply (cancel_mono ((K.scalarIso d s').hom.app
          ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
          (LQ.scalar d s').map
            ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))).mp
        calc
          _ = F₀(d).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
              F₀(d).map ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                (F := F) (K := K) G hF εP d ((((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map f.op) s)).hom.app
                ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              F₀(d).map ((LP.scalar d ((((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R).map f.op) s)).map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            simp only [eC, Functor.asEquivalence_functor, Functor.map_comp, Category.assoc]
          _ = F₀(d).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
              εd.hom.app ((LQ.scalar d s').obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (LQ.scalar d s').map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (K.scalarIso d s').inv.app
                (((G).toStrongTrans.app ⟨op d⟩).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              F₀(d).map ((LP.scalar d s').map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            show F₀(d).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
                F₀(d).map ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP d ((((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s))).hom.app
                  ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                F₀(d).map ((LP.scalar d ((((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s))).map
                  ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
                (K.scalarIso d s').hom.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                (LQ.scalar d s').map
                  ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
              F₀(d).map (((G).toStrongTrans.app ⟨op d⟩).toFunctor.map ((LQ.scalarRestriction f s).hom.app p)) ≫
                εd.hom.app ((LQ.scalar d ((((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s))).obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                (LQ.scalar d ((((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s))).map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                (K.scalarIso d ((((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s))).inv.app
                  (((G).toStrongTrans.app ⟨op d⟩).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
                F₀(d).map ((LP.scalar d ((((R).map ((Pseudofunctor.CoGrothendieck.forget X).op.map f.op)) s))).map
                  ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
                (K.scalarIso d s').hom.app
                  ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                (LQ.scalar d s').map
                  ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))
            simp only [εd, eC, Functor.asEquivalence_functor,
              totalStackScalarEquivalence_inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (K.scalarIso d s').inv.app
                (((G).toStrongTrans.app ⟨op d⟩).toFunctor.obj ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              F₀(d).map ((LP.scalar d s').map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL2]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (LQ.scalar d s').map (F₀(d).map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (K.scalarIso d s').inv.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL3]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map (εd.inv.app ((Q.map f.op.toLoc).toFunctor.obj p)) ≫
              (LQ.scalar d s').map (F₀(d).map
                ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL4]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (LQ.scalarRestriction f s).hom.app p ≫
              (LQ.scalar d s').map
                ((Q.map f.op.toLoc).toFunctor.map (εc.inv.app p)) := by
            simp only [← Functor.map_comp, hεrestrInv p]
          _ = εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [h6base]
          _ = (((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ F₀(d)).map
                ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p))) ≫
              εd.hom.app ((Q.map f.op.toLoc).toFunctor.obj
                ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL7]
          _ = (((G).toStrongTrans.app ⟨op d⟩).toFunctor ⋙ F₀(d)).map
                ((Q.map f.op.toLoc).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p))) ≫
              F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL8]
          _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              F₀(d).map ((P.map f.op.toLoc).toFunctor.map
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalar c s).map (εc.inv.app p)))) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL9]
          _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map
                ((LQ.scalar c s).map (εc.inv.app p))) ≫
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hL10]
          _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map
                ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalar c s).map (εc.inv.app p)) ≫
                  εc.hom.app ((LQ.scalar c s).obj (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hcomb]
          _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map
                (εc.hom.app ((LQ.scalar c s).obj p) ≫ (LQ.scalar c s).map (εc.inv.app p)) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [← hR5]
          _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c s).obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map (F₀(c).map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c s).hom.app p)) ≫
              (Q.map f.op.toLoc).toFunctor.map
                ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [← hR4]
          _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              F₀(d).map ((P.map f.op.toLoc).toFunctor.map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c s).hom.app p)) ≫
              (F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                ((LP.scalar c s).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (Q.map f.op.toLoc).toFunctor.map
                ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalarRestriction f s).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [← hR3]
          _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app ((LQ.scalar c s).obj p)) ≫
              F₀(d).map ((P.map f.op.toLoc).toFunctor.map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c s).hom.app p)) ≫
              F₀(d).map ((LP.scalarRestriction f s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [← hKrestr]
          _ = F₀(d).map ((G.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app
                ((LQ.scalar c s).obj p) ≫
              (P.map f.op.toLoc).toFunctor.map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c s).hom.app p) ≫
              (LP.scalarRestriction f s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              ((K.scalarIso d s').hom.app
                ((P.map f.op.toLoc).toFunctor.obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar d s').map
                ((F.toStrongTrans.naturality f.op.toLoc).hom.toNatTrans.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
            simp only [Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem totalStackScalarEquivalence_mul
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence)
    (hKG : ∀ (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c))
        (q : Q.obj ⟨op c⟩),
      F₀(c).map ((totalStackScalarEquivalence_inverseScalarIso
          (LP := LP) (LQ := LQ) (F := F) (K := K) G hF εP c s).hom.app q) =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app
            ((LQ.scalar c s).obj q) ≫
          (LQ.scalar c s).map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).inv.app q) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q))
    (c : X.CoGrothendieck) (s t : ((forget X).op ⋙ R).obj (op c)) (p : Q.obj ⟨op c⟩) :
    (totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
        (F := F) (K := K) G hF εP c (s * t)).hom.app p ≫
      (LP.scalarMul c s t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) =
    ((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarMul c s t).hom.app p) ≫
      (totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
        (F := F) (K := K) G hF εP c s).hom.app ((LQ.scalar c t).obj p) ≫
      (LP.scalar c s).map ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
        (F := F) (K := K) G hF εP c t).hom.app p) := by
        letI : F₀(c).IsEquivalence := hF c
        let eC := F₀(c).asEquivalence
        let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
        have hKmul :
            (K.scalarIso c (s * t)).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
              F₀(c).map ((LP.scalarMul c s t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalarMul c s t).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          have h := K.mul c s t (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)
          calc
            _ = (K.scalarIso c (s * t)).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                (F₀(c).map ((LP.scalarMul c s t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                  (K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                  (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
              simp only [Category.assoc]
            _ = (K.scalarIso c (s * t)).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                ((K.scalarIso c (s * t)).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                  (LQ.scalarMul c s t).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
              rw [← h]
            _ = _ := by simp [Category.assoc]
        have hnatS :
            F₀(c).map ((LP.scalar c s).map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c t).hom.app p)) ≫
              (K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map (F₀(c).map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          have hnat := congrArg
            (fun g => g ≫ (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))
            ((K.scalarIso c s).hom.naturality
              ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                (F := F) (K := K) G hF εP c t).hom.app p))
          simpa only [← Category.assoc, Functor.comp_map, Functor.comp_obj] using hnat
        have hcancelS :
            (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map (F₀(c).map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalar c s).map (F₀(c).map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) :=
          (Iso.app (K.scalarIso c s) (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p))).inv_hom_id_assoc _
        have hmid :
            F₀(c).map ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                (F := F) (K := K) G hF εP c t).hom.app p) ≫
              (K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) =
            εc.hom.app ((LQ.scalar c t).obj p) ≫ (LQ.scalar c t).map (εc.inv.app p) := by
          calc
            _ = εc.hom.app ((LQ.scalar c t).obj p) ≫ (LQ.scalar c t).map (εc.inv.app p) ≫
                (K.scalarIso c t).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                (K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) := by
              rw [hKG c t p]
              simp only [Category.assoc, εc] <;> rfl
            _ = εc.hom.app ((LQ.scalar c t).obj p) ≫ (LQ.scalar c t).map (εc.inv.app p) := by
              rw [Iso.inv_hom_id_app, ← Category.assoc]
              exact Category.comp_id _
        have hmidQ :
            (LQ.scalar c s).map (F₀(c).map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalar c s).map (εc.hom.app ((LQ.scalar c t).obj p) ≫
              (LQ.scalar c t).map (εc.inv.app p)) := by
          rw [← Functor.map_comp, hmid]
        have hεcancel' :
            εc.inv.app ((LQ.scalar c t).obj p) ≫ εc.hom.app ((LQ.scalar c t).obj p) ≫
              (LQ.scalar c t).map (εc.inv.app p) =
            (LQ.scalar c t).map (εc.inv.app p) :=
          (Iso.app εc ((LQ.scalar c t).obj p)).inv_hom_id_assoc _
        have hεQ :
            (LQ.scalar c s).map (εc.inv.app ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map (εc.hom.app ((LQ.scalar c t).obj p) ≫
                (LQ.scalar c t).map (εc.inv.app p)) =
            (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)) := by
          rw [← Functor.map_comp, hεcancel']
        have hcancelSmid :
            (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map (F₀(c).map
                ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c t).hom.app p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalar c s).map (εc.hom.app ((LQ.scalar c t).obj p) ≫
              (LQ.scalar c t).map (εc.inv.app p)) := by
          rw [hcancelS, hmidQ]
        have hεhom (q : Q.obj ⟨op c⟩) : εc.hom.app q =
            (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app q := rfl
        have hεcancelQ :
            (LQ.scalar c s).map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).inv.app
                  ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map
                ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app
                  ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)) =
            (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)) := by
          rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
            (LQ.scalar c s).map_id]
          exact Category.id_comp _
        apply eC.functor.map_injective
        apply (cancel_mono ((K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
          (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)))).mp
        calc
          _ = εc.hom.app ((LQ.scalar c (s * t)).obj p) ≫
              (LQ.scalar c (s * t)).map (εc.inv.app p) ≫
              (K.scalarIso c (s * t)).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
              F₀(c).map ((LP.scalarMul c s t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            simp only [εc, eC, Functor.asEquivalence_functor,
              totalStackScalarEquivalence_inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εc.hom.app ((LQ.scalar c (s * t)).obj p) ≫
              (LQ.scalar c (s * t)).map (εc.inv.app p) ≫
              (LQ.scalarMul c s t).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hKmul]
          _ = εc.hom.app ((LQ.scalar c (s * t)).obj p) ≫
              ((LQ.scalarMul c s t).hom.app p ≫
                (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p))) := by
            congr 1
            simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] using
              (LQ.scalarMul c s t).hom.naturality (εc.inv.app p)
          _ = (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalarMul c s t).hom.app p) ≫
              εc.hom.app ((LQ.scalar c s).obj ((LQ.scalar c t).obj p)) ≫
              (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)) := by
            simpa only [Functor.id_map, Functor.id_obj, Functor.comp_obj, Category.assoc] using
              congrArg (fun g => g ≫ (LQ.scalar c s).map ((LQ.scalar c t).map (εc.inv.app p)))
                (εc.hom.naturality ((LQ.scalarMul c s t).hom.app p)).symm
          _ = F₀(c).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarMul c s t).hom.app p) ≫
                (totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                  (F := F) (K := K) G hF εP c s).hom.app ((LQ.scalar c t).obj p) ≫
                (LP.scalar c s).map
                  ((totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
                    (F := F) (K := K) G hF εP c t).hom.app p)) ≫
              ((K.scalarIso c s).hom.app ((LP.scalar c t).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                (LQ.scalar c s).map ((K.scalarIso c t).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
            simp only [εc, hεhom, Functor.comp_map, Functor.map_comp, Category.assoc,
              hKG c s ((LQ.scalar c t).obj p), hnatS, hcancelSmid, hεcancelQ,
              Category.id_comp] <;> rfl

@[blueprint "total_stack_scalar_equivalence_eta_square"]
private theorem totalStackScalarEquivalence_etaSquare
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (KG : PicardStackScalarCompatibility LQ LP G)
    (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (η : 𝟙 (totalStack P) ≅ Fₑ ≫ Gₑ(G))
    (ε : Gₑ(G) ≫ Fₑ ≅ 𝟙 (totalStack Q))
    (hηcomp : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
      component(η, T, e) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
          (((ηP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber))
    (hεcomp : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
      component(ε, T, e) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map
          (((εP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber))
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence)
    (htri : leftZigzagIso η ε = λ_ Fₑ ≪≫ (ρ_ Fₑ).symm)
    (hKGiso : ∀ (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c))
        (q : Q.obj ⟨op c⟩),
      (KG.scalarIso c s).hom.app q =
        (totalStackScalarEquivalence_inverseScalarIso (LP := LP) (LQ := LQ)
          (F := F) (K := K) G hF εP c s).hom.app q) :
    ∀ (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (totalStack P).obj T),
      component(η, T, act(LP, T, s, e)) ≫
          at(Gₑ(G), T).map (component(totalStackEquivariance LP LQ F K, T, point(P, s, e))) ≫
          component(βG(G, KG), T, point(Q, s, at(Fₑ, T).obj e)) =
        scalarActionOnArrow LP T s (component(η, T, e)) := by
  intro T s e
  let c := (ι X T.as.unop).obj e.base
  let p : P.obj ⟨op c⟩ := e.fiber
  let iP := ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base
  let iQ := ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base
  let ηc : 𝟭 (P.obj ⟨op c⟩) ≅ F₀(c) ⋙ ((G).toStrongTrans.app ⟨op c⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩)
  let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
  have hηapp (q' : P.obj ⟨op c⟩) :
      ηc.hom.app q' = ((ηP.hom.as.app ⟨op c⟩).toNatTrans).app q' := by
    have h₁ : ηc.hom.app q' =
        (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩).hom.toNatTrans.app q' :=
      congrArg (fun τ => τ.app q') (Cat.Hom.toNatIso_hom
        (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩))
    have h₂ : (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩).hom.toNatTrans.app q' =
        ((ηP.hom.as.app ⟨op c⟩).toNatTrans).app q' :=
      congrArg (fun θ => θ.toNatTrans.app q')
        (Pseudofunctor.StrongTrans.isoApp_hom ηP ⟨op c⟩)
    exact h₁.trans h₂
  have hεapp (q' : Q.obj ⟨op c⟩) :
      εc.hom.app q' = ((εP.hom.as.app ⟨op c⟩).toNatTrans).app q' := by
    have h₁ : εc.hom.app q' =
        (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩).hom.toNatTrans.app q' :=
      congrArg (fun τ => τ.app q') (Cat.Hom.toNatIso_hom
        (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩))
    have h₂ : (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩).hom.toNatTrans.app q' =
        ((εP.hom.as.app ⟨op c⟩).toNatTrans).app q' :=
      congrArg (fun θ => θ.toNatTrans.app q')
        (Pseudofunctor.StrongTrans.isoApp_hom εP ⟨op c⟩)
    exact h₁.trans h₂
  have hηraw : component(η, T, e) =
      iP.map (((ηP.hom.as.app ⟨op c⟩).toNatTrans).app p) := by
    simpa only [iP, c, p, id_eq] using hηcomp T e
  have hη : component(η, T, e) = iP.map (ηc.hom.app p) :=
    hηraw.trans (congrArg iP.map (hηapp p).symm)
  let es := act(LP, T, s, e)
  have hηsRaw : component(η, T, act(LP, T, s, e)) =
      iP.map (((ηP.hom.as.app ⟨op c⟩).toNatTrans).app ((LP.scalar c s).obj p)) := by
    change component(η, T, es) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
        (((ηP.hom.as.app ⟨op c⟩).toNatTrans).app ((LP.scalar c s).obj p))
    exact hηcomp T es
  have hηs : component(η, T, act(LP, T, s, e)) =
      iP.map (ηc.hom.app ((LP.scalar c s).obj p)) :=
    hηsRaw.trans (congrArg iP.map (hηapp ((LP.scalar c s).obj p)).symm)
  have hGmap : at(Gₑ(G), T).map
        (iQ.map ((K.scalarIso c s).hom.app p)) =
      iP.map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((K.scalarIso c s).hom.app p)) := by
    let α := Pseudofunctor.whiskerLeft
      (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) G.toStrongTrans
    exact cgMap_ι_map α _
  have hscalar : scalarActionOnArrow LP T s (iP.map (ηc.hom.app p)) =
      iP.map ((LP.scalar c s).map (ηc.hom.app p)) := by
    change scalarActionOnArrow LP T s
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map (ηc.hom.app p)) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
        ((LP.scalar c s).map (ηc.hom.app p))
    exact scalarActionOnArrow_map_inclusion LP T s e.base (ηc.hom.app p)
  have hβ : component(βG(G, KG), T, point(Q, s, at(Fₑ, T).obj e)) =
      iP.map ((KG.scalarIso c s).hom.app (F₀(c).obj p)) := by
    rfl
  have hK : component(totalStackEquivariance LP LQ F K, T, point(P, s, e)) =
      iQ.map ((K.scalarIso c s).hom.app p) := by
    rfl
  have hηto (q' : P.obj ⟨op c⟩) :
      ηc.hom.app q' =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ηP ⟨op c⟩)).hom.app q' :=
    rfl
  have hfibre := totalStackScalarEquivalence_etaFibre (LP := LP) (LQ := LQ) (F := F)
    (K := K) G ηP εP hF c s p
    (fun q' => totalStackScalarEquivalence_fibreTriangle (LP := LP) (LQ := LQ) (F := F)
      G ηP εP η ε htri hηcomp hεcomp T e.base q')
  have step1 : component(η, T, act(LP, T, s, e)) ≫
        at(Gₑ(G), T).map (component(totalStackEquivariance LP LQ F K, T, point(P, s, e))) ≫
        component(βG(G, KG), T, point(Q, s, at(Fₑ, T).obj e)) =
      iP.map (ηc.hom.app ((LP.scalar c s).obj p)) ≫
        iP.map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((K.scalarIso c s).hom.app p)) ≫
        iP.map ((KG.scalarIso c s).hom.app (F₀(c).obj p)) := by
    rw [hηs, hK, hβ]
    congr 2
  have step2 : iP.map (ηc.hom.app ((LP.scalar c s).obj p)) ≫
        iP.map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((K.scalarIso c s).hom.app p)) ≫
        iP.map ((KG.scalarIso c s).hom.app (F₀(c).obj p)) =
      iP.map ((LP.scalar c s).map (ηc.hom.app p)) := by
    have h := congrArg iP.map hfibre
    erw [iP.map_comp, iP.map_comp] at h
    rw [hηto ((LP.scalar c s).obj p), hηto p, hKGiso c s (F₀(c).obj p)]
    exact h
  have step3 : iP.map ((LP.scalar c s).map (ηc.hom.app p)) =
      scalarActionOnArrow LP T s (component(η, T, e)) :=
    ((congrArg (scalarActionOnArrow LP T s) hη).trans hscalar).symm
  exact step1.trans (step2.trans step3)
@[blueprint "total_stack_scalar_equivalence_eps_fibre"]
private theorem totalStackScalarEquivalence_epsFibre
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (KG : PicardStackScalarCompatibility LQ LP G)
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (hKGmate : ∀ (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c))
        (q : Q.obj ⟨op c⟩),
      F₀(c).map ((KG.scalarIso c s).hom.app q) =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app
            ((LQ.scalar c s).obj q) ≫
          (LQ.scalar c s).map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).inv.app q) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q)) :
    ∀ (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c)) (q : Q.obj ⟨op c⟩),
      F₀(c).map ((KG.scalarIso c s).hom.app q) ≫
          (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
          (LQ.scalar c s).map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app q) =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app
          ((LQ.scalar c s).obj q) := by
  intro c s q
  let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
  have hεcancel : εc.inv.app q ≫ εc.hom.app q = 𝟙 q := by
    exact (Iso.app εc q).inv_hom_id
  have hKtail :
      (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
          ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
            (LQ.scalar c s).map (εc.hom.app q)) =
        (LQ.scalar c s).map (εc.hom.app q) :=
    (Iso.app (K.scalarIso c s) (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q)).inv_hom_id_assoc _
  have hMapCancel :
      (LQ.scalar c s).map (εc.inv.app q) ≫
        (LQ.scalar c s).map (εc.hom.app q) =
          𝟙 ((LQ.scalar c s).obj q) := by
    calc
      (LQ.scalar c s).map (εc.inv.app q) ≫
          (LQ.scalar c s).map (εc.hom.app q) =
          (LQ.scalar c s).map (εc.inv.app q ≫ εc.hom.app q) :=
            (Functor.map_comp _ _ _).symm
      _ = (LQ.scalar c s).map (𝟙 q) := by rw [hεcancel]
      _ = 𝟙 ((LQ.scalar c s).obj q) := (LQ.scalar c s).map_id q
  have hεtoHom (q' : Q.obj ⟨op c⟩) :
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app q' =
        εc.hom.app q' :=
    rfl
  have hεtoInv (q' : Q.obj ⟨op c⟩) :
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).inv.app q' =
        εc.inv.app q' :=
    rfl
  have stepA : F₀(c).map ((KG.scalarIso c s).hom.app q) ≫
        (K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
        (LQ.scalar c s).map (εc.hom.app q) =
      (εc.hom.app ((LQ.scalar c s).obj q) ≫
        ((LQ.scalar c s).map (εc.inv.app q) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q))) ≫
        ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
          (LQ.scalar c s).map (εc.hom.app q)) := by
    rw [hKGmate c s q, hεtoHom, hεtoInv] <;> exact Eq.refl _
  have stepB : (εc.hom.app ((LQ.scalar c s).obj q) ≫
        ((LQ.scalar c s).map (εc.inv.app q) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q))) ≫
        ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
          (LQ.scalar c s).map (εc.hom.app q)) =
      εc.hom.app ((LQ.scalar c s).obj q) ≫
        ((LQ.scalar c s).map (εc.inv.app q) ≫
          ((K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
            ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
              (LQ.scalar c s).map (εc.hom.app q)))) := by
    rw [Category.assoc, Category.assoc]
  have stepC : εc.hom.app ((LQ.scalar c s).obj q) ≫
        ((LQ.scalar c s).map (εc.inv.app q) ≫
          ((K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
            ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) ≫
              (LQ.scalar c s).map (εc.hom.app q)))) =
      εc.hom.app ((LQ.scalar c s).obj q) ≫
        ((LQ.scalar c s).map (εc.inv.app q) ≫
          (LQ.scalar c s).map (εc.hom.app q)) := by
    rw [hKtail]
  have stepD : εc.hom.app ((LQ.scalar c s).obj q) ≫
        ((LQ.scalar c s).map (εc.inv.app q) ≫
          (LQ.scalar c s).map (εc.hom.app q)) =
      εc.hom.app ((LQ.scalar c s).obj q) ≫ 𝟙 ((LQ.scalar c s).obj q) := by
    rw [hMapCancel]
  exact stepA.trans (stepB.trans (stepC.trans (stepD.trans (Category.comp_id _))))

@[blueprint "total_stack_scalar_equivalence_eps_square"]
private theorem totalStackScalarEquivalence_epsSquare
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (KG : PicardStackScalarCompatibility LQ LP G)
    (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (η : 𝟙 (totalStack P) ≅ Fₑ ≫ Gₑ(G))
    (ε : Gₑ(G) ≫ Fₑ ≅ 𝟙 (totalStack Q))
    (hεcomp : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
      component(ε, T, e) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map
          (((εP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber))
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence)
    (hKGmate : ∀ (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c))
        (q : Q.obj ⟨op c⟩),
      F₀(c).map ((KG.scalarIso c s).hom.app q) =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app
            ((LQ.scalar c s).obj q) ≫
          (LQ.scalar c s).map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).inv.app q) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q)) :
    ∀ (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (totalStack Q).obj T),
      at(Fₑ, T).map (component(βG(G, KG), T, point(Q, s, e))) ≫
          component(totalStackEquivariance LP LQ F K, T, point(P, s, at(Gₑ(G), T).obj e)) ≫
          scalarActionOnArrow LQ T s (component(ε, T, e)) =
        component(ε, T, act(LQ, T, s, e)) := by
  intro T s e
  let c := (ι X T.as.unop).obj e.base
  let q : Q.obj ⟨op c⟩ := e.fiber
  let iP := ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base
  let iQ := ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base
  let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
  have hεapp (q' : Q.obj ⟨op c⟩) :
      εc.hom.app q' = ((εP.hom.as.app ⟨op c⟩).toNatTrans).app q' := by
    have h₁ : εc.hom.app q' =
        (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩).hom.toNatTrans.app q' :=
      congrArg (fun τ => τ.app q') (Cat.Hom.toNatIso_hom
        (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩))
    have h₂ : (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩).hom.toNatTrans.app q' =
        ((εP.hom.as.app ⟨op c⟩).toNatTrans).app q' :=
      congrArg (fun θ => θ.toNatTrans.app q')
        (Pseudofunctor.StrongTrans.isoApp_hom εP ⟨op c⟩)
    exact h₁.trans h₂
  have hεraw : component(ε, T, e) =
      iQ.map (((εP.hom.as.app ⟨op c⟩).toNatTrans).app q) := by
    simpa only [iQ, c, q, id_eq] using hεcomp T e
  have hε : component(ε, T, e) = iQ.map (εc.hom.app q) :=
    hεraw.trans (congrArg iQ.map (hεapp q).symm)
  let es := act(LQ, T, s, e)
  have hεsRaw : component(ε, T, act(LQ, T, s, e)) =
      iQ.map (((εP.hom.as.app ⟨op c⟩).toNatTrans).app ((LQ.scalar c s).obj q)) := by
    change component(ε, T, es) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map
        (((εP.hom.as.app ⟨op c⟩).toNatTrans).app ((LQ.scalar c s).obj q))
    exact hεcomp T es
  have hεs : component(ε, T, act(LQ, T, s, e)) =
      iQ.map (εc.hom.app ((LQ.scalar c s).obj q)) :=
    hεsRaw.trans (congrArg iQ.map (hεapp ((LQ.scalar c s).obj q)).symm)
  have hFmap : at(Fₑ, T).map
        (iP.map ((KG.scalarIso c s).hom.app q)) =
      iQ.map (F₀(c).map ((KG.scalarIso c s).hom.app q)) := by
    let α := Pseudofunctor.whiskerLeft
      (Functor.toPseudofunctor (Functor.op (ι X T.as.unop))) F.toStrongTrans
    exact cgMap_ι_map α _
  have hscalar : scalarActionOnArrow LQ T s (iQ.map (εc.hom.app q)) =
      iQ.map ((LQ.scalar c s).map (εc.hom.app q)) := by
    change scalarActionOnArrow LQ T s
      ((ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map (εc.hom.app q)) =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map
        ((LQ.scalar c s).map (εc.hom.app q))
    exact scalarActionOnArrow_map_inclusion LQ T s e.base (εc.hom.app q)
  have hβ : component(βG(G, KG), T, point(Q, s, e)) =
      iP.map ((KG.scalarIso c s).hom.app q) := by
    rfl
  have hK : component(totalStackEquivariance LP LQ F K, T,
      point(P, s, at(Gₑ(G), T).obj e)) =
      iQ.map ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q)) := by
    rfl
  have step1 : at(Fₑ, T).map (component(βG(G, KG), T, point(Q, s, e))) ≫
        component(totalStackEquivariance LP LQ F K, T,
          point(P, s, at(Gₑ(G), T).obj e)) ≫
        scalarActionOnArrow LQ T s (component(ε, T, e)) =
      iQ.map (F₀(c).map ((KG.scalarIso c s).hom.app q)) ≫
        iQ.map ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q)) ≫
        iQ.map ((LQ.scalar c s).map (εc.hom.app q)) := by
    rw [hβ, hK, hε]
    erw [hscalar] <;> try exact hscalar
    erw [hFmap] <;> try exact hFmap
    congr
  have hfibre := totalStackScalarEquivalence_epsFibre (LP := LP) (LQ := LQ) (F := F)
    (K := K) G KG εP hKGmate c s q
  have step2 : iQ.map (F₀(c).map ((KG.scalarIso c s).hom.app q)) ≫
        iQ.map ((K.scalarIso c s).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q)) ≫
        iQ.map ((LQ.scalar c s).map (εc.hom.app q)) =
      iQ.map (εc.hom.app ((LQ.scalar c s).obj q)) := by
    have h := congrArg iQ.map hfibre
    erw [iQ.map_comp, iQ.map_comp] at h
    exact h
  exact step1.trans (step2.trans hεs.symm)

@[blueprint "total_stack_scalar_equivalence_comparison_laws"]
private theorem totalStackScalarEquivalence_comparisonLaws
    (G : PicardStackMorphism Q P
      (fun c => LQ.monoidal c.as.unop) (fun c => LP.monoidal c.as.unop)
      (fun c => LQ.symmetric c.as.unop) (fun c => LP.symmetric c.as.unop)
      (fun f => LQ.restrictionMonoidal f) (fun f => LP.restrictionMonoidal f))
    (ηP : 𝟙 P ≅ (F.toStrongTrans.vcomp G.toStrongTrans : P ⟶ P))
    (εP : @CategoryTheory.Iso (Q ⟶ Q) _
      (G.toStrongTrans.vcomp F.toStrongTrans) (𝟙 Q))
    (hmonoηP : ∀ c : X.CoGrothendieck,
      letI := LP.monoidal c; letI := LQ.monoidal c
      letI := LP.symmetric c; letI := LQ.symmetric c
      letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 P) ⟨op c⟩).toFunctor.LaxMonoidal :=
        inferInstanceAs ((𝟭 (P.obj ⟨op c⟩)).LaxMonoidal)
      letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
          (F.toStrongTrans.vcomp G.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
        ((F.comp G).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
      NatTrans.IsMonoidal ((ηP.hom.as.app ⟨op c⟩).toNatTrans))
    (hmonoεP : ∀ c : X.CoGrothendieck,
      letI := LP.monoidal c; letI := LQ.monoidal c
      letI := LP.symmetric c; letI := LQ.symmetric c
      letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
          (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
        ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
      letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
        inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
      NatTrans.IsMonoidal ((εP.hom.as.app ⟨op c⟩).toNatTrans))
    (η : 𝟙 (totalStack P) ≅ Fₑ ≫ Gₑ(G))
    (ε : Gₑ(G) ≫ Fₑ ≅ 𝟙 (totalStack Q))
    (hηcomp : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
      component(η, T, e) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
          (((ηP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber))
    (hεcomp : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
      component(ε, T, e) =
        (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) e.base).map
          (((εP.hom.as.app ⟨op ((ι X T.as.unop).obj e.base)⟩).toNatTrans).app e.fiber))
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence)
    (htri : leftZigzagIso η ε = λ_ Fₑ ≪≫ (ρ_ Fₑ).symm) :
    ∃ KG : PicardStackScalarCompatibility LQ LP G,
    (∀ (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (totalStack P).obj T),
      component(η, T, act(LP, T, s, e)) ≫
          at(Gₑ(G), T).map (component(totalStackEquivariance LP LQ F K, T, point(P, s, e))) ≫
          component(βG(G, KG), T, point(Q, s, at(Fₑ, T).obj e)) =
        scalarActionOnArrow LP T s (component(η, T, e))) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (e : (totalStack Q).obj T),
      at(Fₑ, T).map (component(βG(G, KG), T, point(Q, s, e))) ≫
          component(totalStackEquivariance LP LQ F K, T, point(P, s, at(Gₑ(G), T).obj e)) ≫
          scalarActionOnArrow LQ T s (component(ε, T, e)) =
        component(ε, T, act(LQ, T, s, e))) := by
  have hKG (c : X.CoGrothendieck) (s : ((forget X).op ⋙ R).obj (op c))
      (q : Q.obj ⟨op c⟩) :
      F₀(c).map ((totalStackScalarEquivalence_inverseScalarIso
          (LP := LP) (LQ := LQ) (F := F) (K := K) G hF εP c s).hom.app q) =
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app
            ((LQ.scalar c s).obj q) ≫
          (LQ.scalar c s).map
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).inv.app q) ≫
          (K.scalarIso c s).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj q) := by
    letI : F₀(c).IsEquivalence := hF c
    let eC := F₀(c).asEquivalence
    let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
    simp only [εc, eC, Functor.asEquivalence_functor,
      totalStackScalarEquivalence_inverseScalarIso,
      NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
      Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
      Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
      Functor.comp_map, Category.assoc] <;> rfl
  let KG : PicardStackScalarCompatibility LQ LP G :=
    { scalarIso := totalStackScalarEquivalence_inverseScalarIso
        (LP := LP) (LQ := LQ) (F := F) (K := K) G hF εP
      restriction := by
        intro c d f s p
        exact totalStackScalarEquivalence_restriction (LP := LP) (LQ := LQ) (F := F)
          (K := K) G ηP εP hF hKG f s p
      one := by
        intro c p
        letI : F₀(c).IsEquivalence := hF c
        let eC := F₀(c).asEquivalence
        let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
        have hKone :
            (K.scalarIso c 1).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                F₀(c).map ((LP.scalarOne c).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
              (LQ.scalarOne c).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          have h := K.one c (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)
          calc
            _ = (K.scalarIso c 1).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                ((K.scalarIso c 1).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                  (LQ.scalarOne c).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by
              rw [← h]
            _ = _ := by simp [Category.assoc]
        apply eC.functor.map_injective
        simp only [Functor.map_comp]
        calc
          _ = εc.hom.app ((LQ.scalar c 1).obj p) ≫
              (LQ.scalar c 1).map (εc.inv.app p) ≫
              (K.scalarIso c 1).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
              F₀(c).map ((LP.scalarOne c).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            simp only [εc, eC, Functor.asEquivalence_functor,
              totalStackScalarEquivalence_inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εc.hom.app ((LQ.scalar c 1).obj p) ≫
              (LQ.scalar c 1).map (εc.inv.app p) ≫
              (LQ.scalarOne c).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hKone]
          _ = εc.hom.app ((LQ.scalar c 1).obj p) ≫
              (LQ.scalarOne c).hom.app p ≫ εc.inv.app p := by
              simpa only [Functor.comp_obj, Functor.id_obj, Functor.id_map, Category.assoc] using
              congrArg (fun g => εc.hom.app ((LQ.scalar c 1).obj p) ≫ g)
                ((LQ.scalarOne c).hom.naturality (εc.inv.app p))
          _ = (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalarOne c).hom.app p) := by
            calc
              _ = (εc.hom.app ((LQ.scalar c 1).obj p) ≫
                    (𝟭 (Q.obj ⟨op c⟩)).map ((LQ.scalarOne c).hom.app p)) ≫
                    εc.inv.app p := by simp only [Functor.id_map, Category.assoc]
              _ = ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalarOne c).hom.app p) ≫
                    εc.hom.app p) ≫ εc.inv.app p := by
                simpa only [Functor.id_obj, Functor.id_map, Category.assoc] using
                  congrArg (fun g => g ≫ εc.inv.app p)
                    (εc.hom.naturality ((LQ.scalarOne c).hom.app p)).symm
              _ = _ := by simp [Category.assoc]
      zero := by
        intro c p
        letI : F₀(c).IsEquivalence := hF c
        let eC := F₀(c).asEquivalence
        let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
        letI := LP.monoidal c
        letI := LQ.monoidal c
        letI := LP.symmetric c
        letI := LQ.symmetric c
        letI := F.braided ⟨op c⟩
        letI := G.braided ⟨op c⟩
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
        haveI : NatTrans.IsMonoidal ((εP.hom.as.app ⟨op c⟩).toNatTrans) := hmonoεP c
        have hunitε :
            (Functor.LaxMonoidal.ε F₀(c) ≫
              F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              ((εP.hom.as.app ⟨op c⟩).toNatTrans.app
                (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) = 𝟙 _ := by
          have h := NatTrans.IsMonoidal.unit
            (τ := (εP.hom.as.app ⟨op c⟩).toNatTrans)
          have h' : Functor.LaxMonoidal.ε (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)) ≫
                ((εP.hom.as.app ⟨op c⟩).toNatTrans.app
                  (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) =
              Functor.LaxMonoidal.ε (𝟭 (Q.obj ⟨op c⟩)) := h
          rw [Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.comp_ε] at h'
          exact h'
        have hunit :
            F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
              Functor.OplaxMonoidal.η F₀(c) =
              ((εP.hom.as.app ⟨op c⟩).toNatTrans.app
                (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) := by
          apply (cancel_epi (Functor.LaxMonoidal.ε F₀(c) ≫
            F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor))).mp
          have hL :
              (Functor.LaxMonoidal.ε F₀(c) ≫
                F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                  Functor.OplaxMonoidal.η F₀(c)) = 𝟙 _ := by
            have h1 : F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                  F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) = 𝟙 _ := by
              simp [← Functor.map_comp]
            calc
              _ = Functor.LaxMonoidal.ε F₀(c) ≫
                  (F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                    F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                    Functor.OplaxMonoidal.η F₀(c) := by simp only [Category.assoc]
              _ = Functor.LaxMonoidal.ε F₀(c) ≫ Functor.OplaxMonoidal.η F₀(c) := by
                rw [h1]
                simp
              _ = 𝟙 _ := by simp
          exact hL.trans hunitε.symm
        have hεcUnit : εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) =
            (εP.hom.as.app ⟨op c⟩).toNatTrans.app
              (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
          change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app _ = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have hunitC :
            F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
              Functor.OplaxMonoidal.η F₀(c) =
              εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
          exact hunit.trans hεcUnit.symm
        have hKzero := K.zero c (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)
        have hKzero' :
            (K.scalarIso c 0).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
              F₀(c).map ((LP.scalarZero c).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
              Functor.OplaxMonoidal.η F₀(c) =
              (LQ.scalarZero c).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
          calc
            _ = (K.scalarIso c 0).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                ((K.scalarIso c 0).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                  (LQ.scalarZero c).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p))) := by rw [← hKzero]
            _ = _ := by simp [Category.assoc]
        have hzeroNat :
            (LQ.scalar c 0).map (εc.inv.app p) ≫
              (LQ.scalarZero c).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) =
            (LQ.scalarZero c).hom.app p := by
          simpa only [Functor.comp_obj, Functor.id_obj,
            Monoidal.tensorUnit_obj, Monoidal.tensorUnit_map, Category.comp_id] using
            (LQ.scalarZero c).hom.naturality (εc.inv.app p)
        have hepsZero :
            εc.hom.app ((LQ.scalar c 0).obj p) ≫ (LQ.scalarZero c).hom.app p =
              (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalarZero c).hom.app p) ≫
                εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
          simpa only [Functor.id_map, Functor.id_obj, Monoidal.tensorUnit_obj] using
            (εc.hom.naturality ((LQ.scalarZero c).hom.app p)).symm
        apply eC.functor.map_injective
        apply (cancel_mono (Functor.OplaxMonoidal.η F₀(c))).mp
        calc
          _ = εc.hom.app ((LQ.scalar c 0).obj p) ≫
                (LQ.scalar c 0).map (εc.inv.app p) ≫
                (K.scalarIso c 0).inv.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p) ≫
                F₀(c).map ((LP.scalarZero c).hom.app (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) ≫
                Functor.OplaxMonoidal.η F₀(c) := by
            simp only [εc, eC, Functor.asEquivalence_functor,
              totalStackScalarEquivalence_inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εc.hom.app ((LQ.scalar c 0).obj p) ≫
                (LQ.scalar c 0).map (εc.inv.app p) ≫
                (LQ.scalarZero c).hom.app (F₀(c).obj (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj p)) := by
            rw [hKzero']
          _ = εc.hom.app ((LQ.scalar c 0).obj p) ≫
                (LQ.scalarZero c).hom.app p := by rw [hzeroNat]
          _ = (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalarZero c).hom.app p) ≫
                εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
            rw [hepsZero]
          _ = ((((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map ((LQ.scalarZero c).hom.app p) ≫
                F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                Functor.OplaxMonoidal.η F₀(c) := by
            rw [← hunitC]
            simp only [Category.assoc]
          _ = F₀(c).map
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarZero c).hom.app p) ≫
                  Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                Functor.OplaxMonoidal.η F₀(c) := by
            change
              (F₀(c).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarZero c).hom.app p)) ≫
                F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                Functor.OplaxMonoidal.η F₀(c) =
              F₀(c).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map ((LQ.scalarZero c).hom.app p) ≫
                Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                Functor.OplaxMonoidal.η F₀(c)
            rw [← F₀(c).map_comp]
      mul := by
        intro c s t p
        exact totalStackScalarEquivalence_mul (LP := LP) (LQ := LQ) (F := F)
          (K := K) G εP hF hKG c s t p
      scalarOnUnit := by
        intro c s
        letI : F₀(c).IsEquivalence := hF c
        let eC := F₀(c).asEquivalence
        let εc : ((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c) ≅ 𝟭 (Q.obj ⟨op c⟩) :=
          Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)
        letI := LP.monoidal c
        letI := LQ.monoidal c
        letI := LP.symmetric c
        letI := LQ.symmetric c
        letI := F.braided ⟨op c⟩
        letI := G.braided ⟨op c⟩
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app
            (G.toStrongTrans.vcomp F.toStrongTrans) ⟨op c⟩).toFunctor.LaxMonoidal :=
          ((G.comp F).braided ⟨op c⟩).toMonoidal.toLaxMonoidal
        letI : (CategoryTheory.Pseudofunctor.StrongTrans.app (𝟙 Q) ⟨op c⟩).toFunctor.LaxMonoidal :=
          inferInstanceAs ((𝟭 (Q.obj ⟨op c⟩)).LaxMonoidal)
        letI := LP.scalarMonoidal c s
        letI := LQ.scalarMonoidal c s
        haveI : NatTrans.IsMonoidal ((εP.hom.as.app ⟨op c⟩).toNatTrans) := hmonoεP c
        have hunitε :
            (Functor.LaxMonoidal.ε F₀(c) ≫
              F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              ((εP.hom.as.app ⟨op c⟩).toNatTrans.app
                (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) = 𝟙 _ := by
          have h := NatTrans.IsMonoidal.unit
            (τ := (εP.hom.as.app ⟨op c⟩).toNatTrans)
          have h' : Functor.LaxMonoidal.ε (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)) ≫
                ((εP.hom.as.app ⟨op c⟩).toNatTrans.app
                  (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) =
              Functor.LaxMonoidal.ε (𝟭 (Q.obj ⟨op c⟩)) := h
          rw [Functor.LaxMonoidal.id_ε, Functor.LaxMonoidal.comp_ε] at h'
          exact h'
        have hunit :
            F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
              Functor.OplaxMonoidal.η F₀(c) =
              ((εP.hom.as.app ⟨op c⟩).toNatTrans.app
                (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) := by
          apply (cancel_epi (Functor.LaxMonoidal.ε F₀(c) ≫
            F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor))).mp
          have hL :
              (Functor.LaxMonoidal.ε F₀(c) ≫
                F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                  Functor.OplaxMonoidal.η F₀(c)) = 𝟙 _ := by
            have h1 : F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                  F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) = 𝟙 _ := by
              simp [← Functor.map_comp]
            calc
              _ = Functor.LaxMonoidal.ε F₀(c) ≫
                  (F₀(c).map (Functor.LaxMonoidal.ε ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
                    F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
                    Functor.OplaxMonoidal.η F₀(c) := by simp only [Category.assoc]
              _ = Functor.LaxMonoidal.ε F₀(c) ≫ Functor.OplaxMonoidal.η F₀(c) := by
                rw [h1]
                simp
              _ = 𝟙 _ := by simp
          exact hL.trans hunitε.symm
        have hεcUnit : εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) =
            (εP.hom.as.app ⟨op c⟩).toNatTrans.app
              (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
          change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp εP ⟨op c⟩)).hom.app _ = _
          rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        have hunitC :
            F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
              Functor.OplaxMonoidal.η F₀(c) =
              εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) :=
          hunit.trans hεcUnit.symm
        have hKunit :
            (K.scalarIso c s).inv.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
              F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η F₀(c) =
            (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c)) ≫
              Functor.OplaxMonoidal.η (LQ.scalar c s) := by
          have h := K.scalarOnUnit c s
          calc
            _ = (K.scalarIso c s).inv.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
                ((K.scalarIso c s).hom.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
                  (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c)) ≫
                  Functor.OplaxMonoidal.η (LQ.scalar c s)) := by rw [← h]
            _ = _ := by simp [Category.assoc]
        have hnatηG :
            (K.scalarIso c s).inv.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              F₀(c).map ((LP.scalar c s).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η F₀(c) =
            (LQ.scalar c s).map (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              (K.scalarIso c s).inv.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
              F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η F₀(c) := by
          have hnat := congrArg
            (fun g => g ≫ F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η F₀(c))
            ((K.scalarIso c s).inv.naturality (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)).symm
          simpa only [← Category.assoc, Functor.comp_map] using hnat
        have hεcancel :
            (εc.inv.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) ≫
              F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              Functor.OplaxMonoidal.η F₀(c) = 𝟙 _ := by
          rw [Category.assoc, hunitC]
          exact (Iso.app εc _).inv_hom_id
        apply eC.functor.map_injective
        apply (cancel_mono (Functor.OplaxMonoidal.η F₀(c))).mp
        calc
          _ = εc.hom.app ((LQ.scalar c s).obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (εc.inv.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (K.scalarIso c s).inv.app
                (((G).toStrongTrans.app ⟨op c⟩).toFunctor.obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              F₀(c).map ((LP.scalar c s).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η F₀(c) := by
            simp only [εc, eC, Functor.asEquivalence_functor,
              totalStackScalarEquivalence_inverseScalarIso,
              NatIso.ofComponents_hom_app, Functor.FullyFaithful.preimageIso_hom,
              Functor.FullyFaithful.map_preimage, Iso.trans_hom, Iso.symm_hom,
              Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.map_comp,
              Functor.comp_map, Category.assoc]
          _ = εc.hom.app ((LQ.scalar c s).obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (εc.inv.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              (K.scalarIso c s).inv.app (MonoidalCategoryStruct.tensorUnit (P.obj ⟨op c⟩)) ≫
              F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
              Functor.OplaxMonoidal.η F₀(c) := by
            rw [hnatηG]
          _ = εc.hom.app ((LQ.scalar c s).obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (εc.inv.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              (LQ.scalar c s).map (F₀(c).map (Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor)) ≫
              (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c)) ≫
              Functor.OplaxMonoidal.η (LQ.scalar c s) := by
            rw [hKunit]
          _ = εc.hom.app ((LQ.scalar c s).obj (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩))) ≫
              Functor.OplaxMonoidal.η (LQ.scalar c s) := by
            simp only [← Category.assoc, ← Functor.map_comp, hεcancel, Functor.id_obj]
            rw [(LQ.scalar c s).map_id, Category.comp_id]
          _ = (((G).toStrongTrans.app ⟨op c⟩).toFunctor ⋙ F₀(c)).map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
              εc.hom.app (MonoidalCategoryStruct.tensorUnit (Q.obj ⟨op c⟩)) := by
            simpa only [Functor.id_map, Category.assoc] using
              (εc.hom.naturality (Functor.OplaxMonoidal.η (LQ.scalar c s))).symm
          _ = F₀(c).map (((G).toStrongTrans.app ⟨op c⟩).toFunctor.map (Functor.OplaxMonoidal.η (LQ.scalar c s)) ≫
                Functor.OplaxMonoidal.η ((G).toStrongTrans.app ⟨op c⟩).toFunctor) ≫
              Functor.OplaxMonoidal.η F₀(c) := by
            simp only [Functor.comp_map, Functor.map_comp, Category.assoc, ← hunitC] }
  exact ⟨KG,
    totalStackScalarEquivalence_etaSquare (LP := LP) (LQ := LQ) (F := F) (K := K)
      G KG ηP εP η ε hηcomp hεcomp hF htri (fun c s q => rfl),
    totalStackScalarEquivalence_epsSquare (LP := LP) (LQ := LQ) (F := F) (K := K)
      G KG ηP εP η ε hεcomp hF (fun c s q => hKG c s q)⟩
@[blueprint "total_stack_scalar_equivalence"]
theorem totalStackScalarEquivalence_of_fibreEquivalences
    (hF : ∀ c : X.CoGrothendieck, F₀(c).IsEquivalence) :
    IsTotalStackScalarEquivalence LP LQ F K
      (totalStackEquivariance LP LQ F K) ((totalStackZeroComparison LP LQ F K).val) := by
  obtain ⟨G, ηP, εP, η, ε, htri, hηbase, hεbase, hηzero, hεzero,
      hmonoηP, hmonoεP, hηcomp, hεcomp⟩ :=
    totalStackScalarEquivalence_inverseAdditive (LP := LP) (LQ := LQ) (F := F) K hF
  obtain ⟨KG, hηscalar, hεscalar⟩ :=
    totalStackScalarEquivalence_comparisonLaws (LP := LP) (LQ := LQ) (F := F)
      (G := G) K ηP εP hmonoηP hmonoεP η ε hηcomp hεcomp hF htri
  have hηbase' : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
      (component(η, T, e)).base = 𝟙 e.base := by
    intro T e
    simpa [totalStackProj, Pseudofunctor.CoGrothendieck.forget] using hηbase T e
  have hεbase' : ∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack Q).obj T),
      (component(ε, T, e)).base = 𝟙 e.base := by
    intro T e
    simpa [totalStackProj, Pseudofunctor.CoGrothendieck.forget] using hεbase T e
  exact ⟨G, KG, η, ε, htri, hηbase', hεbase',
    hηscalar, hεscalar, hηzero, hεzero⟩

end HodgeAtoms.Stack
