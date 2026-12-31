module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.twoFibreProductDiagMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.representable_cancel
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Cancellation of a fully faithful morphism for separatedness: if `f : A ⟶ V` and
`i : V ⟶ Z` are morphisms of stacks in groupoids, the functor of `i` on every fibre is fully
faithful, and the composite `f ≫ i` has a proper relative diagonal (with invertible 2-morphisms
to the identity on each projection, compatible with the comparison 2-morphism), then so has
`f`. -/
@[blueprint "reduced_image.factor_proper_separated.cancel_ff"]
theorem properDiagonal_of_comp_fullyFaithful {A V Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom A V) (i : StackInGroupoids.Hom V Z)
    (hi : ∀ T : Scheme.{u}, (i.app (.mk (op T))).toFunctor.Full ∧
      (i.app (.mk (op T))).toFunctor.Faithful)
    (hfi : ∃ (δ : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.vcomp i) (f.vcomp i))
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f.vcomp i) (f.vcomp i) ≅ 𝟙 A.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.vcomp i) (f.vcomp i) ≅ 𝟙 A.toSchPseudofunctor),
      eA.hom ▷ (f.vcomp i) = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (f.vcomp i) (f.vcomp i)) (f.vcomp i)).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} (f.vcomp i) (f.vcomp i)).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.vcomp i) (f.vcomp i)) (f.vcomp i)).inv ≫ eB.hom ▷ (f.vcomp i) ∧
      IsProperStack δ) :
    ∃ (δ : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f f)
      (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f ≅ 𝟙 A.toSchPseudofunctor)
      (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f ≅ 𝟙 A.toSchPseudofunctor),
      eA.hom ▷ f = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f) f).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} f f).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f) f).inv ≫ eB.hom ▷ f ∧
      IsProperStack δ := by
  obtain ⟨δZ, eAZ, eBZ, hcohZ, hpropZ⟩ := hfi
  obtain ⟨δ, eA, eB, hcoh⟩ :=
    (twoFibreProduct_universal.{u, u + 1} f f A.toSchPseudofunctor).1
      (𝟙 A.toSchPseudofunctor) (𝟙 A.toSchPseudofunctor)
      (Iso.refl ((𝟙 A.toSchPseudofunctor) ≫ f))
  have hcoh' :
      eA.hom ▷ f = (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f) f).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} f f).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f) f).inv ≫ eB.hom ▷ f := by
    simpa [Iso.refl] using hcoh
  refine ⟨δ, eA, eB, hcoh', ?_⟩
  let r := f.vcomp i
  let ι : TauCeti.Stack.twoFiberProduct.{u + 1, u} f f ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r r := twoFibreProductDiagMap f i
  let eι₁ : ι ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r ≅ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro a b u; ext x
        simp [ι, twoFibreProductDiagMap, TauCeti.Stack.twoFiberProduct.fst]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        rfl)
  let eι₂ : ι ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r ≅ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)))
      (by
        intro a b u; ext x
        simp [ι, twoFibreProductDiagMap, TauCeti.Stack.twoFiberProduct.snd]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
        rfl)
  let δr : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r r := δ ≫ ι
  let eAr : δr ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r ≅ 𝟙 A.toSchPseudofunctor :=
    α_ δ ι (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r) ≪≫ Bicategory.whiskerLeftIso δ eι₁ ≪≫ eA
  let eBr : δr ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r ≅ 𝟙 A.toSchPseudofunctor :=
    α_ δ ι (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r) ≪≫ Bicategory.whiskerLeftIso δ eι₂ ≪≫ eB
  have hcohr : eAr.hom ▷ r = (α_ δr (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r) r).hom ≫
      δr ◁ (twoFibreProductComm.{u, u + 1} r r).hom ≫
        (α_ δr (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r) r).inv ≫ eBr.hom ▷ r := by
    ext b x
    have hp_pt := congrArg (fun m => (m.as.app b).toNatTrans.app x) hcoh'
    simp [twoFibreProductComm, TauCeti.Stack.twoFiberProduct.fst, TauCeti.Stack.twoFiberProduct.snd] at hp_pt
    have hq_pt : (i.app b).toFunctor.map ((f.app b).toFunctor.map
          ((eA.hom.as.app b).toNatTrans.app x)) =
        (i.app b).toFunctor.map ((δ.app b).toFunctor.obj x).iso.hom ≫
          (i.app b).toFunctor.map ((f.app b).toFunctor.map ((eB.hom.as.app b).toNatTrans.app x)) := by
      simpa only [CategoryTheory.Functor.map_comp] using congrArg (i.app b).toFunctor.map hp_pt
    simp [δr, eAr, eBr, eι₁, eι₂, ι, r, twoFibreProductDiagMap, twoFibreProductComm,
      TauCeti.Stack.twoFiberProduct.fst, TauCeti.Stack.twoFiberProduct.snd]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
      Category.id_comp]
    exact hq_pt
  have hiso : Nonempty (δr ≅ δZ) := by
    have key : ∀ (L L' : A.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} r r)
        (a : L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r ≅ 𝟙 A.toSchPseudofunctor)
        (b : L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r ≅ 𝟙 A.toSchPseudofunctor)
        (a' : L' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r ≅ 𝟙 A.toSchPseudofunctor)
        (b' : L' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r ≅ 𝟙 A.toSchPseudofunctor),
        a.hom ▷ r = (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r) r).hom ≫
          L ◁ (twoFibreProductComm.{u, u + 1} r r).hom ≫
            (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r) r).inv ≫ b.hom ▷ r →
        a'.hom ▷ r = (α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r) r).hom ≫
          L' ◁ (twoFibreProductComm.{u, u + 1} r r).hom ≫
            (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r) r).inv ≫ b'.hom ▷ r →
        (a.hom ≫ a'.inv) ▷ r ≫ (α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r) r).hom ≫
            L' ◁ (twoFibreProductComm.{u, u + 1} r r).hom ≫
              (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r) r).inv =
          (α_ L (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r) r).hom ≫
            L ◁ (twoFibreProductComm.{u, u + 1} r r).hom ≫
              (α_ L (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r) r).inv ≫ (b.hom ≫ b'.inv) ▷ r := by
      intro L L' a b a' b' h h'
      have h1 : (α_ L' (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} r r) r).hom ≫
            L' ◁ (twoFibreProductComm.{u, u + 1} r r).hom ≫
              (α_ L' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r r) r).inv = a'.hom ▷ r ≫ b'.inv ▷ r := by
        rw [h']
        simp only [Category.assoc, Bicategory.hom_inv_whiskerRight, Category.comp_id]
      rw [h1, comp_whiskerRight, comp_whiskerRight]
      simp only [Category.assoc, Bicategory.inv_hom_whiskerRight_assoc]
      rw [h]
      simp only [Category.assoc]
    have U := (twoFibreProduct_universal.{u, u + 1} r r A.toSchPseudofunctor).2
    obtain ⟨ν, ⟨hν1, hν2⟩, -⟩ :=
      U δr δZ (eAr.hom ≫ eAZ.inv) (eBr.hom ≫ eBZ.inv) (key _ _ _ _ _ _ hcohr hcohZ)
    obtain ⟨ν', ⟨hν1', hν2'⟩, -⟩ :=
      U δZ δr (eAZ.hom ≫ eAr.inv) (eBZ.hom ≫ eBr.inv) (key _ _ _ _ _ _ hcohZ hcohr)
    obtain ⟨w, -, hw⟩ :=
      U δr δr (eAr.hom ≫ eAr.inv) (eBr.hom ≫ eBr.inv) (key _ _ _ _ _ _ hcohr hcohr)
    obtain ⟨w', -, hw'⟩ :=
      U δZ δZ (eAZ.hom ≫ eAZ.inv) (eBZ.hom ≫ eBZ.inv) (key _ _ _ _ _ _ hcohZ hcohZ)
    refine ⟨⟨ν, ν', ?_, ?_⟩⟩
    · rw [hw (ν ≫ ν') ⟨by rw [comp_whiskerRight, hν1, hν1']; simp,
          by rw [comp_whiskerRight, hν2, hν2']; simp⟩,
        hw (𝟙 _) ⟨by simp, by simp⟩]
    · rw [hw' (ν' ≫ ν) ⟨by rw [comp_whiskerRight, hν1, hν1']; simp,
          by rw [comp_whiskerRight, hν2, hν2']; simp⟩,
        hw' (𝟙 _) ⟨by simp, by simp⟩]
  have hpropr : IsProperStack δr := isRepresentableWith_of_iso hiso.some.symm hpropZ
  have hff : ∀ T : Scheme.{u}, (ι.app (.mk (op T))).toFunctor.Full ∧
      (ι.app (.mk (op T))).toFunctor.Faithful := by
    intro T
    let b : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (op T)
    let F := (f.app b).toFunctor
    let I := (i.app b).toFunctor
    let _ : Functor.Full I := (hi T).1
    let _ : Functor.Faithful I := (hi T).2
    refine ⟨?_, ?_⟩
    · refine ⟨fun {x y} m => ?_⟩
      have hw : F.map m.fst ≫ y.iso.hom = x.iso.hom ≫ F.map m.snd := by
        apply I.map_injective
        simp only [Functor.map_comp]
        exact m.w
      refine ⟨⟨m.fst, m.snd, hw⟩, ?_⟩
      apply CategoricalPullback.hom_ext
      · simp [ι, r, twoFibreProductDiagMap]
      · simp [ι, r, twoFibreProductDiagMap]
    · refine ⟨?_⟩
      intro x y k k' hk
      apply CategoricalPullback.hom_ext
      · simpa [ι, r, twoFibreProductDiagMap] using congrArg CategoricalPullback.Hom.fst hk
      · simpa [ι, r, twoFibreProductDiagMap] using congrArg CategoricalPullback.Hom.snd hk
  exact isRepresentableWith_of_comp_fullyFaithful δ ι
    (fun T => (twoFibreProductStack f f).isGroupoid T) hff hpropr

end HodgeAtoms.Stack
