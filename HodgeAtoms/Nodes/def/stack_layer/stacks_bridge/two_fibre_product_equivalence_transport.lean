module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.Defs
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms.Stack.StacksBridge

universe u v w

/-- Transport of a 2-fibre product along equivalences of the first source
object and of the target object of a cospan in a bicategory: the apex and the
second leg are unchanged, the first leg is postcomposed with the equivalence,
and the filler is whiskered along the given comparison isomorphisms. -/
@[blueprint "two_fibre_product_equivalence_transport"]
theorem isTwoFibreProduct_transportEquivalences {𝔅 : Type u} [Bicategory.{v, w} 𝔅]
    {x y z x' z' : 𝔅} {f : x ⟶ z} {g : y ⟶ z} {P : Stacks.CategoryTheory.Bicategory.TwoCommSq f g}
    (hP : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct P)
    (eX : Bicategory.Equivalence x x') (eZ : Bicategory.Equivalence z z')
    {f' : x' ⟶ z'} {g' : y ⟶ z'}
    (α : eX.hom ≫ f' ≅ f ≫ eZ.hom) (β : g ≫ eZ.hom ≅ g') :
    ∃ isoQ : (P.fst ≫ eX.hom) ≫ f' ≅ P.snd ≫ g',
      Nonempty (Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')) := by
  classical
  -- Whiskering on the right by an equivalence is an equivalence of hom-categories.
  have postcompEquiv : ∀ {a b c : 𝔅} (e : Bicategory.Equivalence b c),
      (Bicategory.postcomp a e.hom).IsEquivalence := fun e =>
    (CategoryTheory.Equivalence.mk (Bicategory.postcomp _ e.hom)
      (Bicategory.postcomp _ e.inv)
      ((Bicategory.rightUnitorNatIso _ _).symm ≪≫
        (Bicategory.postcomposing _ _ _).mapIso e.unit ≪≫
        (Bicategory.associatorNatIsoLeft _ _ _).symm)
      ((Bicategory.associatorNatIsoLeft _ _ _) ≪≫
        (Bicategory.postcomposing _ _ _).mapIso e.counit ≪≫
        Bicategory.rightUnitorNatIso _ _)).isEquivalence_functor
  let isoQ : (P.fst ≫ eX.hom) ≫ f' ≅ P.snd ≫ g' :=
    (α_ P.fst eX.hom f') ≪≫ Bicategory.whiskerLeftIso P.fst α ≪≫
      (α_ P.fst f eZ.hom).symm ≪≫ Bicategory.whiskerRightIso P.iso eZ.hom ≪≫
      (α_ P.snd g eZ.hom) ≪≫ Bicategory.whiskerLeftIso P.snd β
  -- The desired image of the old filler under whiskering by `eZ.hom`.
  let iD : ∀ T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g',
      ((T.fst ≫ eX.inv) ≫ f) ≫ eZ.hom ≅ (T.snd ≫ g) ≫ eZ.hom := fun T =>
    (α_ (T.fst ≫ eX.inv) f eZ.hom) ≪≫
      (α_ T.fst eX.inv (f ≫ eZ.hom)) ≪≫
      Bicategory.whiskerLeftIso T.fst (Bicategory.whiskerLeftIso eX.inv α.symm) ≪≫
      Bicategory.whiskerLeftIso T.fst (α_ eX.inv eX.hom f').symm ≪≫
      Bicategory.whiskerLeftIso T.fst (Bicategory.whiskerRightIso eX.counit f') ≪≫
      Bicategory.whiskerLeftIso T.fst (λ_ f') ≪≫ T.iso ≪≫
      Bicategory.whiskerLeftIso T.snd β.symm ≪≫
      (α_ T.snd g eZ.hom).symm
  -- The square over the old cospan associated to a square over the new cospan:
  -- its filler is the lift of `iD T` along whiskering by `eZ.hom`.
  have hexZ : ∀ T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g',
      ∃ j : (T.fst ≫ eX.inv) ≫ f ≅ T.snd ≫ g, j.hom ▷ eZ.hom = (iD T).hom := by
    intro T
    haveI := postcompEquiv (a := T.pt) eZ
    exact ⟨(Bicategory.postcomp T.pt eZ.hom).preimageIso
      (X := (T.fst ≫ eX.inv) ≫ f) (Y := T.snd ≫ g) (iD T), by
      exact (Bicategory.postcomp T.pt eZ.hom).map_preimage (iD T).hom⟩
  let toOldIso : ∀ T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g',
      (T.fst ≫ eX.inv) ≫ f ≅ T.snd ≫ g := fun T => Classical.choose (hexZ T)
  have toOldIso_char : ∀ T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g',
      (toOldIso T).hom ▷ eZ.hom = (iD T).hom :=
    fun T => Classical.choose_spec (hexZ T)
  -- First comparison cell of the transported pre-morphism, both ways.
  let isoFstNew : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ' : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom
        (⟨T.pt, T.fst ≫ eX.inv, T.snd, toOldIso T⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) P),
      T.fst ≅ Φ'.hom ≫ (P.fst ≫ eX.hom) := fun T Φ' =>
    (ρ_ T.fst).symm ≪≫ Bicategory.whiskerLeftIso T.fst eX.counit.symm ≪≫
      (α_ T.fst eX.inv eX.hom).symm ≪≫ Bicategory.whiskerRightIso Φ'.isoFst eX.hom ≪≫
      (α_ Φ'.hom P.fst eX.hom)
  -- The desired image of the old first comparison under whiskering by `eX.hom`.
  let iOld : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom T
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')),
      (T.fst ≫ eX.inv) ≫ eX.hom ≅ (Φ.hom ≫ P.fst) ≫ eX.hom := fun T Φ =>
    (α_ T.fst eX.inv eX.hom) ≪≫ Bicategory.whiskerLeftIso T.fst eX.counit ≪≫
      (ρ_ T.fst) ≪≫ Φ.isoFst ≪≫ (α_ Φ.hom P.fst eX.hom).symm
  have hexOld : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom T
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')),
      ∃ j : T.fst ≫ eX.inv ≅ Φ.hom ≫ P.fst, j.hom ▷ eX.hom = (iOld T Φ).hom := by
    intro T Φ
    haveI := postcompEquiv (a := T.pt) eX
    exact ⟨(Bicategory.postcomp T.pt eX.hom).preimageIso
      (X := T.fst ≫ eX.inv) (Y := Φ.hom ≫ P.fst) (iOld T Φ), by
      exact (Bicategory.postcomp T.pt eX.hom).map_preimage (iOld T Φ).hom⟩
  let isoFstOld : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom T
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')),
      T.fst ≫ eX.inv ≅ Φ.hom ≫ P.fst := fun T Φ => Classical.choose (hexOld T Φ)
  have isoFstOld_char : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom T
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')),
      (isoFstOld T Φ).hom ▷ eX.hom = (iOld T Φ).hom :=
    fun T Φ => Classical.choose_spec (hexOld T Φ)
  have compatNew : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ' : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom
        (⟨T.pt, T.fst ≫ eX.inv, T.snd, toOldIso T⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) P),
      T.iso.hom ≫ (Φ'.isoSnd.hom ▷ g') ≫ (α_ Φ'.hom P.snd g').hom =
        ((isoFstNew T Φ').hom ▷ f') ≫
          (α_ Φ'.hom (P.fst ≫ eX.hom) f').hom ≫ (Φ'.hom ◁ isoQ.hom) := by
    intro T Φ'
    have hZ : (iD T).hom ≫ ((Φ'.isoSnd.hom ▷ g) ▷ eZ.hom) ≫
          ((α_ Φ'.hom P.snd g).hom ▷ eZ.hom) =
        ((Φ'.isoFst.hom ▷ f) ▷ eZ.hom) ≫ ((α_ Φ'.hom P.fst f).hom ▷ eZ.hom) ≫
          ((Φ'.hom ◁ P.iso.hom) ▷ eZ.hom) := by
      rw [← toOldIso_char]
      have h := congrArg (· ▷ eZ.hom) Φ'.compat
      simpa only [Bicategory.comp_whiskerRight] using h
    have hseg : ((Φ'.isoFst.hom ▷ eX.hom) ▷ f') ≫
          (α_ (Φ'.hom ≫ P.fst) eX.hom f').hom ≫ ((Φ'.hom ≫ P.fst) ◁ α.hom) ≫
          (α_ (Φ'.hom ≫ P.fst) f eZ.hom).inv =
        (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫ ((T.fst ≫ eX.inv) ◁ α.hom) ≫
          (α_ (T.fst ≫ eX.inv) f eZ.hom).inv ≫ ((Φ'.isoFst.hom ▷ f) ▷ eZ.hom) := by
      calc ((Φ'.isoFst.hom ▷ eX.hom) ▷ f') ≫
              (α_ (Φ'.hom ≫ P.fst) eX.hom f').hom ≫ ((Φ'.hom ≫ P.fst) ◁ α.hom) ≫
              (α_ (Φ'.hom ≫ P.fst) f eZ.hom).inv
          = (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫
              (Φ'.isoFst.hom ▷ (eX.hom ≫ f')) ≫ ((Φ'.hom ≫ P.fst) ◁ α.hom) ≫
              (α_ (Φ'.hom ≫ P.fst) f eZ.hom).inv := by bicategory
        _ = (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫
              ((T.fst ≫ eX.inv) ◁ α.hom) ≫ (Φ'.isoFst.hom ▷ (f ≫ eZ.hom)) ≫
              (α_ (Φ'.hom ≫ P.fst) f eZ.hom).inv := by
            rw [← Bicategory.whisker_exchange_assoc]
        _ = (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫ ((T.fst ≫ eX.inv) ◁ α.hom) ≫
              (α_ (T.fst ≫ eX.inv) f eZ.hom).inv ≫ ((Φ'.isoFst.hom ▷ f) ▷ eZ.hom) := by
            bicategory
    have hSnd : (T.snd ◁ β.inv) ≫ (α_ T.snd g eZ.hom).inv ≫
          ((Φ'.isoSnd.hom ▷ g) ▷ eZ.hom) ≫ ((α_ Φ'.hom P.snd g).hom ▷ eZ.hom) =
        (Φ'.isoSnd.hom ▷ g') ≫ (α_ Φ'.hom P.snd g').hom ≫ (Φ'.hom ◁ (P.snd ◁ β.inv)) ≫
          (Φ'.hom ◁ (α_ P.snd g eZ.hom).inv) ≫ (α_ Φ'.hom (P.snd ≫ g) eZ.hom).inv := by
      calc (T.snd ◁ β.inv) ≫ (α_ T.snd g eZ.hom).inv ≫
              ((Φ'.isoSnd.hom ▷ g) ▷ eZ.hom) ≫ ((α_ Φ'.hom P.snd g).hom ▷ eZ.hom)
          = (T.snd ◁ β.inv) ≫ (Φ'.isoSnd.hom ▷ (g ≫ eZ.hom)) ≫
              (α_ (Φ'.hom ≫ P.snd) g eZ.hom).inv ≫
              ((α_ Φ'.hom P.snd g).hom ▷ eZ.hom) := by bicategory
        _ = (Φ'.isoSnd.hom ▷ g') ≫ (((Φ'.hom ≫ P.snd) ◁ β.inv) ≫
              (α_ (Φ'.hom ≫ P.snd) g eZ.hom).inv ≫
              ((α_ Φ'.hom P.snd g).hom ▷ eZ.hom)) := by
            rw [Bicategory.whisker_exchange_assoc]
        _ = (Φ'.isoSnd.hom ▷ g') ≫ (α_ Φ'.hom P.snd g').hom ≫ (Φ'.hom ◁ (P.snd ◁ β.inv)) ≫
              (Φ'.hom ◁ (α_ P.snd g eZ.hom).inv) ≫ (α_ Φ'.hom (P.snd ≫ g) eZ.hom).inv := by
            bicategory
    have hαpair : (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫ ((T.fst ≫ eX.inv) ◁ α.hom) ≫
          (α_ (T.fst ≫ eX.inv) f eZ.hom).inv ≫ (α_ (T.fst ≫ eX.inv) f eZ.hom).hom ≫
          (α_ T.fst eX.inv (f ≫ eZ.hom)).hom ≫ (T.fst ◁ (eX.inv ◁ α.inv)) ≫
          (T.fst ◁ (α_ eX.inv eX.hom f').inv) =
        (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫ (α_ T.fst eX.inv (eX.hom ≫ f')).hom ≫
          (T.fst ◁ (α_ eX.inv eX.hom f').inv) := by
      calc (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫ ((T.fst ≫ eX.inv) ◁ α.hom) ≫
              (α_ (T.fst ≫ eX.inv) f eZ.hom).inv ≫ (α_ (T.fst ≫ eX.inv) f eZ.hom).hom ≫
              (α_ T.fst eX.inv (f ≫ eZ.hom)).hom ≫ (T.fst ◁ (eX.inv ◁ α.inv)) ≫
              (T.fst ◁ (α_ eX.inv eX.hom f').inv)
          = (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫ (α_ T.fst eX.inv (eX.hom ≫ f')).hom ≫
              (T.fst ◁ (eX.inv ◁ α.hom)) ≫ (T.fst ◁ (eX.inv ◁ α.inv)) ≫
              (T.fst ◁ (α_ eX.inv eX.hom f').inv) := by bicategory
        _ = (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫ (α_ T.fst eX.inv (eX.hom ≫ f')).hom ≫
              (T.fst ◁ (α_ eX.inv eX.hom f').inv) := by
            simp
    have hcup : ((ρ_ T.fst).inv ▷ f') ≫ ((T.fst ◁ eX.counit.inv) ▷ f') ≫
          ((α_ T.fst eX.inv eX.hom).inv ▷ f') ≫ (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫
          (α_ T.fst eX.inv (eX.hom ≫ f')).hom ≫ (T.fst ◁ (α_ eX.inv eX.hom f').inv) ≫
          (T.fst ◁ (eX.counit.hom ▷ f')) ≫ (T.fst ◁ (λ_ f').hom) = 𝟙 (T.fst ≫ f') := by
      calc ((ρ_ T.fst).inv ▷ f') ≫ ((T.fst ◁ eX.counit.inv) ▷ f') ≫
              ((α_ T.fst eX.inv eX.hom).inv ▷ f') ≫ (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫
              (α_ T.fst eX.inv (eX.hom ≫ f')).hom ≫ (T.fst ◁ (α_ eX.inv eX.hom f').inv) ≫
              (T.fst ◁ (eX.counit.hom ▷ f')) ≫ (T.fst ◁ (λ_ f').hom)
          = ((ρ_ T.fst).inv ▷ f') ≫ ((T.fst ◁ eX.counit.inv) ▷ f') ≫
              ((T.fst ◁ eX.counit.hom) ▷ f') ≫ ((ρ_ T.fst).hom ▷ f') := by bicategory
        _ = 𝟙 (T.fst ≫ f') := by simp
    have hβ : (Φ'.hom ◁ (P.snd ◁ β.inv)) ≫ (Φ'.hom ◁ (α_ P.snd g eZ.hom).inv) ≫
          (α_ Φ'.hom (P.snd ≫ g) eZ.hom).inv ≫ (α_ Φ'.hom (P.snd ≫ g) eZ.hom).hom ≫
          (Φ'.hom ◁ (α_ P.snd g eZ.hom).hom) ≫ (Φ'.hom ◁ (P.snd ◁ β.hom)) =
        𝟙 (Φ'.hom ≫ P.snd ≫ g') := by
      calc (Φ'.hom ◁ (P.snd ◁ β.inv)) ≫ (Φ'.hom ◁ (α_ P.snd g eZ.hom).inv) ≫
              (α_ Φ'.hom (P.snd ≫ g) eZ.hom).inv ≫ (α_ Φ'.hom (P.snd ≫ g) eZ.hom).hom ≫
              (Φ'.hom ◁ (α_ P.snd g eZ.hom).hom) ≫ (Φ'.hom ◁ (P.snd ◁ β.hom))
          = (Φ'.hom ◁ (P.snd ◁ β.inv)) ≫ (Φ'.hom ◁ (P.snd ◁ β.hom)) := by bicategory
        _ = 𝟙 (Φ'.hom ≫ P.snd ≫ g') := by simp
    symm
    calc ((isoFstNew T Φ').hom ▷ f') ≫
            (α_ Φ'.hom (P.fst ≫ eX.hom) f').hom ≫ (Φ'.hom ◁ isoQ.hom)
        = ((ρ_ T.fst).inv ▷ f') ≫ ((T.fst ◁ eX.counit.inv) ▷ f') ≫
            ((α_ T.fst eX.inv eX.hom).inv ▷ f') ≫ ((Φ'.isoFst.hom ▷ eX.hom) ▷ f') ≫
            (α_ (Φ'.hom ≫ P.fst) eX.hom f').hom ≫ ((Φ'.hom ≫ P.fst) ◁ α.hom) ≫
            (α_ (Φ'.hom ≫ P.fst) f eZ.hom).inv ≫ ((α_ Φ'.hom P.fst f).hom ▷ eZ.hom) ≫
            (α_ Φ'.hom (P.fst ≫ f) eZ.hom).hom ≫ (Φ'.hom ◁ (P.iso.hom ▷ eZ.hom)) ≫
            (Φ'.hom ◁ (α_ P.snd g eZ.hom).hom) ≫ (Φ'.hom ◁ (P.snd ◁ β.hom)) := by
          dsimp only [isoFstNew, isoQ]
          simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
            Bicategory.comp_whiskerRight, Category.assoc]
          bicategory
      _ = ((ρ_ T.fst).inv ▷ f') ≫ ((T.fst ◁ eX.counit.inv) ▷ f') ≫
            ((α_ T.fst eX.inv eX.hom).inv ▷ f') ≫ (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫
            ((T.fst ≫ eX.inv) ◁ α.hom) ≫ (α_ (T.fst ≫ eX.inv) f eZ.hom).inv ≫
            ((Φ'.isoFst.hom ▷ f) ▷ eZ.hom) ≫ ((α_ Φ'.hom P.fst f).hom ▷ eZ.hom) ≫
            (α_ Φ'.hom (P.fst ≫ f) eZ.hom).hom ≫ (Φ'.hom ◁ (P.iso.hom ▷ eZ.hom)) ≫
            (Φ'.hom ◁ (α_ P.snd g eZ.hom).hom) ≫ (Φ'.hom ◁ (P.snd ◁ β.hom)) := by
          rw [← reassoc_of% hseg]
      _ = ((ρ_ T.fst).inv ▷ f') ≫ ((T.fst ◁ eX.counit.inv) ▷ f') ≫
            ((α_ T.fst eX.inv eX.hom).inv ▷ f') ≫ (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫
            ((T.fst ≫ eX.inv) ◁ α.hom) ≫ (α_ (T.fst ≫ eX.inv) f eZ.hom).inv ≫
            ((Φ'.isoFst.hom ▷ f) ▷ eZ.hom) ≫ ((α_ Φ'.hom P.fst f).hom ▷ eZ.hom) ≫
            ((Φ'.hom ◁ P.iso.hom) ▷ eZ.hom) ≫
            (α_ Φ'.hom (P.snd ≫ g) eZ.hom).hom ≫ (Φ'.hom ◁ (α_ P.snd g eZ.hom).hom) ≫
            (Φ'.hom ◁ (P.snd ◁ β.hom)) := by bicategory
      _ = ((ρ_ T.fst).inv ▷ f') ≫ ((T.fst ◁ eX.counit.inv) ▷ f') ≫
            ((α_ T.fst eX.inv eX.hom).inv ▷ f') ≫ (α_ (T.fst ≫ eX.inv) eX.hom f').hom ≫
            ((T.fst ≫ eX.inv) ◁ α.hom) ≫ (α_ (T.fst ≫ eX.inv) f eZ.hom).inv ≫
            (iD T).hom ≫ ((Φ'.isoSnd.hom ▷ g) ▷ eZ.hom) ≫
            ((α_ Φ'.hom P.snd g).hom ▷ eZ.hom) ≫ (α_ Φ'.hom (P.snd ≫ g) eZ.hom).hom ≫
            (Φ'.hom ◁ (α_ P.snd g eZ.hom).hom) ≫
            (Φ'.hom ◁ (P.snd ◁ β.hom)) := by
          rw [← reassoc_of% hZ]
      _ = T.iso.hom ≫ (Φ'.isoSnd.hom ▷ g') ≫ (α_ Φ'.hom P.snd g').hom := by
          dsimp only [iD]
          simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
            Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
          rw [reassoc_of% hSnd, reassoc_of% hαpair, reassoc_of% hcup, hβ]
          simp
  have compatOld : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom T
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')),
      (toOldIso T).hom ≫ (Φ.isoSnd.hom ▷ g) ≫ (α_ Φ.hom P.snd g).hom =
        ((isoFstOld T Φ).hom ▷ f) ≫ (α_ Φ.hom P.fst f).hom ≫
          (Φ.hom ◁ P.iso.hom) := by
    intro T Φ
    haveI := postcompEquiv (a := T.pt) eZ
    apply (Bicategory.postcomp T.pt eZ.hom).map_injective
    show ((toOldIso T).hom ≫ (Φ.isoSnd.hom ▷ g) ≫ (α_ Φ.hom P.snd g).hom) ▷ eZ.hom =
      (((isoFstOld T Φ).hom ▷ f) ≫ (α_ Φ.hom P.fst f).hom ≫ (Φ.hom ◁ P.iso.hom)) ▷ eZ.hom
    simp only [Bicategory.comp_whiskerRight]
    rw [toOldIso_char]
    have hOld : ((isoFstOld T Φ).hom ▷ f) ▷ eZ.hom =
        (α_ (T.fst ≫ eX.inv) f eZ.hom).hom ≫ ((T.fst ≫ eX.inv) ◁ α.inv) ≫
          (α_ (T.fst ≫ eX.inv) eX.hom f').inv ≫
          ((isoFstOld T Φ).hom ▷ eX.hom) ▷ f' ≫ (α_ (Φ.hom ≫ P.fst) eX.hom f').hom ≫
          ((Φ.hom ≫ P.fst) ◁ α.hom) ≫ (α_ (Φ.hom ≫ P.fst) f eZ.hom).inv := by
      calc ((isoFstOld T Φ).hom ▷ f) ▷ eZ.hom
          = (α_ (T.fst ≫ eX.inv) f eZ.hom).hom ≫
              ((isoFstOld T Φ).hom ▷ (f ≫ eZ.hom)) ≫
              (α_ (Φ.hom ≫ P.fst) f eZ.hom).inv := by bicategory
        _ = (α_ (T.fst ≫ eX.inv) f eZ.hom).hom ≫
              (((T.fst ≫ eX.inv) ◁ α.inv) ≫ ((isoFstOld T Φ).hom ▷ (eX.hom ≫ f')) ≫
                ((Φ.hom ≫ P.fst) ◁ α.hom)) ≫ (α_ (Φ.hom ≫ P.fst) f eZ.hom).inv := by
            have hmid : (isoFstOld T Φ).hom ▷ (f ≫ eZ.hom) =
                ((T.fst ≫ eX.inv) ◁ α.inv) ≫ ((isoFstOld T Φ).hom ▷ (eX.hom ≫ f')) ≫
                  ((Φ.hom ≫ P.fst) ◁ α.hom) := by
              calc (isoFstOld T Φ).hom ▷ (f ≫ eZ.hom)
                  = ((isoFstOld T Φ).hom ▷ (f ≫ eZ.hom)) ≫ ((Φ.hom ≫ P.fst) ◁ α.inv) ≫
                      ((Φ.hom ≫ P.fst) ◁ α.hom) := by simp
                _ = ((T.fst ≫ eX.inv) ◁ α.inv) ≫ ((isoFstOld T Φ).hom ▷ (eX.hom ≫ f')) ≫
                      ((Φ.hom ≫ P.fst) ◁ α.hom) := by
                    rw [← Bicategory.whisker_exchange_assoc]
            rw [hmid]
        _ = (α_ (T.fst ≫ eX.inv) f eZ.hom).hom ≫ ((T.fst ≫ eX.inv) ◁ α.inv) ≫
              (α_ (T.fst ≫ eX.inv) eX.hom f').inv ≫
              ((isoFstOld T Φ).hom ▷ eX.hom) ▷ f' ≫ (α_ (Φ.hom ≫ P.fst) eX.hom f').hom ≫
              ((Φ.hom ≫ P.fst) ◁ α.hom) ≫ (α_ (Φ.hom ≫ P.fst) f eZ.hom).inv := by
            bicategory
    have hSnd : (T.snd ◁ β.inv) ≫ (α_ T.snd g eZ.hom).inv ≫
          ((Φ.isoSnd.hom ▷ g) ▷ eZ.hom) ≫ ((α_ Φ.hom P.snd g).hom ▷ eZ.hom) =
        (Φ.isoSnd.hom ▷ g') ≫ (α_ Φ.hom P.snd g').hom ≫ (Φ.hom ◁ (P.snd ◁ β.inv)) ≫
          (Φ.hom ◁ (α_ P.snd g eZ.hom).inv) ≫ (α_ Φ.hom (P.snd ≫ g) eZ.hom).inv := by
      calc (T.snd ◁ β.inv) ≫ (α_ T.snd g eZ.hom).inv ≫
              ((Φ.isoSnd.hom ▷ g) ▷ eZ.hom) ≫ ((α_ Φ.hom P.snd g).hom ▷ eZ.hom)
          = (T.snd ◁ β.inv) ≫ (Φ.isoSnd.hom ▷ (g ≫ eZ.hom)) ≫
              (α_ (Φ.hom ≫ P.snd) g eZ.hom).inv ≫
              ((α_ Φ.hom P.snd g).hom ▷ eZ.hom) := by bicategory
        _ = (Φ.isoSnd.hom ▷ g') ≫ (((Φ.hom ≫ P.snd) ◁ β.inv) ≫
              (α_ (Φ.hom ≫ P.snd) g eZ.hom).inv ≫
              ((α_ Φ.hom P.snd g).hom ▷ eZ.hom)) := by
            rw [Bicategory.whisker_exchange_assoc]
        _ = (Φ.isoSnd.hom ▷ g') ≫ (α_ Φ.hom P.snd g').hom ≫ (Φ.hom ◁ (P.snd ◁ β.inv)) ≫
              (Φ.hom ◁ (α_ P.snd g eZ.hom).inv) ≫ (α_ Φ.hom (P.snd ≫ g) eZ.hom).inv := by
            bicategory
    have hα : ((Φ.hom ≫ P.fst) ◁ α.hom) =
        (α_ Φ.hom P.fst (eX.hom ≫ f')).hom ≫ (Φ.hom ◁ (P.fst ◁ α.hom)) ≫
          (α_ Φ.hom P.fst (f ≫ eZ.hom)).inv := by bicategory
    dsimp only [iD]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
    rw [hOld, isoFstOld_char, hα, hSnd, reassoc_of% Φ.compat]
    dsimp only [iOld, isoQ]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeft_comp,
      Bicategory.comp_whiskerRight, Category.assoc]
    have hβ : (Φ.hom ◁ (P.snd ◁ β.hom)) ≫ (Φ.hom ◁ (P.snd ◁ β.inv)) =
        𝟙 (Φ.hom ≫ P.snd ≫ (g ≫ eZ.hom)) := by
      simp
    rw [reassoc_of% hβ]
    bicategory
  -- The two conversion functions on pre-morphisms.
  let toNewPreHom : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ' : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom
        (⟨T.pt, T.fst ≫ eX.inv, T.snd, toOldIso T⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) P),
      Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom T
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g') :=
    fun T Φ' => ⟨Φ'.hom, isoFstNew T Φ', Φ'.isoSnd, compatNew T Φ'⟩
  let toOldPreHom : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom T
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')),
      Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom
        (⟨T.pt, T.fst ≫ eX.inv, T.snd, toOldIso T⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) P :=
    fun T Φ => ⟨Φ.hom, isoFstOld T Φ, Φ.isoSnd, compatOld T Φ⟩
  have relNew : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      {Φ' Ψ' : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom
        (⟨T.pt, T.fst ≫ eX.inv, T.snd, toOldIso T⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) P},
      Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom.Rel Φ' Ψ' →
        Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom.Rel (toNewPreHom T Φ') (toNewPreHom T Ψ') := by
    intro T Φ' Ψ' h
    obtain ⟨θ, hθ1, hθ2⟩ := h
    refine ⟨θ, ?_, hθ2⟩
    have key : ∀ Φ'' : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom
        (⟨T.pt, T.fst ≫ eX.inv, T.snd, toOldIso T⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) P,
        (isoFstNew T Φ'').hom = (ρ_ T.fst).inv ≫ (T.fst ◁ eX.counit.inv) ≫
          (α_ T.fst eX.inv eX.hom).inv ≫ (Φ''.isoFst.hom ▷ eX.hom) ≫
          (α_ Φ''.hom P.fst eX.hom).hom := fun Φ'' => rfl
    have h1 : (Φ'.isoFst.hom ▷ eX.hom) ≫ ((θ.hom ▷ P.fst) ▷ eX.hom) =
        Ψ'.isoFst.hom ▷ eX.hom := by
      rw [← Bicategory.comp_whiskerRight]
      exact congrArg (· ▷ eX.hom) hθ1
    have h2 : (α_ Φ'.hom P.fst eX.hom).hom ≫ (θ.hom ▷ (P.fst ≫ eX.hom)) =
        ((θ.hom ▷ P.fst) ▷ eX.hom) ≫ (α_ Ψ'.hom P.fst eX.hom).hom := by bicategory
    show (isoFstNew T Φ').hom ≫ (θ.hom ▷ (P.fst ≫ eX.hom)) = (isoFstNew T Ψ').hom
    rw [key Φ', key Ψ']
    simp only [Category.assoc]
    rw [h2, reassoc_of% h1]
  have roundtripRel : ∀ (T : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')
      (Φ : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom T
        (⟨P.pt, P.fst ≫ eX.hom, P.snd, isoQ⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f' g')),
      Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom.Rel (toNewPreHom T (toOldPreHom T Φ)) Φ := by
    intro T Φ
    have key : ∀ Φ'' : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom
        (⟨T.pt, T.fst ≫ eX.inv, T.snd, toOldIso T⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) P,
        (isoFstNew T Φ'').hom = (ρ_ T.fst).inv ≫ (T.fst ◁ eX.counit.inv) ≫
          (α_ T.fst eX.inv eX.hom).inv ≫ (Φ''.isoFst.hom ▷ eX.hom) ≫
          (α_ Φ''.hom P.fst eX.hom).hom := fun Φ'' => rfl
    refine ⟨Iso.refl Φ.hom, ?_, ?_⟩
    · show (isoFstNew T (toOldPreHom T Φ)).hom ≫
        ((Iso.refl Φ.hom).hom ▷ (P.fst ≫ eX.hom)) = Φ.isoFst.hom
      haveI : (Bicategory.postcomp T.pt eX.inv).IsEquivalence :=
        (CategoryTheory.Equivalence.mk (Bicategory.postcomp _ eX.inv)
          (Bicategory.postcomp _ eX.hom)
          ((Bicategory.rightUnitorNatIso _ _).symm ≪≫
            (Bicategory.postcomposing _ _ _).mapIso eX.counit.symm ≪≫
            (Bicategory.associatorNatIsoLeft _ _ _).symm)
          ((Bicategory.associatorNatIsoLeft _ _ _) ≪≫
            (Bicategory.postcomposing _ _ _).mapIso eX.unit.symm ≪≫
            Bicategory.rightUnitorNatIso _ _)).isEquivalence_functor
      apply (Bicategory.postcomp T.pt eX.inv).map_injective
      show (((isoFstNew T (toOldPreHom T Φ)).hom ≫
          ((Iso.refl Φ.hom).hom ▷ (P.fst ≫ eX.hom))) ▷ eX.inv) = (Φ.isoFst.hom ▷ eX.inv)
      simp only [Bicategory.comp_whiskerRight]
      rw [key (toOldPreHom T Φ)]
      dsimp only [toOldPreHom]
      simp only [Bicategory.comp_whiskerRight, Category.assoc]
      rw [show ((isoFstOld T Φ).hom ▷ eX.hom) ▷ eX.inv =
          (iOld T Φ).hom ▷ eX.inv from congrArg (· ▷ eX.inv) (isoFstOld_char T Φ)]
      dsimp only [iOld]
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
      simp
    · show Φ.isoSnd.hom ≫ ((Iso.refl Φ.hom).hom ▷ P.snd) = Φ.isoSnd.hom
      simp
  refine ⟨isoQ, ⟨Limits.IsTerminal.ofUniqueHom
    (fun T => Quotient.mk _
      (toNewPreHom T (Stacks.CategoryTheory.Bicategory.twoFibreProductPreHom hP
        (⟨T.pt, T.fst ≫ eX.inv, T.snd, toOldIso T⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq f g)))) ?_⟩⟩
  intro T m
  refine Quotient.inductionOn m (fun Φ => ?_)
  apply Quotient.sound
  exact (roundtripRel T Φ).symm.trans
    (relNew T (Stacks.CategoryTheory.Bicategory.twoFibreProductPreHom_rel hP (toOldPreHom T Φ) _))

end HodgeAtoms.Stack.StacksBridge
