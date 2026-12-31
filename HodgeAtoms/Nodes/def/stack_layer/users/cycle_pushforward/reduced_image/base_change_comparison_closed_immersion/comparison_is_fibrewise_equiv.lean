module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.nested_comparison_cone_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.nested_comparison_transport_iso

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w v₁ u₁

/-- The square iso pasted from the specified modification `e` and the defining cell of
`𝒲 ×_𝒱 ℋ`: `(π_𝒲 ≫ ιW) ≫ p ≅ π_ℋ ≫ (h ≫ ιV)`. This is the cone datum for the canonical
comparison `G`. -/
noncomputable def comparisonSquareIso
    {C : Type u₁} [Category.{v₁} C]
    {𝒲 𝒳 𝒱 𝒴 ℋ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (ιW : 𝒲 ⟶ 𝒳) (ιV : 𝒱 ⟶ 𝒴)
    (f : 𝒲 ⟶ 𝒱) (p : 𝒳 ⟶ 𝒴)
    (e : (f ≫ ιV) ≅ (ιW ≫ p))
    (h : ℋ ⟶ 𝒱) :
    ((TauCeti.Stack.twoFiberProduct.fst f h ≫ ιW) ≫ p) ≅
      (TauCeti.Stack.twoFiberProduct.snd f h ≫ (h ≫ ιV)) :=
  (α_ (TauCeti.Stack.twoFiberProduct.fst f h) ιW p) ≪≫
    ((TauCeti.Stack.twoFiberProduct.fst f h) ◁ᵢ e.symm) ≪≫
    (α_ (TauCeti.Stack.twoFiberProduct.fst f h) f ιV).symm ≪≫
    ((twoFibreProductComm f h) ▷ᵢ ιV) ≪≫
    (α_ (TauCeti.Stack.twoFiberProduct.snd f h) h ιV)

/-- The right pasting for `G` against the defining cell of `𝒳 ×_𝒴 ℋ` as an iso:
`(G ≫ π_𝒳) ≫ p ≅ π_ℋ ≫ (h ≫ ιV)`, assembled from the `𝒳 ×_𝒴 ℋ` associators, its
comparison, and `gB`. The cone coherence for `G` is the equality of this iso with
`(gA ▷ᵢ p) ≪≫ comparisonSquareIso`. -/
noncomputable def comparisonGRightIso
    {C : Type u₁} [Category.{v₁} C]
    {𝒲 𝒳 𝒱 𝒴 ℋ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (ιV : 𝒱 ⟶ 𝒴)
    (f : 𝒲 ⟶ 𝒱) (p : 𝒳 ⟶ 𝒴)
    (h : ℋ ⟶ 𝒱)
    (G : (TauCeti.Stack.twoFiberProduct f h) ⟶
      (TauCeti.Stack.twoFiberProduct p (h ≫ ιV)))
    (gB : G ≫ TauCeti.Stack.twoFiberProduct.snd p
        (h ≫ ιV) ≅
      TauCeti.Stack.twoFiberProduct.snd f h) :
    ((G ≫ TauCeti.Stack.twoFiberProduct.fst p
      (h ≫ ιV)) ≫ p) ≅
      (TauCeti.Stack.twoFiberProduct.snd f h ≫ (h ≫ ιV)) :=
  (α_ G (TauCeti.Stack.twoFiberProduct.fst p
    (h ≫ ιV)) p) ≪≫
    (G ◁ᵢ (twoFibreProductComm p
      (h ≫ ιV))) ≪≫
    (α_ G (TauCeti.Stack.twoFiberProduct.snd p
      (h ≫ ιV))
      (h ≫ ιV)).symm ≪≫
    (gB ▷ᵢ (h ≫ ιV))

/-- The right pasting for `E` against the defining cell of `𝒲 ×_𝒳 (𝒳 ×_𝒴 ℋ)` as an iso:
`(E ≫ π_𝒲) ≫ ιW ≅ G ≫ π_𝒳`, assembled from the `𝒲 ×_𝒳 (𝒳 ×_𝒴 ℋ)` associators, its
comparison, and `eB`. The cone coherence for `E` is the equality of this iso with
`(eA ▷ᵢ ιW) ≪≫ gA.symm`. -/
noncomputable def comparisonERightIso
    {C : Type u₁} [Category.{v₁} C]
    {𝒲 𝒳 𝒱 𝒴 ℋ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, max v w}}
    (ιW : 𝒲 ⟶ 𝒳) (ιV : 𝒱 ⟶ 𝒴)
    (f : 𝒲 ⟶ 𝒱) (p : 𝒳 ⟶ 𝒴)
    (h : ℋ ⟶ 𝒱)
    (G : (TauCeti.Stack.twoFiberProduct f h) ⟶
      (TauCeti.Stack.twoFiberProduct p (h ≫ ιV)))
    (E : (TauCeti.Stack.twoFiberProduct f h) ⟶
      (TauCeti.Stack.twoFiberProduct ιW
        (TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV))))
    (eB : E ≫ TauCeti.Stack.twoFiberProduct.snd ιW
        (TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV)) ≅ G) :
    ((E ≫ TauCeti.Stack.twoFiberProduct.fst ιW
      (TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV))) ≫ ιW) ≅
      (G ≫ TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV)) :=
  (α_ E (TauCeti.Stack.twoFiberProduct.fst ιW
    (TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV))) ιW) ≪≫
    (E ◁ᵢ (twoFibreProductComm ιW
      (TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV)))) ≪≫
    (α_ E (TauCeti.Stack.twoFiberProduct.snd ιW
      (TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV)))
      (TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV))).symm ≪≫
    (eB ▷ᵢ (TauCeti.Stack.twoFiberProduct.fst p (h ≫ ιV)))

set_option backward.isDefEq.respectTransparency false in
private lemma comparisonSquareIso_hom_app
    {W X V Y H : StackInGroupoids.{u}}
    (ιW : StackInGroupoids.Hom W X) (ιV : StackInGroupoids.Hom V Y)
    (f : StackInGroupoids.Hom W V) (p : StackInGroupoids.Hom X Y)
    (e : ((show W.toSchPseudofunctor ⟶ V.toSchPseudofunctor from f) ≫
        (show V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from ιV)) ≅
      ((show W.toSchPseudofunctor ⟶ X.toSchPseudofunctor from ιW) ≫
        (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from p)))
    (t : StackInGroupoids.Hom H V)
    (b : LocallyDiscrete (Scheme.{u}ᵒᵖ))
    (x : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).obj b) :
    ((comparisonSquareIso.{u, u + 1, u, u + 1} ιW ιV f p e t).hom.as.app b).toNatTrans.app x =
      (e.symm.hom.as.app b).toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t).app b).toFunctor.obj x) ≫
        (ιV.app b).toFunctor.map x.iso.hom := by
  simp only [comparisonSquareIso, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.symm_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    Cat.Hom₂.comp_app, Cat.associator_hom_app, Cat.associator_inv_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, twoFibreProductComm,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
    eqToHom_refl]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]

/-- The canonical comparison from the two 2-fibre-product universal properties is a fibrewise
equivalence when the base map is fully faithful. The commutation isomorphisms `gA`, `gB`,
`eA`, `eB` are the defining cells of the canonical cone: `gA`, `gB` are coherent against the
specified square `e` pasted with the defining cell of `W ×_V H`, and `eA`, `eB` are
coherent against `G` and the defining cell of `X ×_Y H`. The morphisms `G`, `E` are written
at the pseudofunctor level, definitionally the `Hom`s between the `twoFibreProductStack`s. -/
@[blueprint "reduced_image.base_change_comparison_closed_immersion.comparison_factorization.comparison_is_fibrewise_equiv"]
public theorem comparison_is_fibrewise_equiv_of_fullyFaithful_base
    {W X V Y H : StackInGroupoids.{u}}
    (ιW : StackInGroupoids.Hom W X) (ιV : StackInGroupoids.Hom V Y)
    (f : StackInGroupoids.Hom W V) (p : StackInGroupoids.Hom X Y)
    (e : ((show W.toSchPseudofunctor ⟶ V.toSchPseudofunctor from f) ≫
        (show V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from ιV)) ≅
      ((show W.toSchPseudofunctor ⟶ X.toSchPseudofunctor from ιW) ≫
        (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from p)))
    (hιV : ∀ S : Scheme.{u},
      (ιV.app ⟨Opposite.op S⟩).toFunctor.Faithful ∧
        (ιV.app ⟨Opposite.op S⟩).toFunctor.Full)
    (t : StackInGroupoids.Hom H V) :
    ∃ (G : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) ⟶
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} p (Pseudofunctor.StrongTrans.vcomp t ιV)))
      (E : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) ⟶
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} ιW
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p (Pseudofunctor.StrongTrans.vcomp t ιV))))
      (gA : G ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
          (Pseudofunctor.StrongTrans.vcomp t ιV) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t ≫ ιW)
      (gB : G ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
          (Pseudofunctor.StrongTrans.vcomp t ιV) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)
      (eA : E ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ιW
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p (Pseudofunctor.StrongTrans.vcomp t ιV)) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t)
      (eB : E ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ιW
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p (Pseudofunctor.StrongTrans.vcomp t ιV)) ≅ G)
      (hT : ((E ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ιW
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p (Pseudofunctor.StrongTrans.vcomp t ιV))) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p (Pseudofunctor.StrongTrans.vcomp t ιV)) ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t),
      ((gA ▷ᵢ p) ≪≫ comparisonSquareIso ιW ιV f p e t =
        comparisonGRightIso ιV f p t G gB) ∧
      ((eA ▷ᵢ ιW) ≪≫ gA.symm =
        comparisonERightIso ιW ιV f p t G E eB) ∧
      StackInGroupoids.Hom.IsFiberwiseEquiv
        (show StackInGroupoids.Hom (twoFibreProductStack f t)
          (twoFibreProductStack ιW
            (show StackInGroupoids.Hom
              (twoFibreProductStack p (Pseudofunctor.StrongTrans.vcomp t ιV)) X from
              TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
                (Pseudofunctor.StrongTrans.vcomp t ιV))) from E) := by
  obtain ⟨G, gA, gB, hG⟩ :=
    (twoFibreProduct_universal.{u, u + 1, u, u + 1}
      (f := p) (g := Pseudofunctor.StrongTrans.vcomp t ιV)
      (K := TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)).1
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t ≫ ιW)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)
      (comparisonSquareIso ιW ιV f p e t)
  obtain ⟨E, eA, eB, hE⟩ :=
    (twoFibreProduct_universal.{u, u + 1, u, u + 1}
      (f := ιW)
      (g := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p (Pseudofunctor.StrongTrans.vcomp t ιV))
      (K := TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)).1
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t) G gA.symm
  refine ⟨G, E, gA, gB, eA, eB, (eB ▷ᵢ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
    (Pseudofunctor.StrongTrans.vcomp t ιV)) ≪≫ gB, ?_, ?_, ?_⟩
  · apply Iso.ext
    show (((gA ▷ᵢ p) ≪≫ comparisonSquareIso ιW ιV f p e t).hom =
      (comparisonGRightIso ιV f p t G gB).hom)
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom]
    exact hG
  · apply Iso.ext
    show (((eA ▷ᵢ ιW) ≪≫ gA.symm).hom =
      (comparisonERightIso ιW ιV f p t G E eB).hom)
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom]
    exact hE
  · let fstA := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t
    let sndA := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t
    let tι := Pseudofunctor.StrongTrans.vcomp t ιV
    let fstB := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p tι
    let coneG := comparisonSquareIso.{u, u + 1, u, u + 1} ιW ιV f p e t
    let G₀ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1}
      p tι (fstA ≫ ιW) sndA coneG
    let gA₀ := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u, u, u + 1}
      p tι (fstA ≫ ιW) sndA coneG
    let E₀ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u, u, u + 1}
      ιW fstB fstA G₀ gA₀.symm
    obtain ⟨isoEE₀⟩ : Nonempty (E ≅ E₀) :=
      nestedComparisonConeIso.{u + 1, u, u, u + 1}
        ιW p tι fstA sndA coneG G E gA gB eA eB
        (by simpa only [Category.assoc, twoFibreProductComm] using hG)
        (by simpa only [Category.assoc, Iso.symm_hom, twoFibreProductComm] using hE)
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 ?_
    intro S
    let s : LocallyDiscrete (Scheme.{u}ᵒᵖ) := ⟨Opposite.op S⟩
    let eNat : (f.app s).toFunctor ⋙ (ιV.app s).toFunctor ≅
        (ιW.app s).toFunctor ⋙ (p.app s).toFunctor :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e s)
    have hInv : eNat.inv = (e.inv.as.app s).toNatTrans :=
      (Cat.Hom.toNatIso_inv (Pseudofunctor.StrongTrans.isoApp e s)).trans
        (congrArg Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.isoApp_inv e s))
    let right := (t.app s).toFunctor ⋙ (ιV.app s).toFunctor
    let paste := (CategoricalPullback.pullbackRightPullbackFstEquiv
      (p.app s).toFunctor right (ιW.app s).toFunctor).functor
    obtain ⟨isoTransport⟩ : Nonempty ((E₀.app s).toFunctor ⋙ paste ≅
        transportMap eNat (Iso.refl right)) :=
      nestedComparisonTransportIso.{u + 1, u, u, u + 1} ιW ιV f p t coneG s eNat
        (by
          intro x
          rw [hInv]
          exact comparisonSquareIso_hom_app ιW ιV f p e t s x)
    let : (ιV.app s).toFunctor.Faithful := (hιV S).1
    let : (ιV.app s).toFunctor.Full := (hιV S).2
    have hTransport : (transportMap eNat (Iso.refl right)).IsEquivalence :=
      transportMap_isEquivalence eNat (Iso.refl right) (Functor.FullyFaithful.ofFullyFaithful _)
    have hPasted : ((E₀.app s).toFunctor ⋙ paste).IsEquivalence :=
      (Functor.isEquivalence_iff_of_iso isoTransport).2 hTransport
    have hPaste : paste.IsEquivalence := Equivalence.isEquivalence_functor
      (CategoricalPullback.pullbackRightPullbackFstEquiv
        (p.app s).toFunctor right (ιW.app s).toFunctor)
    have hE₀ :=
      @Functor.isEquivalence_of_comp_right _ _ _ _ _ _ (E₀.app s).toFunctor paste hPaste hPasted
    have isoApp : (E.app s).toFunctor ≅ (E₀.app s).toFunctor :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp isoEE₀ s)
    exact (Functor.isEquivalence_iff_of_iso isoApp).2 hE₀

end HodgeAtoms.Stack
