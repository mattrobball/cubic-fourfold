module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_display_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_point_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_projection_at_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.Stack.twoFiberProduct
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The absolute contraction transports every section along the same slice
contraction, over the prescribed base comparison. -/
theorem forgettingAbsolutePoint
    {S : Scheme.{0}}
    {F G B : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (p : F ⟶ B) (q : G ⟶ B)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hB : ∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩))
    (sF : F.IsStack (Scheme.fppfTopology.over S))
    (sG : G.IsStack (Scheme.fppfTopology.over S))
    (sB : B.IsStack (Scheme.fppfTopology.over S))
    (hX : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((TauCeti.Stack.twoFiberProduct p q).obj ⟨U⟩))
    (sX : (TauCeti.Stack.twoFiberProduct p q).IsStack (Scheme.fppfTopology.over S))
    {iF : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    {iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G)}
    {iB : B ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension B)}
    (hf : IsSliceInclusion.{1, 0, 0, 1} F iF) (hg : IsSliceInclusion.{1, 0, 0, 1} G iG)
    (hb : IsSliceInclusion.{1, 0, 0, 1} B iB)
    (P : sliceExtension F ⟶ sliceExtension B) (Q : sliceExtension G ⟶ sliceExtension B)
    (ip : iF ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft P ≅ p ≫ iB)
    (iq : iG ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft Q ≅ q ≫ iB)
    (ep : P ≅ sliceExtensionMap p) (eq : Q ≅ sliceExtensionMap q)
    (hp : ∀ (T : Over S) (x : F.obj ⟨op T⟩), ∃ h,
      (ep.hom.as.app ⟨op T.left⟩).toNatTrans.app ((iF.app ⟨op T⟩).toFunctor.obj x) =
        (ip.hom.as.app ⟨op T⟩).toNatTrans.app x ≫ eqToHom h)
    (hq : ∀ (T : Over S) (x : G.obj ⟨op T⟩), ∃ h,
      (eq.hom.as.app ⟨op T.left⟩).toNatTrans.app ((iG.app ⟨op T⟩).toFunctor.obj x) =
        (iq.hom.as.app ⟨op T⟩).toNatTrans.app x ≫ eqToHom h) 
    {D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (c : G ⟶ D)
    (hD : ∀ U : (Over S)ᵒᵖ, IsGroupoid (D.obj ⟨U⟩))
    (sD : D.IsStack (Scheme.fppfTopology.over S))
    (hY : ∀ U : (Over S)ᵒᵖ, IsGroupoid ((TauCeti.Stack.twoFiberProduct c c).obj ⟨U⟩))
    (sY : (TauCeti.Stack.twoFiberProduct c c).IsStack (Scheme.fppfTopology.over S))
    {iD : D ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension D)}
    (hd : IsSliceInclusion.{1, 0, 0, 1} D iD)
    (C : sliceExtension G ⟶ sliceExtension D)
    (ic : iG ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft C ≅ c ≫ iD)
    (ec : C ≅ sliceExtensionMap c)
    (hc : ∀ (T : Over S) (x : G.obj ⟨op T⟩), ∃ h,
      (ec.hom.as.app ⟨op T.left⟩).toNatTrans.app ((iG.app ⟨op T⟩).toFunctor.obj x) =
        (ic.hom.as.app ⟨op T⟩).toNatTrans.app x ≫ eqToHom h)
    (r : TauCeti.Stack.twoFiberProduct p q ⟶ TauCeti.Stack.twoFiberProduct c c)
    (pr : r ≫ fst c c ≅ snd p q) :
    let a := sliceExtensionMap p
    let b := sliceExtensionMap q
    let d := sliceExtensionMap c
    let x := lift a b (sliceExtensionMap (fst p q)) (sliceExtensionMap (snd p q))
      (sliceExtensionMap_twoFiberProduct_commIso p q hF hG hB sF sG sB hX sX)
    let u := lift P Q (fst a b) (snd a b)
      (whiskerLeftIso (fst a b) ep ≪≫ TauCeti.Stack.twoFiberProduct.iso a b ≪≫
        whiskerLeftIso (snd a b) eq.symm)
    let y := lift d d (sliceExtensionMap (fst c c)) (sliceExtensionMap (snd c c))
      (sliceExtensionMap_twoFiberProduct_commIso c c hG hG hD sG sG sD hY sY)
    let v := lift C C (fst d d) (snd d d)
      (whiskerLeftIso (fst d d) ec ≪≫ TauCeti.Stack.twoFiberProduct.iso d d ≪≫
        whiskerLeftIso (snd d d) ec.symm)
    ∀ (L : (y ≫ v) ≫ fst C C ≅ sliceExtensionMap (fst c c))
      (J : (x ≫ u) ≫ snd P Q ≅ sliceExtensionMap (snd p q)),
      (∀ T x, ∃ e, (L.hom.as.app T).toNatTrans.app x = eqToHom e) →
      (∀ T x, ∃ e, (J.inv.as.app T).toNatTrans.app x = eqToHom e) →
      ∀ (R : TauCeti.Stack.twoFiberProduct P Q ⟶ TauCeti.Stack.twoFiberProduct C C)
        (h : (x ≫ u) ≫ R ≅ sliceExtensionMap r ≫ (y ≫ v))
        (π : R ≫ fst C C ≅ snd P Q),
        (x ≫ u) ◁ π.hom = (α_ (x ≫ u) R (fst C C)).inv ≫ h.hom ▷ fst C C ≫
          ((α_ (sliceExtensionMap r) (y ≫ v) (fst C C)) ≪≫ whiskerLeftIso _ L ≪≫
            sliceExtensionMap_comp_iso hG r (fst c c) ≪≫ sliceExtensionMapIso pr ≪≫ J.symm).hom →
    ∀ (T : Over S) (o : G.obj ⟨op T⟩),
      let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
      let t := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
      ∀ (z : (TauCeti.Stack.twoFiberProduct P Q).obj t) (b₀ : z.snd ≅ (iG.app s).toFunctor.obj o),
      let w := (R.app t).toFunctor.obj z
      ∃ (a₀ : F.obj s) (e : (p.app s).toFunctor.obj a₀ ≅ (q.app s).toFunctor.obj o)
        (l : z.fst ≅ (iF.app s).toFunctor.obj a₀),
        (P.app t).toFunctor.map l.hom ≫ (ip.hom.as.app s).toNatTrans.app a₀ ≫
          (iB.app s).toFunctor.map e.hom =
          z.iso.hom ≫ (Q.app t).toFunctor.map b₀.hom ≫ (iq.hom.as.app s).toNatTrans.app o ∧
        let f : (TauCeti.Stack.twoFiberProduct p q).obj s := ⟨a₀, o, e⟩
        ∀ (A : (TauCeti.Stack.twoFiberProduct c c).obj s),
          (r.app s).toFunctor.obj f = A → (ho : A.fst = o) →
          HEq ((pr.hom.as.app s).toNatTrans.app f) (𝟙 o) →
          ∃ k : w.snd ≅ (iG.app s).toFunctor.obj A.snd,
            (C.app t).toFunctor.map ((π.hom.as.app t).toNatTrans.app z ≫
              b₀.hom ≫ eqToHom (congrArg (iG.app s).toFunctor.obj ho.symm)) ≫
              (ic.hom.as.app s).toNatTrans.app A.fst ≫ (iD.app s).toFunctor.map A.iso.hom =
              w.iso.hom ≫ (C.app t).toFunctor.map k.hom ≫ (ic.hom.as.app s).toNatTrans.app A.snd := by
  intro a b d x u y v L J hL hJ R h π hπ T o s t z b₀ w
  obtain ⟨a₀, e, l, hl⟩ := forgettingFibreRepresentative p q hf hb P Q ip iq T o z b₀
  refine ⟨a₀, e, l, hl, ?_⟩
  intro f A hA ho hpr
  have hp₀ : ∃ m, (pr.hom.as.app s).toNatTrans.app f = eqToHom m := by
    have aux {D : Type 1} [Category.{0} D] {x y : D} (a : x ⟶ y)
        (h : x = y) (he : HEq a (𝟙 y)) : ∃ m, a = eqToHom m := by
      subst x
      exact ⟨rfl, eq_of_heq he⟩
    exact aux _ ((congrArg (fun z => z.fst) hA).trans ho) hpr
  let z' := ((x ≫ u).app t).toFunctor.obj ((inclFibre T.left T.hom).obj f)
  let w' := ((y ≫ v).app t).toFunctor.obj ((inclFibre T.left T.hom).obj A)
  obtain ⟨α, β, h₁⟩ := forgettingDisplayedPoint p q hF hG hB sF sG sB hX sX
    hf hg hb P Q ip iq ep eq hp hq T f
  obtain ⟨γ, δ, h₂⟩ := forgettingDisplayedPoint c c hG hG hD sG sG sD hY sY
    hg hg hd C C ic ic ec ec hc hc T A
  obtain ⟨v₀, h₀, hv⟩ := forgettingProjectionAtPoint hG pr (x ≫ u) (y ≫ v) (fst C C) (snd P Q)
    L J hL hJ R h π hπ T f hp₀
  let U := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip s)).app a₀ ≪≫
    (iB.app s).toFunctor.mapIso e
  let V := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq s)).app o
  have hu : U.hom = (ip.hom.as.app s).toNatTrans.app a₀ ≫ (iB.app s).toFunctor.map e.hom := by
    simp only [U, Iso.trans_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom, Functor.mapIso_hom]
  have hv' : V.hom = (iq.hom.as.app s).toNatTrans.app o := by
    simp only [V, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  let π₀ := (π.hom.as.app t).toNatTrans
  have hπ₀ {z z' : (TauCeti.Stack.twoFiberProduct P Q).obj t} (g : z ⟶ z') :
      ((R.app t).toFunctor.map g).fst ≫ π₀.app z' = π₀.app z ≫ g.snd := π₀.naturality g
  subst A
  refine forgettingProjectionTransfer (P := (P.app t).toFunctor) (I := (Q.app t).toFunctor)
    (Q := (C.app t).toFunctor) (R.app t).toFunctor (fun z => π₀.app z) hπ₀ z z' w' v₀
    l (b₀ ≪≫ eqToIso (congrArg (iG.app s).toFunctor.obj ho.symm)) (eqToIso α)
    (eqToIso (β.trans (congrArg (iG.app s).toFunctor.obj ho.symm))) U
    ((Q.app t).toFunctor.mapIso (eqToIso (congrArg (iG.app s).toFunctor.obj ho)) ≪≫ V)
    ?_ ?_ (eqToIso γ) (eqToIso δ) _ _ h₂ ?_
  · simp only [Iso.trans_hom, hu, hv', Functor.map_comp, Functor.mapIso_hom, eqToIso.hom,
      eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact hl
  · simp only [Iso.trans_hom, hu, hv', Functor.mapIso_hom, eqToIso.hom,
      eqToHom_map, eqToHom_trans_assoc]
    simpa only [eqToHom_map] using h₁
  · change (π.hom.as.app t).toNatTrans.app z' ≫ _ = _
    erw [hv, Category.assoc, eqToIso.hom, eqToHom_trans]
    rfl

end HodgeAtoms.Stack
