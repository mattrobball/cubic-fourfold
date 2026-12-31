module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.comp.incl.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.Stack.twoFiberProduct
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The changed presentation of a slice point has exactly the two given
restriction cells on its legs. -/
theorem forgettingDisplayedPoint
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
        (iq.hom.as.app ⟨op T⟩).toNatTrans.app x ≫ eqToHom h) :
    let a := sliceExtensionMap p
    let b := sliceExtensionMap q
    let c := sliceExtensionMap_twoFiberProduct_commIso p q hF hG hB sF sG sB hX sX
    let x := lift a b (sliceExtensionMap (fst p q)) (sliceExtensionMap (snd p q)) c
    let u := lift P Q (fst a b) (snd a b)
      (whiskerLeftIso (fst a b) ep ≪≫ TauCeti.Stack.twoFiberProduct.iso a b ≪≫
        whiskerLeftIso (snd a b) eq.symm)
    ∀ (T : Over S) (w : (TauCeti.Stack.twoFiberProduct p q).obj ⟨op T⟩),
      let s := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
      let t := (⟨op T.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)
      let z := ((x ≫ u).app t).toFunctor.obj ((inclFibre T.left T.hom).obj w)
      ∃ (l : z.fst = (iF.app s).toFunctor.obj w.fst)
        (r : z.snd = (iG.app s).toFunctor.obj w.snd),
        (P.app t).toFunctor.map (eqToHom l) ≫ (ip.hom.as.app s).toNatTrans.app w.fst ≫
          (iB.app s).toFunctor.map w.iso.hom =
        z.iso.hom ≫ (Q.app t).toFunctor.map (eqToHom r) ≫ (iq.hom.as.app s).toNatTrans.app w.snd := by
  intro a b c x u T w s t z
  have l : z.fst = (iF.app s).toFunctor.obj w.fst :=
    (sliceMap_obj_inclFibre_eq (fst p q) T.left T.hom w).trans
      (Functor.congr_obj (hf.choose T) w.fst).symm
  have r : z.snd = (iG.app s).toFunctor.obj w.snd :=
    (sliceMap_obj_inclFibre_eq (snd p q) T.left T.hom w).trans
      (Functor.congr_obj (hg.choose T) w.snd).symm
  refine ⟨l, r, ?_⟩
  let k := (inclFibre (F := TauCeti.Stack.twoFiberProduct p q) T.left T.hom).obj w
  have zc : z.iso.hom = (ep.hom.as.app t).toNatTrans.app z.fst ≫
      (c.hom.as.app t).toNatTrans.app k ≫ (eq.inv.as.app t).toNatTrans.app z.snd := by rfl
  have hc := sliceExtensionMap_twoFiberProduct_commIso_hom_app_inclFibre
    p q hF hG hB sF sG sB hX sX T.left T.hom w
  have hi := Functor.congr_hom (hb.choose T) w.iso.hom
  obtain ⟨e, he⟩ := hp T w.fst
  obtain ⟨d, hd⟩ := hq T w.snd
  have hl := (ep.hom.as.app t).toNatTrans.naturality (eqToHom l)
  have hr := (eq.hom.as.app t).toNatTrans.naturality (eqToHom r)
  erw [he] at hl
  erw [hd] at hr
  have hcancel := congrArg (fun m => (m.as.app t).toNatTrans.app z.snd) eq.inv_hom_id
  change (eq.inv.as.app t).toNatTrans.app z.snd ≫ (eq.hom.as.app t).toNatTrans.app z.snd =
    𝟙 _ at hcancel
  have chain {D : Type 1} [Category.{0} D]
      {a b c d e f g h i j k l : D}
      {A : a ⟶ b} {B : b ⟶ c} {C : c ⟶ d} {E : a ⟶ e} {F : e ⟶ f} {G : f ⟶ d}
      {m : a ⟶ g} {n : h ⟶ e} {o : e ⟶ h} {y : g ⟶ h} {v : i ⟶ j}
      {u : c = k} {u' : g = k} {w : d = l} {w' : h = l}
      {a₁ : c = i} {a₂ : j = d} {b₁ : g = i} {b₂ : j = h}
      (h1 : A ≫ B ≫ eqToHom u = m ≫ eqToHom u')
      (h2 : F ≫ G ≫ eqToHom w = o ≫ eqToHom w')
      (h3 : E = m ≫ y ≫ n)
      (h4 : y = eqToHom b₁ ≫ v ≫ eqToHom b₂)
      (h5 : C = eqToHom a₁ ≫ v ≫ eqToHom a₂)
      (h6 : n ≫ o = 𝟙 _) : A ≫ B ≫ C = E ≫ F ≫ G := by
    subst k l i j g h
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h1 h2 h4 h5
    rw [h3, h4, h5, h2, ← Category.assoc A, h1]
    simp only [Category.assoc, h6, Category.comp_id]
  simp only [eqToHom_map] at hl hr ⊢
  exact chain hl hr zc hc hi hcancel

end HodgeAtoms.Stack
