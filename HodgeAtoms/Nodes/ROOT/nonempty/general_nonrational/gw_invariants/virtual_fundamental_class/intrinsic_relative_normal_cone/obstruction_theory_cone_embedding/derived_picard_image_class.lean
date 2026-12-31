module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_map_assignment
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.api
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism_public.comp_four_conj
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.exists_unique
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_kernel_cokernel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.quotient_image_class

import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_pushforward
public section

universe wA w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack


/-- Transport the image of a map on sections through two sheaf isomorphisms. -/
theorem sections_image_conjugate
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {M N M' N' : Sheaf J AddCommGrpCat.{w}}
    (f : M ⟶ N) (g : M' ⟶ N') (a : M ≅ M') (b : N ≅ N')
    (h : f = a.hom ≫ g ≫ b.inv) (U : C) (z : N.obj.obj (op U)) :
    (∃ c, f.hom.app (op U) c = z) ↔
      ∃ c, g.hom.app (op U) c = b.hom.hom.app (op U) z := by
  subst f
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨a.hom.hom.app (op U) c, ?_⟩
    exact (congrArg (fun k : N' ⟶ N' => k.hom.app (op U)
      (g.hom.app (op U) (a.hom.hom.app (op U) c))) b.inv_hom_id).symm
  · rintro ⟨c, hc⟩
    refine ⟨a.inv.hom.app (op U) c, ?_⟩
    have ha : a.hom.hom.app (op U) (a.inv.hom.app (op U) c) = c :=
      congrArg (fun k : M' ⟶ M' => k.hom.app (op U) c) a.inv_hom_id
    change b.inv.hom.app (op U) (g.hom.app (op U)
      (a.hom.hom.app (op U) (a.inv.hom.app (op U) c))) = z
    rw [ha, hc]
    exact congrArg (fun k : N ⟶ N => k.hom.app (op U) z) b.hom_inv_id

/-- On the numerator of a right fraction, the kernel map is invertible
and the cokernel map is conjugate to derived H¹. -/
theorem truncation_right_fraction
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory.{wA} A]
    {P K L : CochainComplex A ℤ} (s : P ⟶ K) (hs : IsIso (DerivedCategory.Q.map s)) (g : P ⟶ L)
    (u : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L)
    (hfac : DerivedCategory.Q.map s ≫ u = DerivedCategory.Q.map g)
    (h0 : IsIso ((DerivedCategory.homologyFunctor A 0).map u))
    (h1 : Mono ((DerivedCategory.homologyFunctor A 1).map u)) :
    let T := transportedGoodTruncationArrow (A := A)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian A).toPreadditive)
    let D := DerivedCategory.homologyFunctor A 1
    IsIso (kernel.map (T.obj P).hom (T.obj L).hom (T.map g).left
      (T.map g).right (T.map g).w.symm) ∧
    Mono (cokernel.map (T.obj P).hom (T.obj L).hom (T.map g).left
      (T.map g).right (T.map g).w) ∧
    ∃ (a : cokernel (T.obj P).hom ≅ D.obj (DerivedCategory.Q.obj K))
      (b : cokernel (T.obj L).hom ≅ D.obj (DerivedCategory.Q.obj L)),
      cokernel.map (T.obj P).hom (T.obj L).hom (T.map g).left
        (T.map g).right (T.map g).w = a.hom ≫ D.map u ≫ b.inv := by
  intro T D
  have hT : T = goodTruncationArrow A := rfl
  rw [hT]
  have hmap : ∀ n : ℤ, HomologicalComplex.homologyMap g n =
      (DerivedCategory.homologyFunctorFactors A n).inv.app P ≫
        ((DerivedCategory.homologyFunctor A n).map
            (DerivedCategory.Q.map s) ≫
          (DerivedCategory.homologyFunctor A n).map u) ≫
        (DerivedCategory.homologyFunctorFactors A n).hom.app L := by
    intro n
    rw [← Functor.map_comp, hfac]
    exact (NatIso.naturality_1
      (DerivedCategory.homologyFunctorFactors A n) g).symm

  obtain ⟨a₀, b₀, a₁, b₁, hk, hc⟩ := goodTruncationArrow_kernel_cokernel_map_conj g
  have hi : IsIso (kernel.map ((goodTruncationArrow A).obj P).hom ((goodTruncationArrow A).obj L).hom ((goodTruncationArrow A).map g).left
      ((goodTruncationArrow A).map g).right ((goodTruncationArrow A).map g).w.symm) := by
    rw [hk, hmap]
    infer_instance
  let e := DerivedCategory.homologyFunctorFactors A 1
  let a := a₁ ≪≫ (e.app P).symm ≪≫ D.mapIso (asIso (DerivedCategory.Q.map s))
  let b := b₁ ≪≫ (e.app L).symm
  have hc' : cokernel.map ((goodTruncationArrow A).obj P).hom ((goodTruncationArrow A).obj L).hom ((goodTruncationArrow A).map g).left
      ((goodTruncationArrow A).map g).right ((goodTruncationArrow A).map g).w = a.hom ≫ D.map u ≫ b.inv := by
    rw [hc, hmap]
    simp only [a, b, D, e, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      Functor.mapIso_hom, asIso_hom, Iso.app_hom, Iso.app_inv, Category.assoc]
  have hm : Mono (cokernel.map ((goodTruncationArrow A).obj P).hom ((goodTruncationArrow A).obj L).hom ((goodTruncationArrow A).map g).left
      ((goodTruncationArrow A).map g).right ((goodTruncationArrow A).map g).w) := by
    rw [hc']
    exact mono_comp' inferInstance (mono_comp' h1 inferInstance)
  exact ⟨hi, hm, a, b, hc'⟩

/-- A criterion on a square of arrows, uniform in all restrictions of an object,
with the cokernel map expressed in different coordinates. -/
theorem quotient_image_restrictions
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    (hi : IsIso (kernel.map d.hom e.hom sq.left sq.right sq.w.symm))
    (hm : Mono (cokernel.map d.hom e.hom sq.left sq.right sq.w))
    {M N : Sheaf J AddCommGrpCat.{w}} (f : M ⟶ N)
    (a : cokernel d.hom ≅ M) (b : cokernel e.hom ≅ N)
    (hc : cokernel.map d.hom e.hom sq.left sq.right sq.w = a.hom ≫ f ≫ b.inv)
    (U : C) (y : sliceQuotientObjects J e.left e.right e.hom U) :
    ∃ z : N.obj.obj (op U), ∀ (V : C) (r : V ⟶ U),
      (QuotientObject.slicePushforward sq.left sq.right sq.w.symm V).essImage
        (QuotientObject.pullback J e.left e.right e.hom r y) ↔
      ∃ c, f.hom.app (op V) c = N.obj.map r.op z := by
  refine ⟨b.hom.hom.app (op U) (quotientObjectClass U y), ?_⟩
  intro V r
  rw [quotient_image_iff_class sq.left sq.right sq.w.symm hi hm,
    sections_image_conjugate _ f a b hc, quotientObjectClass_pullback,
    NatTrans.naturality_apply b.hom.hom r.op]

theorem derivedPicardMap_image_numerator
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasDerivedCategory.{wA} (Sheaf J AddCommGrpCat.{w})]
    (H : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ → PicardStackDiagram Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (G : PicardStackDiagram.LocalizedMaps H h
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hG : IsDerivedPicardAssignment J
      (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) H h (@G) (@chain))
    {K L : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ}
    (u : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L)
    {P : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ} (s : P ⟶ K)
    (hs : IsIso (DerivedCategory.Q.map s)) (g : P ⟶ L)
    (hfac : DerivedCategory.Q.map s ≫ u = DerivedCategory.Q.map g)
    (X : LocallyDiscrete Cᵒᵖ) :
    ((G u).toStrongTrans.app X).toFunctor.essImage =
      ((chain g).toStrongTrans.app X).toFunctor.essImage := by
  obtain ⟨-, -, -, -, heqv, hroof⟩ := hG.2.2
  obtain ⟨i, hi1, hi2⟩ := heqv s hs
  have hmod := hroof s g u hs hfac i hi2 hi1
  have hiX := (show PicardStackDiagram.IsEquivalence i from
    ⟨chain s, hi2, hi1⟩).app_isEquivalence X
  obtain ⟨m, hm, -⟩ := hmod
  have := hm X
  have iso := Cat.Hom.toNatIso (asIso (m.app X))
  rw [PicardStackMorphism.comp_toStrongTrans_app] at iso
  rw [Cat.Hom.comp_toFunctor] at iso
  exact (Functor.essImage_eq_of_natIso iso).trans Functor.essImage_comp_of_essSurj


theorem picard_image_restrictions_of_square
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{w})} (sq : d ⟶ e)
    (hi : IsIso (kernel.map d.hom e.hom sq.left sq.right sq.w.symm))
    (hm : Mono (cokernel.map d.hom e.hom sq.left sq.right sq.w))
    {M N : Sheaf J AddCommGrpCat.{w}} (f : M ⟶ N)
    (a : cokernel d.hom ≅ M) (b : cokernel e.hom ≅ N)
    (hc : cokernel.map d.hom e.hom sq.left sq.right sq.w = a.hom ≫ f ≫ b.inv)

    {P Q : Σ D : PicardStackDiagram Cᵒᵖ, D.Transition}
    (hp : P = ⟨PicardStackDiagram.ofArrow J d, quotientPicardRestriction J d⟩)
    (hq : Q = ⟨PicardStackDiagram.ofArrow J e, quotientPicardRestriction J e⟩)
    (l : P.1.Hom Q.1 P.2 Q.2)
    (l' : (PicardStackDiagram.ofArrow J d).Hom (PicardStackDiagram.ofArrow J e)
      (quotientPicardRestriction J d) (quotientPicardRestriction J e))
    (hl' : IsAdditiveQuotientPushforward J sq l') (hl : HEq l l')
    (U : C) (y : Q.1.diagram.obj ⟨op U⟩) :
    ∃ z : N.obj.obj (op U), ∀ (V : C) (r : V ⟶ U),
      (l.toStrongTrans.app ⟨op V⟩).toFunctor.essImage
        ((Q.1.diagram.map r.op.toLoc).toFunctor.obj y) ↔
      ∃ c, f.hom.app (op V) c = N.obj.map r.op z := by
  subst P Q
  have hl2 : l = l' := eq_of_heq hl
  subst l
  obtain ⟨z, hz⟩ := quotient_image_restrictions sq hi hm f a b hc U y
  refine ⟨z, fun V r => ?_⟩
  have he := hl'.app_eq V
  exact (iff_of_eq (congrArg (fun F => F.essImage
    (QuotientObject.pullback J e.left e.right e.hom r y)) he)).trans (hz V r)

/-- Changing the source of a Picard map while preserving the essential
image on each fibre preserves detection by a single section. -/
theorem transfer_image_class
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {P Q R : PicardStackDiagram Cᵒᵖ}
    {p : P.Transition} {q : Q.Transition} {r : R.Transition}
    (f : P.Hom R p r) (g : Q.Hom R q r)
    (he : ∀ X, (f.toStrongTrans.app X).toFunctor.essImage =
      (g.toStrongTrans.app X).toFunctor.essImage)
    {M N : Sheaf J AddCommGrpCat.{w}} (d : M ⟶ N)
    (U : C) (y : R.diagram.obj ⟨op U⟩)
    (hg : ∃ z : N.obj.obj (op U), ∀ (V : C) (t : V ⟶ U),
      (g.toStrongTrans.app ⟨op V⟩).toFunctor.essImage
        ((R.diagram.map t.op.toLoc).toFunctor.obj y) ↔
      ∃ c, d.hom.app (op V) c = N.obj.map t.op z) :
    ∃ z : N.obj.obj (op U), ∀ (V : C) (t : V ⟶ U),
      (f.toStrongTrans.app ⟨op V⟩).toFunctor.essImage
        ((R.diagram.map t.op.toLoc).toFunctor.obj y) ↔
      ∃ c, d.hom.app (op V) c = N.obj.map t.op z := by
  obtain ⟨z, hz⟩ := hg
  refine ⟨z, fun V t => ?_⟩
  rw [he]
  exact hz V t

theorem assigned_chain_image_class
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {X Y : Type*} [Category* X] [Category* Y]
    {T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w})} {Q : X ⥤ Y}
    {H : X → PicardStackDiagram Cᵒᵖ} {h : ∀ K, (H K).Transition}
    {G : PicardStackDiagram.LocalizedMaps H h Q.obj}
    {chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)}
    (hG : IsDerivedPicardAssignment J T Q H h (@G) (@chain))
    {P L : X} (g : P ⟶ L)
    {M N : Sheaf J AddCommGrpCat.{w}} (d : M ⟶ N)
    (ht : IsIso (kernel.map (T.obj P).hom (T.obj L).hom (T.map g).left
      (T.map g).right (T.map g).w.symm) ∧
      Mono (cokernel.map (T.obj P).hom (T.obj L).hom (T.map g).left
      (T.map g).right (T.map g).w) ∧
      ∃ (a : cokernel (T.obj P).hom ≅ M) (b : cokernel (T.obj L).hom ≅ N),
        cokernel.map (T.obj P).hom (T.obj L).hom (T.map g).left
          (T.map g).right (T.map g).w = a.hom ≫ d ≫ b.inv)
    (U : C) (y : (H L).diagram.obj ⟨op U⟩) :
    ∃ z : N.obj.obj (op U), ∀ (V : C) (r : V ⟶ U),
      ((chain g).toStrongTrans.app ⟨op V⟩).toFunctor.essImage
        (((H L).diagram.map r.op.toLoc).toFunctor.obj y) ↔
      ∃ c, d.hom.app (op V) c = N.obj.map r.op z := by
  obtain ⟨g', hg', hheq⟩ := hG.2.1 g
  obtain ⟨hi, hm, a, b, hc⟩ := ht
  exact picard_image_restrictions_of_square (J := J)
    (d := T.obj P) (e := T.obj L) (T.map g) hi hm d a b hc
    (P := ⟨H P, h P⟩) (Q := ⟨H L, h L⟩)
    (hG.1 P) (hG.1 L) (chain g) g' hg' hheq U y

set_option backward.isDefEq.respectTransparency false in
/-- A single identification of the target cokernel with derived H¹ detects the
essential image over every object of the site. -/
theorem derivedPicardMap_image_class
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasDerivedCategory.{wA} (Sheaf J AddCommGrpCat.{w})]
    (H : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ → PicardStackDiagram Cᵒᵖ)
    (h : ∀ K, (H K).Transition)
    (G : PicardStackDiagram.LocalizedMaps H h
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).obj)
    (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L))
    (hG : IsDerivedPicardAssignment J
      (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
      (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})) H h (@G) (@chain))
    {K L : CochainComplex (Sheaf J AddCommGrpCat.{w}) ℤ}
    (u : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L)
    (h0 : IsIso ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 0).map u))
    (h1 : Mono ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map u)) :
    let D := DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1
    ∀ (U : C) (y : (H L).diagram.obj ⟨op U⟩),
      ∃ z : (D.obj (DerivedCategory.Q.obj L)).obj.obj (op U),
        ∀ (V : C) (r : V ⟶ U),
          ((G u).toStrongTrans.app ⟨op V⟩).toFunctor.essImage
            (((H L).diagram.map r.op.toLoc).toFunctor.obj y) ↔
          ∃ c, (D.map u).hom.app (op V) c =
            (D.obj (DerivedCategory.Q.obj L)).obj.map r.op z := by
  let T := transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
    (@Preadditive.preadditiveHasZeroMorphisms _ _
      (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)
  intro D U y
  obtain ⟨P, s, hs, g, hu⟩ := DerivedCategory.right_fac u
  have hfac : DerivedCategory.Q.map s ≫ u = DerivedCategory.Q.map g := by
    rw [hu]
    exact IsIso.hom_inv_id_assoc _ _
  have he := derivedPicardMap_image_numerator J H h (@G) (@chain) hG u s hs g hfac
  have ht := truncation_right_fraction (A := Sheaf J AddCommGrpCat.{w})
    (P := P) (K := K) (L := L) s hs g u hfac h0 h1
  have hres := assigned_chain_image_class (T := T) (Q := DerivedCategory.Q)
    (H := H) (h := h) (G := @G) (chain := @chain) hG g (D.map u) ht U y
  exact transfer_image_class (P := H K) (Q := H P) (R := H L)
    (p := h K) (q := h P) (r := h L) (G u) (chain g) he (D.map u) U y hres

end HodgeAtoms.Stack
