module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_extension_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_assignment
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_picard_extension_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.multiplicative_scalar_restriction_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.truncation_iso_picard_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_chain_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_picard_pushforward_functor_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_fibrewise_helpers

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/-- The composite of the additive quotient pushforwards along an arrow
isomorphism and its inverse is isomorphic to the identity. -/
private theorem pushforward_comp_inv_isIsomorphic {C : Type*} [Category* C]
    (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]
    {d e : Arrow (Sheaf J AddCommGrpCat.{1})} (φ : d ≅ e) :
    ((additiveQuotientPushforward J φ.hom).comp
      (additiveQuotientPushforward J φ.inv)).IsIsomorphic PicardStackMorphism.id := by
  obtain ⟨push_id, push_comp⟩ := quotientPicardPushforward_functorLaws J
    (additiveQuotientPushforward J)
    (additiveQuotientPushforward_spec J)
  have h := (push_comp φ.hom φ.inv).symm
  rw [φ.hom_inv_id] at h
  exact h.trans (push_id _)

private theorem compId_isIsomorphic {B : Type*} [Category* B]
    {P Q : PicardStackDiagram B} {hP : P.Transition} {hQ : Q.Transition}
    (a : P.Hom Q hP hQ) :
    (PicardStackMorphism.comp a (PicardStackMorphism.id : Q.Hom Q hQ hQ)).IsIsomorphic a := by
  refine ⟨Pseudofunctor.StrongTrans.Hom.as
    (Pseudofunctor.StrongTrans.rightUnitor a.toStrongTrans).hom, fun X => ?_, fun X => ?_⟩
  · exact (inferInstance : IsIso (Bicategory.rightUnitor (a.toStrongTrans.app X)).hom)
  · letI := P.monoidal X; letI := Q.monoidal X; letI := P.symmetric X; letI := Q.symmetric X
    letI := a.braided X
    exact (inferInstance : NatTrans.IsMonoidal (a.toStrongTrans.app X).toFunctor.rightUnitor.hom)

private theorem nonempty_iso_of_isIsomorphic {B : Type*} [Category* B]
    {P Q : PicardStackDiagram B} {hP : P.Transition} {hQ : Q.Transition}
    {a b : P.Hom Q hP hQ} (h : a.IsIsomorphic b) :
    Nonempty ((show P.diagram ⟶ Q.diagram from a.toStrongTrans) ≅ b.toStrongTrans) := by
  obtain ⟨e, hi, -⟩ := h
  exact ⟨Pseudofunctor.StrongTrans.isoMk (fun a => @asIso _ _ _ _ (e.app a) (hi a))
    (fun φ => e.naturality φ)⟩

private theorem tie_of_diagram_eq {T : Type*} [Category* T]
    {P0 P1 P2 P2' P3 : Pseudofunctor (LocallyDiscrete Tᵒᵖ) Cat} (h2 : P2 = P2')
    (c : P0 ⟶ P1) (d : P1 ⟶ P2) (e : P2 ⟶ P3) (cmp : P0 ⟶ P3)
    (σ : Nonempty ((c ≫ d) ≫ e ≅ cmp))
    (he : ∀ z : T, (e.app ⟨op z⟩).toFunctor.IsEquivalence) :
    ∃ (d' : P1 ⟶ P2') (u : P2' ⟶ P3), HEq d' d ∧
      (∀ z : T, (u.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map (c ≫ d') ⋙
        Pseudofunctor.CoGrothendieck.map u ≅ Pseudofunctor.CoGrothendieck.map cmp) := by
  subst h2
  obtain ⟨σ⟩ := σ
  refine ⟨d, e, HEq.rfl, he, ⟨(Pseudofunctor.CoGrothendieck.mapCompIso (c ≫ d) e).symm ≪≫
    NatIso.ofComponents (fun a => totalModificationComponent σ a) ?_⟩⟩
  intro X Y f
  exact totalModificationComponent_naturality σ f

/-- G0 -/
private theorem transportedGoodTruncationArrow_cast {A : Type*} [Category* A]
    (z z' : HasZeroMorphisms A)
    [hK' : @HasKernels A _ z'] [hC' : @HasCokernels A _ z']
    (h : @HomologicalComplex ℤ A _ z (ComplexShape.up ℤ) =
      @HomologicalComplex ℤ A _ z' (ComplexShape.up ℤ))
    (K0 : @HomologicalComplex ℤ A _ z (ComplexShape.up ℤ)) :
    (@transportedGoodTruncationArrow A _ z z' hK' hC').obj K0 =
      (@goodTruncationArrow A _ z' hK' hC').obj (cast h K0) := by
  obtain rfl : z = z' := Subsingleton.elim z z'
  rfl

/-- G1 -/
private theorem derivedDiagram_eq_gen {C0 : Type 1} [Category.{1} C0]
    {J : GrothendieckTopology C0}
    [HasSheafify J AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective J AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})]
    (A' : DerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})) :
    ((derivedPicardDiagram J)
      ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{1})).objPreimage A')).diagram =
      picardStackOfDerivedComplex J A' := by
  exact congrArg (fun a : Arrow (Sheaf J AddCommGrpCat.{1}) =>
    abelianQuotientStack J a.left a.right a.hom) (transportedGoodTruncationArrow_cast _ _ _ _)

/-- G3: pure diagram algebra -/
private theorem composite_gen {B : Type*} [Category* B]
    {H Q0 K1 K2 : PicardStackDiagram B} {hH : H.Transition} {hQ : Q0.Transition}
    {h1 : K1.Transition} {h2 : K2.Transition}
    (η : H.Hom Q0 hH hQ) (p : Q0.Hom K1 hQ h1) (q : K1.Hom Q0 h1 hQ)
    (a : K1.Hom K2 h1 h2) (hη : PicardStackDiagram.IsEquivalence η)
    (hp : PicardStackDiagram.IsEquivalence p) (hq : PicardStackDiagram.IsEquivalence q)
    (hpq : (p.comp q).IsIsomorphic PicardStackMorphism.id)
    (ha : PicardStackDiagram.IsEquivalence a) :
    ∃ (c : H.Hom K1 hH h1) (e : K2.Hom Q0 h2 hQ),
      PicardStackDiagram.IsEquivalence c ∧ PicardStackDiagram.IsEquivalence e ∧
      ((c.comp a).comp e).IsIsomorphic η ∧ HEq c (η.comp p) := by
  obtain ⟨b, hab, hba⟩ := ha
  refine ⟨η.comp p, b.comp q, picardStackDiagram_comp_isEquivalence hη hp,
    picardStackDiagram_comp_isEquivalence ⟨a, hba, hab⟩ hq, ?_, HEq.rfl⟩
  have h1 : (a.comp (b.comp q)).IsIsomorphic q :=
    (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _).symm.trans <|
      (PicardStackMorphism.IsIsomorphic.comp hab
        (PicardStackMorphism.IsIsomorphic.refl _)).trans
        (PicardStackMorphism.id_comp_isIsomorphic _)
  exact (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _).trans <|
    (PicardStackMorphism.comp_assoc_isIsomorphic _ _ _).trans <|
    (PicardStackMorphism.IsIsomorphic.comp (PicardStackMorphism.IsIsomorphic.refl _)
      ((PicardStackMorphism.IsIsomorphic.comp
        (PicardStackMorphism.IsIsomorphic.refl _) h1).trans hpq)).trans
      (compId_isIsomorphic _)

/-- The abstract tie with the truncation comparison made explicit: the
equivalence `c` is `η` composed with the quotient pushforward along the
isomorphism `φ`, and the same pushforward is returned as `g`. -/
private theorem tieFinal_gen {C0 : Type 1} [Category.{1} C0] {J : GrothendieckTopology C0}
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    {D' K1 K2 : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition} {h1 : K1.Transition}
    {h2 : K2.Transition}
    {t e : Arrow (Sheaf J AddCommGrpCat.{1})} (φ : t ≅ e)
    {η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t)}
    (hη : PicardStackDiagram.IsEquivalence η)
    {a : K1.Hom K2 h1 h2} (ha : PicardStackDiagram.IsEquivalence a)
    {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat} (hP : K2.diagram = P')
    (hs : (⟨K1, h1⟩ : Σ P : PicardStackDiagram C0ᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J e, quotientPicardRestriction J e⟩) :
    ∃ (c : D'.Hom K1 hD' h1) (d : K1.diagram ⟶ P')
      (u : P' ⟶ (PicardStackDiagram.ofArrow J t).diagram)
      (sq : t ⟶ e)
      (g : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J e)
        (quotientPicardRestriction J t) (quotientPicardRestriction J e))
      (hvar : D'.Hom K1 hD' h1),
      (∀ z : C0, (u.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
      PicardStackDiagram.IsEquivalence c ∧ HEq d a.toStrongTrans ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map (c.toStrongTrans ≫ d) ⋙
          Pseudofunctor.CoGrothendieck.map u ≅
        Pseudofunctor.CoGrothendieck.map η.toStrongTrans) ∧
      HEq sq φ.hom ∧ IsAdditiveQuotientPushforward J sq g ∧
      HEq hvar (η.comp g) ∧ c.IsIsomorphic hvar := by
  cases hs
  obtain ⟨c, e2, hc, he, hce, hceq⟩ := composite_gen η
    (additiveQuotientPushforward J φ.hom) (additiveQuotientPushforward J φ.inv) a hη
    (additiveQuotientPushforward_iso_isEquivalence J φ)
    (additiveQuotientPushforward_iso_isEquivalence J φ.symm)
    (pushforward_comp_inv_isIsomorphic J φ) ha
  obtain ⟨_, -, -, hfib⟩ := diagramEquivalence_fibrewise he
  obtain ⟨d, u, hd, hu, hfin⟩ := tie_of_diagram_eq hP
    c.toStrongTrans a.toStrongTrans e2.toStrongTrans η.toStrongTrans
    (nonempty_iso_of_isIsomorphic hce) (fun z => (hfib ⟨op z⟩).1)
  exact ⟨c, d, u, φ.hom, additiveQuotientPushforward J φ.hom, c, hu, hc, hd, hfin, HEq.rfl,
    additiveQuotientPushforward_spec J φ.hom, hceq, PicardStackMorphism.IsIsomorphic.refl c⟩

/-- The truncation comparison with every zero-morphism structure its own variable. -/
private theorem truncComparison_exists {A B : Type*} [Category* A] [Category* B]
    {zT zM zA' : HasZeroMorphisms A} {zB zC zB' zB'' : HasZeroMorphisms B}
    [@HasKernels A _ zT] [@HasCokernels A _ zT] [@HasKernels A _ zA'] [@HasCokernels A _ zA']
    [@HasKernels B _ zB'] [@HasCokernels B _ zB']
    [@HasKernels B _ zB''] [@HasCokernels B _ zB'']
    {W : A ⥤ B}
    [@Functor.PreservesZeroMorphisms _ _ _ _ zM zB W]
    [@Functor.PreservesZeroMorphisms _ _ _ _ zA' zB' W]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    {K1 : @CochainComplex A _ zT ℤ _ _} {K : @CochainComplex A _ zM ℤ _ _}
    {K' : @CochainComplex A _ zA' ℤ _ _} {R : @CochainComplex B _ zC ℤ _ _}
    (h1 : HEq K1 K') (h2 : HEq K K')
    (h3 : HEq R ((@Functor.mapHomologicalComplex _ _ _ _ _ zM zB W _ (ComplexShape.up ℤ)).obj K)) :
    ∃ φ : W.mapArrow.obj ((@goodTruncationArrow A _ zT _ _).obj K1) ≅
      (@transportedGoodTruncationArrow B _ zC zB'' _ _).obj R,
      HEq φ.hom (@goodTruncationArrowMapIso A B _ _ zA' zB' _ _ _ _ W _ _ _ K').hom := by
  obtain rfl : zT = zA' := Subsingleton.elim _ _
  obtain rfl : zM = zT := Subsingleton.elim _ _
  obtain rfl : zB = zC := Subsingleton.elim _ _
  obtain rfl : zB = zB' := Subsingleton.elim _ _
  obtain rfl : zB = zB'' := Subsingleton.elim _ _
  obtain rfl := eq_of_heq h1
  obtain rfl := eq_of_heq h2
  obtain rfl := eq_of_heq h3
  exact ⟨goodTruncationArrowMapIso W _, HEq.rfl⟩

universe vd in
/-- The comparison clause over variables. -/
def TieClause {C0 : Type 1} [Category.{1} C0] (J : GrothendieckTopology C0)
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    {X : Type*} {D : Type*} [Category.{vd} D] {Q : X → D}
    {H : X → PicardStackDiagram C0ᵒᵖ} {h : ∀ K, (H K).Transition}
    (T : X → Arrow (Sheaf J AddCommGrpCat.{1}))
    (G : PicardStackDiagram.LocalizedMaps H h Q)
    (K L : X) {A' : D} (e : Q L ≅ A')
    {γ : Type vd} (j1 : γ) {μ : Type 1} (m : μ)
    {t : Arrow (Sheaf J AddCommGrpCat.{1})}
    {D' : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition}
    (η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t))
    {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat}
    (w : P' ⟶ abelianQuotientStack J t.left t.right t.hom) : Prop :=
  ∃ (j : Q K ≅ A') (c : D'.Hom (H K) hD' (h K)) (d : (H K).diagram ⟶ P'),
    PicardStackDiagram.IsEquivalence c ∧
    HEq d (@G K L (j.hom ≫ e.inv)).toStrongTrans ∧
    HEq j j1 ∧
    Nonempty (Pseudofunctor.CoGrothendieck.map (c.toStrongTrans ≫ d) ⋙
        Pseudofunctor.CoGrothendieck.map w ≅
      Pseudofunctor.CoGrothendieck.map η.toStrongTrans) ∧
    ∃ (sq : t ⟶ T K)
      (g : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J (T K))
        (quotientPicardRestriction J _) (quotientPicardRestriction J _))
      (hh : D'.Hom (H K) hD' (h K)),
      HEq sq m ∧ IsAdditiveQuotientPushforward J sq g ∧ HEq hh (η.comp g) ∧
      c.IsIsomorphic hh

universe vd in
/-- Eliminate the sealed comparison clause into its witnesses. The definition is
sealed outside this module, so this is the unfolding API for it: downstream modules
cannot destructure `TieClause` itself, but they can destructure the existential
returned here. -/
theorem TieClause_witnesses {C0 : Type 1} [Category.{1} C0] (J : GrothendieckTopology C0)
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    {X : Type*} {D : Type*} [Category.{vd} D] {Q : X → D}
    {H : X → PicardStackDiagram C0ᵒᵖ} {h : ∀ K, (H K).Transition}
    (T : X → Arrow (Sheaf J AddCommGrpCat.{1}))
    (G : PicardStackDiagram.LocalizedMaps H h Q)
    (K L : X) {A' : D} (e : Q L ≅ A')
    {γ : Type vd} (j1 : γ) {μ : Type 1} (m : μ)
    {t : Arrow (Sheaf J AddCommGrpCat.{1})}
    {D' : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition}
    (η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t))
    {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat}
    (w : P' ⟶ abelianQuotientStack J t.left t.right t.hom)
    (ht : TieClause J T (@G) K L e j1 m η w) :
    ∃ (j : Q K ≅ A') (c : D'.Hom (H K) hD' (h K)) (d : (H K).diagram ⟶ P'),
      PicardStackDiagram.IsEquivalence c ∧
      HEq d (@G K L (j.hom ≫ e.inv)).toStrongTrans ∧
      HEq j j1 ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map (c.toStrongTrans ≫ d) ⋙
          Pseudofunctor.CoGrothendieck.map w ≅
        Pseudofunctor.CoGrothendieck.map η.toStrongTrans) ∧
      ∃ (sq : t ⟶ T K)
        (g : (PicardStackDiagram.ofArrow J t).Hom (PicardStackDiagram.ofArrow J (T K))
          (quotientPicardRestriction J _) (quotientPicardRestriction J _))
        (hh : D'.Hom (H K) hD' (h K)),
        HEq sq m ∧ IsAdditiveQuotientPushforward J sq g ∧ HEq hh (η.comp g) ∧
        c.IsIsomorphic hh := by
  obtain ⟨j, c, d, hc, hd, hj, hi, sq, g, hh, hs, hg, ha, hhc⟩ := ht
  exact ⟨j, c, d, hc, hd, hj, hi, sq, g, hh, hs, hg, ha, hhc⟩

universe vd in
private theorem tieClause_exists {C0 : Type 1} [Category.{1} C0] {J : GrothendieckTopology C0}
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    {X : Type*} {D : Type*} [Category.{vd} D] {Q : X → D}
    {H : X → PicardStackDiagram C0ᵒᵖ} {h : ∀ K, (H K).Transition}
    {T : X → Arrow (Sheaf J AddCommGrpCat.{1})}
    (hag : ∀ K, (⟨H K, h K⟩ : Σ P : PicardStackDiagram C0ᵒᵖ, P.Transition) =
      ⟨PicardStackDiagram.ofArrow J (T K), quotientPicardRestriction J (T K)⟩)
    {G : PicardStackDiagram.LocalizedMaps H h Q}
    (hG : ∀ {K L : X} (f : Q K ⟶ Q L), IsIso f → PicardStackDiagram.IsEquivalence (@G K L f))
    {K L : X} {A' : D} {e : Q L ≅ A'}
    {γ : Type vd} {j1 : γ} (hj : ∃ j : Q K ≅ A', HEq j j1)
    {μ : Type 1} {m : μ} {t : Arrow (Sheaf J AddCommGrpCat.{1})}
    (hφ : ∃ φ : t ≅ T K, HEq φ.hom m)
    {D' : PicardStackDiagram C0ᵒᵖ} {hD' : D'.Transition}
    {η : D'.Hom (PicardStackDiagram.ofArrow J t) hD' (quotientPicardRestriction J t)}
    (hη : PicardStackDiagram.IsEquivalence η)
    {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat} (hP : (H L).diagram = P') :
    ∃ u : P' ⟶ abelianQuotientStack J t.left t.right t.hom,
      (∀ z : C0, (u.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
      TieClause J T (@G) K L e j1 m η u := by
  obtain ⟨φ, hφ⟩ := hφ
  obtain ⟨j, hj⟩ := hj
  obtain ⟨c, d, u, sq, g, hh, hu, hc, hd, hfin, hsq, hpush, hhh, hch⟩ :=
    tieFinal_gen φ hη (hG (j.hom ≫ e.inv) inferInstance) hP (hag K)
  exact ⟨u, hu, j, c, d, hc, hd, hj, hfin, sq, g, hh, hsq.trans hφ, hpush, hhh, hch⟩

section Tie
set_option quotPrecheck false in
set_option hygiene false in
local notation "ModR" => SheafOfModules.{1} (ringCatSheaf O)
set_option quotPrecheck false in
set_option hygiene false in
local notation "AbS" => Sheaf J AddCommGrpCat.{1}
set_option quotPrecheck false in
set_option hygiene false in
local notation "Wf" => SheafOfModules.toSheaf (ringCatSheaf O)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qmod" => DerivedCategory.Q (C := ModR)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Qab" => DerivedCategory.Q (C := AbS)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Kr" => (Functor.objPreimage Qmod AD : CochainComplex ModR ℤ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "Aim" => (Functor.obj (Functor.mapDerivedCategory Wf) AD)
set_option quotPrecheck false in
set_option hygiene false in
local notation "KAb" => Functor.objPreimage Qab Aim
set_option quotPrecheck false in
set_option hygiene false in
local notation "pureS" => (multiplicativeScalarRestrictionSection (ringCatSheaf O).obj).toFunctor
set_option quotPrecheck false in
set_option hygiene false in
local notation "Hz" => derivedPicardDiagram J
set_option quotPrecheck false in
set_option hygiene false in
local notation "hz" => (fun K => (by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact @quotientPicardRestriction _ _ J _ _ _ : (derivedPicardDiagram J K).Transition))
set_option quotPrecheck false in
set_option hygiene false in
local notation "trA" => transportedGoodTruncationArrow (A := AbS)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian AbS).toPreadditive)
set_option quotPrecheck false in
set_option hygiene false in
local notation "trM" => (letI : HasZeroMorphisms ModR :=
          @Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian ModR).toPreadditive;
          goodTruncationArrow ModR)
set_option quotPrecheck false in
set_option hygiene false in
local notation "RK" => Functor.obj (letI : Functor.PreservesZeroMorphisms Wf := inferInstance
        Functor.mapHomologicalComplex Wf (ComplexShape.up ℤ)) Kr
set_option quotPrecheck false in
set_option hygiene false in
local notation "tM" => Functor.obj (Functor.mapArrow Wf) (Functor.obj trM Kr)

variable {C0 : Type 1} [Category.{1} C0]
    {J : GrothendieckTopology C0} (O : Sheaf J CommRingCat.{1})
    [GrothendieckTopology.HasSheafCompose J (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective J AddCommGrpCat.{1}]
    [∀ U : C0, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C0, (J.over U).WEqualsLocallyBijective (Type 1)]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O))]
    [HasDerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})]
    (AD : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf O)))

/-- The derived comparison clause on a general site, each term written once. -/
def DerivedTie {P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{1, 2}}
    (w : P' ⟶ abelianQuotientStack J (tM).left (tM).right (tM).hom) : Prop :=
  ∃ (G : PicardStackDiagram.LocalizedMaps Hz hz (Functor.obj Qab))
    (chain : ∀ {K L}, (K ⟶ L) → (Hz K).Hom (Hz L) (hz K) (hz L))
    (_ : IsDerivedPicardAssignment J trA Qab Hz hz (@G) (@chain))
    (E : ScalarPicardExtensionData trM Qmod),
    TieClause J (Functor.obj trA) (@G) RK KAb (Functor.objObjPreimageIso Qab Aim)
      (((Functor.mapDerivedCategoryFactors Wf).app Kr).symm ≪≫
          (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD))
      (goodTruncationArrowMapIso Wf Kr).hom (E.comparison Kr) w

theorem derivedTie_exists
    (P' : Pseudofunctor (LocallyDiscrete C0ᵒᵖ) Cat.{1, 2})
    (hP' : P' = picardStackOfDerivedComplex J Aim) :
    ∃ u : P' ⟶ abelianQuotientStack J (tM).left (tM).right (tM).hom,
      (∀ z : C0, (u.app ⟨op z⟩).toFunctor.IsEquivalence) ∧ DerivedTie O AD u := by
  obtain ⟨G, chain, hAssign⟩ := derivedPicard_assignment J
  obtain ⟨E⟩ := scalarPicard_extensionExists J (ringCatSheaf O)
  have hP := (derivedDiagram_eq_gen Aim).trans hP'.symm
  have key := tieClause_exists (J := J) (e := Functor.objObjPreimageIso Qab Aim)
    (j1 := ((Functor.mapDerivedCategoryFactors Wf).app Kr).symm ≪≫
          (Functor.mapDerivedCategory Wf).mapIso (Functor.objObjPreimageIso Qmod AD))
    (m := (goodTruncationArrowMapIso Wf Kr).hom) (K := RK)
    hAssign.1 hAssign.2.2.2.2.2.1 ⟨_, HEq.rfl⟩
    (truncComparison_exists HEq.rfl HEq.rfl HEq.rfl) (E.scalar Kr).isEquivalence hP
  obtain ⟨u, hu, hw⟩ := key
  exact ⟨u, hu, @G, @chain, hAssign, E, hw⟩

end Tie

end HodgeAtoms.Stack
