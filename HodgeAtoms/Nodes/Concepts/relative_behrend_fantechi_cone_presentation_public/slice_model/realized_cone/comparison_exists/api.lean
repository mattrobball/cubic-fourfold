module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_of_derived_complex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.additive_quotient_pushforward_equivalence_quasiIso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.additive_quotient_pushforward_equivalence_arrowIso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.additive_quotient_pushforward_equivalence_composite
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.picardStackMorphism_comp_left_inverse_isIsomorphic
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.comparison_exists.arrowIso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.comparison_exists.roof
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_equivalence_of_kernel_cokernel_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.slice_chain_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_chain_pasting
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false

universe u v w t

set_option quotPrecheck false in
local notation "twoTerm(" J ", " d ")" =>
  (letI : HasZeroMorphisms (Sheaf J AddCommGrpCat) := @Preadditive.preadditiveHasZeroMorphisms _ _
     (inferInstance : Abelian (Sheaf J AddCommGrpCat)).toPreadditive
   HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d (by decide))

/-- If the composite of the chosen additive quotient pushforward along `l` with an additive
morphism `f` is isomorphic to the chosen additive quotient pushforward along `r`, then the roof
commutation condition holds for `l`, `r` and `f`. -/
theorem quotientRoofCommutes_of_isIsomorphic
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {W D E : Arrow (Sheaf J AddCommGrpCat.{w})} (l : W ⟶ D) (r : W ⟶ E)
    (f : (PicardStackDiagram.ofArrow J D).Hom (PicardStackDiagram.ofArrow J E)
      (quotientPicardRestriction J D) (quotientPicardRestriction J E))
    (h : ((additiveQuotientPushforward J l).comp f).IsIsomorphic
      (additiveQuotientPushforward J r)) :
    quotientRoofCommutes J l r f := by
  unfold quotientRoofCommutes
  have hleft : (existsAdditiveQuotientPushforward J l).choose =
      additiveQuotientPushforward J l :=
    additiveQuotientPushforward_unique J
      (Exists.choose_spec (existsAdditiveQuotientPushforward J l))
      (additiveQuotientPushforward_spec J l)
  have hright : (existsAdditiveQuotientPushforward J r).choose =
      additiveQuotientPushforward J r :=
    additiveQuotientPushforward_unique J
      (Exists.choose_spec (existsAdditiveQuotientPushforward J r))
      (additiveQuotientPushforward_spec J r)
  dsimp only
  rw [hleft, hright]
  obtain ⟨Γ, hΓ, -⟩ := h
  exact ⟨Γ, hΓ⟩

/-- Let `T : S ⟶ Q` be a strong transformation of pseudofunctors whose components are all
equivalences, and let `h : Q = Q'`. Then the cast of `T`'s equivalence along `h` is an
equivalence to `Q'` with forward part heterogeneously equal to `T`. -/
theorem exists_comparison_of_equivalence
    {C : Type u} [Category.{v} C]
    {S Q Q' : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (h : Q = Q') (T : S ⟶ Q) [∀ a, (T.app a).toFunctor.IsEquivalence] :
    ∃ comparison : Bicategory.Equivalence S Q', HEq T comparison.hom := by
  let e : Bicategory.Equivalence S Q := T.equivalenceOfIsEquivalence
  have hCompHom : e.hom = T :=
    CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom (η := T)
  refine ⟨h ▸ e, ?_⟩
  exact heq_hom_cast_equivalence h e hCompHom

/-- The quotient stack of the transported good truncation arrow of a chosen representative of
a derived object is the Picard stack of that object. -/
theorem transportedGoodTruncationArrow_obj_eq_picardStackOfDerivedComplex
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    (P : DerivedCategory (Sheaf J AddCommGrpCat.{w})) :
    abelianQuotientStack J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
        ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage P)).left
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
        ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage P)).right
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
        ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage P)).hom =
      picardStackOfDerivedComplex J P := by
  let Ab := Sheaf J AddCommGrpCat.{w}
  let Q := DerivedCategory.Q (C := Ab)
  let z0 : HasZeroMorphisms Ab :=
    ObjectProperty.instHasZeroMorphismsFullSubcategory (Presheaf.IsSheaf J)
  let z : HasZeroMorphisms Ab :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian Ab).toPreadditive
  let tr := @transportedGoodTruncationArrow Ab _ z z0 _ _
  have goodCast : ∀ (z' z0' : HasZeroMorphisms Ab)
      (X : @HomologicalComplex ℤ Ab _ z' (ComplexShape.up ℤ))
      (e : @HomologicalComplex ℤ Ab _ z' (ComplexShape.up ℤ) =
        @HomologicalComplex ℤ Ab _ z0' (ComplexShape.up ℤ)),
      (goodTruncationArrow Ab).obj (cast e X) =
        (@transportedGoodTruncationArrow Ab _ z' z0' _ _).obj X := by
    intro z' z0' X e
    obtain rfl : z' = z0' := Subsingleton.elim _ _
    rfl
  unfold picardStackOfDerivedComplex picardStackOfComplex
  have h := goodCast z z0 (Q.objPreimage P) (by congr 1 <;> exact Subsingleton.elim _ _)
  dsimp only
  rw [h]

/-- There is a roof of `m` through a complex `W` with quasi-isomorphic arrows to the source
and target of `m`. -/
theorem exists_right_fac_quasiIso_data
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A D : Sheaf J AddCommGrpCat.{w}} (δ : A ⟶ D)
    (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    (i : DerivedCategory.Q.obj twoTerm(J, δ) ≅ P) :
    ∃ (W : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _)
      (lW : W ⟶ twoTerm(J, δ))
      (hlIso : IsIso ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).map lW))
      (rW : W ⟶ (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage P)
      (hL : (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).map lW ≫
        (i.hom ≫ ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objObjPreimageIso P).inv) =
        (DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).map rW),
      QuasiIso lW ∧ QuasiIso rW := by
  let Ab := Sheaf J AddCommGrpCat.{w}
  let Q := DerivedCategory.Q (C := Ab)
  let z : HasZeroMorphisms Ab :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian Ab).toPreadditive
  let m := i.hom ≫ (Q.objObjPreimageIso P).inv
  obtain ⟨W, lW, hlIso, rW, hr⟩ := DerivedCategory.right_fac m
  have hmIso : IsIso m := by
    dsimp [m]
    infer_instance
  have hL : Q.map lW ≫ m = Q.map rW := by
    haveI : IsIso (Q.map lW) := hlIso
    rw [hr, IsIso.hom_inv_id_assoc]
  have hrIso : IsIso (Q.map rW) := by
    haveI : IsIso (Q.map lW) := hlIso
    haveI : IsIso m := hmIso
    rw [← hL]
    infer_instance
  have hlq : QuasiIso lW :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso Ab lW).mp hlIso
  have hrq : QuasiIso rW :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso Ab rW).mp hrIso
  exact ⟨W, lW, hlIso, rW, hL, hlq, hrq⟩

/-- An explicit constructor for the two-term derived Picard comparison predicate. -/
theorem isTwoTermDerivedPicardComparison_mk
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A D : Sheaf J AddCommGrpCat.{w}} (δ : A ⟶ D)
    (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    (i : DerivedCategory.Q.obj twoTerm(J, δ) ≅ P)
    (comparison : Bicategory.Equivalence (abelianQuotientStack J A D δ)
      (picardStackOfDerivedComplex J P)) :
    let Ab := Sheaf J AddCommGrpCat.{w}
    let Q := DerivedCategory.Q (C := Ab)
    let K := twoTerm(J, δ)
    let K₀ := HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) δ (by decide)
    let tr := transportedGoodTruncationArrow (A := Ab)
      (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian Ab).toPreadditive)
    let m := i.hom ≫ (Q.objObjPreimageIso P).inv
    ∀ (W : @CochainComplex Ab _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian Ab).toPreadditive) ℤ _ _)
      (l : W ⟶ K) (r : W ⟶ Q.objPreimage P)
      (e : Arrow.mk δ ≅ tr.obj K),
      IsIso (Q.map l) → Q.map l ≫ m = Q.map r →
      HEq e.hom.left
        ((HomologicalComplex.doubleXIso₀ (i₀ := (0 : ℤ)) (i₁ := 1) δ (by decide) :
          K₀.X 0 ≅ A).inv ≫ cokernel.π (K₀.d (-1) 0)) →
      HEq e.inv.right
        (kernel.ι (K₀.d 1 2) ≫
          (HomologicalComplex.doubleXIso₁ (i₀ := (0 : ℤ)) (i₁ := 1) δ (by decide) (by decide) :
            K₀.X 1 ≅ D).hom) →
      (f : (PicardStackDiagram.ofArrow J (Arrow.mk δ)).Hom
        (PicardStackDiagram.ofArrow J (tr.obj (Q.objPreimage P)))
        (quotientPicardRestriction J (Arrow.mk δ))
        (quotientPicardRestriction J (tr.obj (Q.objPreimage P)))) →
      HEq f.toStrongTrans comparison.hom →
      quotientRoofCommutes J (tr.map l ≫ e.inv) (tr.map r) f →
      IsTwoTermDerivedPicardComparison J δ P i comparison.hom := by
  intro _Ab _Q _K _K₀ _tr _m W l r e hlIso hL heLeft heRight f hFHeq hRoof
  unfold IsTwoTermDerivedPicardComparison
  dsimp only
  with_reducible exact ⟨W, l, r, e, hlIso, hL, heLeft, heRight, f, hFHeq, hRoof⟩

/-- A two-term complex of abelian sheaves has a Picard comparison with every object of the
derived category isomorphic to it, and that comparison is an equivalence. -/
theorem exists_isTwoTermDerivedPicardComparison {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{w}] [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {A D : Sheaf J AddCommGrpCat.{w}} (δ : A ⟶ D)
    (P : DerivedCategory (Sheaf J AddCommGrpCat.{w}))
    (i : DerivedCategory.Q.obj twoTerm(J, δ) ≅ P) :
    ∃ comparison : Bicategory.Equivalence (abelianQuotientStack J A D δ)
        (picardStackOfDerivedComplex J P),
      IsTwoTermDerivedPicardComparison J δ P i comparison.hom := by
  obtain ⟨W, lW, hlIso, rW, hL, hlq, hrq⟩ :=
    exists_right_fac_quasiIso_data J δ P i

  obtain ⟨e, heLeft, heRight⟩ :=
    exists_arrowIso_transportedGoodTruncationArrow_double J δ
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)
      (inferInstance : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}))

  let Wq : MorphismProperty (@CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _) := by
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive
    exact HomologicalComplex.quasiIso (Sheaf J AddCommGrpCat.{w}) (ComplexShape.up ℤ)
  have hWl : Wq lW := by
    dsimp only [Wq]
    exact hlq
  have hWr : Wq rW := by
    dsimp only [Wq]
    exact hrq
  have hEqRmap := additiveQuotientPushforward_isEquivalence_of_quasiIso J
    (hA := inferInstance)
    (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive))
    Wq (by with_reducible rfl) rfl rW hWr
  let hComp := by
    with_reducible exact ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).map lW ≫ e.inv)
  have hEqLf := by
    with_reducible exact additiveQuotientPushforward_isEquivalence_of_quasiIso_transport J (hA := inferInstance) (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)) Wq (by with_reducible rfl) rfl lW hWl e
  obtain ⟨f, hEqF, hRaw⟩ :=
    exists_roof_pushforward_comparison J hComp
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _
            (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).map rW)
      hEqLf hEqRmap
  have hRoof : quotientRoofCommutes J hComp
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
          (@Preadditive.preadditiveHasZeroMorphisms _ _
            (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).map rW) f :=
    quotientRoofCommutes_of_isIsomorphic J _ _ f hRaw

  have hTarget := transportedGoodTruncationArrow_obj_eq_picardStackOfDerivedComplex J P

  letI : ∀ a, (f.toStrongTrans.app a).toFunctor.IsEquivalence := fun a =>
    PicardStackDiagram.IsEquivalence.app_isEquivalence hEqF a
  have hComparison := by
    exact exists_comparison_of_equivalence (C := C) (S := abelianQuotientStack J A D δ) (Q := abelianQuotientStack J ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage P)).left ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage P)).right ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).objPreimage P)).hom) (Q' := picardStackOfDerivedComplex J P) hTarget f.toStrongTrans
  obtain ⟨comparison, hFHeq⟩ := hComparison

  refine ⟨comparison, ?_⟩
  with_reducible exact isTwoTermDerivedPicardComparison_mk J δ P i comparison W lW rW e hlIso hL heLeft heRight f hFHeq hRoof

end HodgeAtoms.Stack
