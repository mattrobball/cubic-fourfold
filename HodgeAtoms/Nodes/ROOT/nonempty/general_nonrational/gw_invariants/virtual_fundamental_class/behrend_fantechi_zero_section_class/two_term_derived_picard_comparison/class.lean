module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isGoodTruncationComparison.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward.choice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.slice_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow.double_cokernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.two_term_derived_picard_comparison.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.pushforward_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.app_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.additive_quotient_pushforward_equivalence_composite

/-!
# Classes under the comparison of a two-term presentation

The comparison of the quotient stack of a map `δ` with the Picard stack of an object isomorphic to
the two-term complex of `δ` sends the class of an object in the cokernel of `δ` to its image in the
homology in degree one.
-/

public section

set_option autoImplicit false

universe u v w t

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{w}]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- Let `f` complete the maps induced by `l : r ⟶ a` and `m : r ⟶ b` to a triangle, where the map
induced by `l` is an equivalence. If maps `γa` and `γb` from the cokernels of `a` and `b` agree on
the target of `r`, then the value of `f y` under `γb` is that of `y` under `γa`. -/
theorem quotientObjectValue_of_quotientRoof {r a b : Arrow (Sheaf J AddCommGrpCat.{w})}
    (l : r ⟶ a) (m : r ⟶ b)
    (f : (PicardStackDiagram.ofArrow J a).Hom (PicardStackDiagram.ofArrow J b)
      (quotientPicardRestriction J a) (quotientPicardRestriction J b))
    (hf : quotientRoofCommutes J l m f)
    (hl : PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J l))
    {H : Sheaf J AddCommGrpCat.{w}} (γa : cokernel a.hom ⟶ H) (γb : cokernel b.hom ⟶ H)
    (h : l.right ≫ cokernel.π a.hom ≫ γa = m.right ≫ cokernel.π b.hom ≫ γb) (U : C)
    (y : sliceQuotientObjects J a.left a.right a.hom U) :
    quotientObjectValue γb U (show sliceQuotientObjects J b.left b.right b.hom U from
      (f.toStrongTrans.app ⟨op U⟩).toFunctor.obj y) = quotientObjectValue γa U y := by
  obtain ⟨left, right, hls, hms, Γ, hΓ⟩ := hf.exists_pushforwards
  obtain rfl := additiveQuotientPushforward_unique J hls (additiveQuotientPushforward_spec J l)
  have hE : ((additiveQuotientPushforward J l).toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence :=
    PicardStackDiagram.IsEquivalence.app_isEquivalence hl ⟨op U⟩
  have hΓU := hΓ ⟨op U⟩
  let z := ((additiveQuotientPushforward J l).toStrongTrans.app ⟨op U⟩).toFunctor.objPreimage y
  have hz := ((additiveQuotientPushforward J l).toStrongTrans.app ⟨op U⟩).toFunctor.objObjPreimageIso y
  have j := (Cat.Hom.toNatIso (asIso (Γ.app ⟨op U⟩))).app z
  have hl₁ : ((additiveQuotientPushforward J l).toStrongTrans.app ⟨op U⟩).toFunctor =
      QuotientObject.slicePushforward l.left l.right l.w.symm U := hls.app_eq U
  have hm₁ : (right.toStrongTrans.app ⟨op U⟩).toFunctor =
      QuotientObject.slicePushforward m.left m.right m.w.symm U := hms.app_eq U
  have hl₂ := congrArg (fun G : _ ⥤ _ => (f.toStrongTrans.app ⟨op U⟩).toFunctor.obj (G.obj z)) hl₁
  have hl₃ := congrArg (fun G : _ ⥤ _ => G.obj z) hl₁
  have hm₂ := congrArg (fun G : _ ⥤ _ => G.obj z) hm₁
  obtain ⟨h₁, h₂⟩ := quotientObjectClass_of_roof l m U (f.toStrongTrans.app ⟨op U⟩).toFunctor z
    ⟨eqToIso hl₂.symm ≪≫ j ≪≫ eqToIso hm₂⟩ y ⟨eqToIso hl₃.symm ≪≫ hz⟩
  have h₃ : cokernel.map r.hom a.hom l.left l.right l.w.symm.symm ≫ γa =
      cokernel.map r.hom b.hom m.left m.right m.w.symm.symm ≫ γb := by
    apply (cancel_epi (cokernel.π r.hom)).1
    rw [cokernel.π_desc_assoc, cokernel.π_desc_assoc, Category.assoc, Category.assoc]
    exact h
  rw [quotientObjectValue_eq, quotientObjectValue_eq]
  refine (congrArg (γb.hom.app (op U)) h₂).trans (Eq.trans ?_
    (congrArg (γa.hom.app (op U)) h₁).symm)
  exact (ConcreteCategory.congr_hom (congrArg (fun t => t.hom.app (op U)) h₃)
    (quotientObjectClass U z)).symm

/-- As above for a map to a pseudofunctor equal to the quotient stack of `b` which corresponds to
`f`: the value of the image of `y` under `γb` is the value of `y` under `γa`. -/
theorem diagramValue_of_quotientRoof {r a b : Arrow (Sheaf J AddCommGrpCat.{w})}
    (l : r ⟶ a) (m : r ⟶ b)
    (f : (PicardStackDiagram.ofArrow J a).Hom (PicardStackDiagram.ofArrow J b)
      (quotientPicardRestriction J a) (quotientPicardRestriction J b))
    (hf : quotientRoofCommutes J l m f)
    (hl : PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J l))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (hP : Pic = (PicardStackDiagram.ofArrow J b).diagram)
    (c : (PicardStackDiagram.ofArrow J a).diagram ⟶ Pic) (hc : HEq f.toStrongTrans c)
    {H : Sheaf J AddCommGrpCat.{w}} (γa : cokernel a.hom ⟶ H) (γb : cokernel b.hom ⟶ H)
    (h : l.right ≫ cokernel.π a.hom ≫ γa = m.right ≫ cokernel.π b.hom ≫ γb) (U : C)
    (y : sliceQuotientObjects J a.left a.right a.hom U) :
    diagramValue hP γb U ((c.app ⟨op U⟩).toFunctor.obj y) = quotientObjectValue γa U y :=
  (diagramValue_of_heq hP γb c f.toStrongTrans hc U y).trans
    (quotientObjectValue_of_quotientRoof l m f hf hl γa γb h U y)

variable [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{w})]

set_option quotPrecheck false in
local notation "twoTerm(" J ", " d ")" =>
  (letI : HasZeroMorphisms (Sheaf J AddCommGrpCat) := @Preadditive.preadditiveHasZeroMorphisms _ _
     (inferInstance : Abelian (Sheaf J AddCommGrpCat)).toPreadditive
   HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d (by decide))

/-- For a map `l` of complexes which becomes invertible in the derived category and an identification
`e` of an arrow with the truncated arrow of its target, the additive pushforward along the composite
of the truncation of `l` with the inverse of `e` is an equivalence. -/
theorem additiveQuotientPushforward_isEquivalence_of_isIso
    {W K : @CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _}
    (l : W ⟶ K) (hl : IsIso ((DerivedCategory.Q (C := Sheaf J AddCommGrpCat.{w})).map l))
    {a : Arrow (Sheaf J AddCommGrpCat.{w})}
    (e : a ≅ (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj K) :
    PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).map l ≫ e.inv)) := by
  let Wq : MorphismProperty (@CochainComplex (Sheaf J AddCommGrpCat.{w}) _
      (@Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive) ℤ _ _) := by
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _
        (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive
    exact HomologicalComplex.quasiIso (Sheaf J AddCommGrpCat.{w}) (ComplexShape.up ℤ)
  have hq : Wq l := (DerivedCategory.isIso_Q_map_iff_quasiIso (Sheaf J AddCommGrpCat.{w}) l).mp hl
  with_reducible exact additiveQuotientPushforward_isEquivalence_of_quasiIso_transport J (hA := inferInstance) (transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w}) (@Preadditive.preadditiveHasZeroMorphisms _ _ (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)) Wq (by with_reducible rfl) rfl l hq e

/-- The roof behind the comparison of a two-term presentation with a derived Picard stack. The
Picard stack of `P` is the quotient stack of an arrow `b` with a map `γb` from its cokernel to the
homology of `P` in degree one which gives the classes of objects; the comparison completes a roof
whose leg to the presentation induces an equivalence of quotient stacks, and `γb` agrees at the top
of the roof with the map `γ` from the cokernel of `δ` which `i` induces. -/
theorem IsTwoTermDerivedPicardComparison.exists_class_roof {A D : Sheaf J AddCommGrpCat.{w}} {δ : A ⟶ D}
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})}
    {i : DerivedCategory.Q.obj twoTerm(J, δ) ≅ P}
    {comparison : abelianQuotientStack J A D δ ⟶ picardStackOfDerivedComplex J P}
    (h : IsTwoTermDerivedPicardComparison J δ P i comparison)
    (hP : picardStackOfDerivedComplex J P = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (γ : cokernel (Arrow.mk δ).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P)
    (hγ : cokernel.π (Arrow.mk δ).hom ≫ γ =
      (derivedCycleClass (A := Sheaf J AddCommGrpCat.{w}) _ (doubleInclusion (Arrow.mk δ))
        (doubleInclusion_d (Arrow.mk δ)) :
        D ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
          (DerivedCategory.Q.obj twoTerm(J, δ))) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map i.hom) :
    ∃ (r b : Arrow (Sheaf J AddCommGrpCat.{w})) (l : r ⟶ Arrow.mk δ) (m : r ⟶ b)
      (f : (PicardStackDiagram.ofArrow J (Arrow.mk δ)).Hom (PicardStackDiagram.ofArrow J b)
        (quotientPicardRestriction J _) (quotientPicardRestriction J _))
      (γb : cokernel b.hom ⟶
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P)
      (hb : picardStackOfDerivedComplex J P = (PicardStackDiagram.ofArrow J b).diagram),
      HEq f.toStrongTrans comparison ∧ quotientRoofCommutes J l m f ∧
      PicardStackDiagram.IsEquivalence (additiveQuotientPushforward J l) ∧
      l.right ≫ cokernel.π (Arrow.mk δ).hom ≫ γ = m.right ≫ cokernel.π b.hom ≫ γb ∧
      ∀ (U : C) (x : (picardStackOfDerivedComplex J P).obj ⟨op U⟩),
        derivedPicardStackClass P hP U x = diagramValue hb γb U x := by
  obtain ⟨W, l, r, e, f, hl, hlr, he, hf, hroof⟩ := h.exists_roof
  with_reducible
    have hc := truncationCokernelIso_double_roof (A := Sheaf J AddCommGrpCat.{w}) δ e he l r i
      (DerivedCategory.Q.objObjPreimageIso P) hlr γ hγ
    exact ⟨_, _, _, _, f, _, hP, hf, hroof,
      additiveQuotientPushforward_isEquivalence_of_isIso l hl e, hc,
      fun U x => derivedPicardStackClass_eq P hP U x⟩

/-- The comparison of the quotient stack of `δ` with the Picard stack of `P` along an isomorphism
`i` of the two-term complex of `δ` with `P` sends an object `y` to the image of its class under the
map `γ` from the cokernel of `δ` to the homology of `P` in degree one which `i` induces. -/
theorem IsTwoTermDerivedPicardComparison.class_eq {A D : Sheaf J AddCommGrpCat.{w}} {δ : A ⟶ D}
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})}
    {i : DerivedCategory.Q.obj twoTerm(J, δ) ≅ P}
    {comparison : abelianQuotientStack J A D δ ⟶ picardStackOfDerivedComplex J P}
    (h : IsTwoTermDerivedPicardComparison J δ P i comparison)
    (hP : picardStackOfDerivedComplex J P = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (γ : cokernel (Arrow.mk δ).hom ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P)
    (hγ : cokernel.π (Arrow.mk δ).hom ≫ γ =
      (derivedCycleClass (A := Sheaf J AddCommGrpCat.{w}) _ (doubleInclusion (Arrow.mk δ))
        (doubleInclusion_d (Arrow.mk δ)) :
        D ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
          (DerivedCategory.Q.obj twoTerm(J, δ))) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map i.hom)
    (U : C) (y : sliceQuotientObjects J (Arrow.mk δ).left (Arrow.mk δ).right (Arrow.mk δ).hom U) :
    derivedPicardStackClass P hP U ((comparison.app ⟨op U⟩).toFunctor.obj y) =
      quotientObjectValue γ U y := by
  obtain ⟨r, b, l, m, f, γb, hb, hf, hroof, hl, hc, hv⟩ := h.exists_class_roof hP γ hγ
  exact (hv U _).trans (diagramValue_of_quotientRoof l m f hroof hl hb comparison hf γ γb hc U y)

/-- The map `γ` of `IsTwoTermDerivedPicardComparison.class_eq` exists: the map from the target of `δ`
to the homology of `P` in degree one which `i` induces factors through the cokernel of `δ`. -/
theorem exists_twoTerm_cokernel_desc {A D : Sheaf J AddCommGrpCat.{w}} (δ : A ⟶ D)
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})}
    (i : DerivedCategory.Q.obj twoTerm(J, δ) ≅ P) :
    ∃ γ : cokernel (Arrow.mk δ).hom ⟶
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj P,
      cokernel.π (Arrow.mk δ).hom ≫ γ =
        (derivedCycleClass (A := Sheaf J AddCommGrpCat.{w}) _ (doubleInclusion (Arrow.mk δ))
          (doubleInclusion_d (Arrow.mk δ)) :
          D ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
            (DerivedCategory.Q.obj twoTerm(J, δ))) ≫
          (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map i.hom := by
  with_reducible
    exact exists_cokernel_desc_class (A := Sheaf J AddCommGrpCat.{w}) δ
      ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map i.hom)

/-- The class of a point of the presentation chart of a derived Picard stack: a section `b` of the
target of `δ` goes to the image of `b` under the map to the homology in degree one which `i`
induces. -/
theorem IsTwoTermDerivedPicardComparison.class_chart {A D : Sheaf J AddCommGrpCat.{w}} {δ : A ⟶ D}
    {P : DerivedCategory (Sheaf J AddCommGrpCat.{w})}
    {i : DerivedCategory.Q.obj twoTerm(J, δ) ≅ P}
    {comparison : abelianQuotientStack J A D δ ⟶ picardStackOfDerivedComplex J P}
    (h : IsTwoTermDerivedPicardComparison J δ P i comparison)
    (hP : picardStackOfDerivedComplex J P = (PicardStackDiagram.ofArrow J
      ((transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{w})
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J AddCommGrpCat.{w})).toPreadditive)).obj
          (DerivedCategory.Q.objPreimage P))).diagram)
    (U : C) (y : sliceQuotientObjects J (Arrow.mk δ).left (Arrow.mk δ).right (Arrow.mk δ).hom U)
    (b : (D.over U).obj.obj (op (Over.mk (𝟙 U))))
    (τ : QuotientObject.Trivialization J A D δ U y b) :
    derivedPicardStackClass P hP U ((comparison.app ⟨op U⟩).toFunctor.obj y) =
      ((derivedCycleClass (A := Sheaf J AddCommGrpCat.{w}) _ (doubleInclusion (Arrow.mk δ))
        (doubleInclusion_d (Arrow.mk δ)) :
        D ⟶ (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).obj
          (DerivedCategory.Q.obj twoTerm(J, δ))) ≫
        (DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{w}) 1).map i.hom).hom.app
          (op U) b := by
  obtain ⟨γ, hγ⟩ := exists_twoTerm_cokernel_desc δ i
  refine (h.class_eq hP γ hγ U y).trans ?_
  rw [quotientObjectValue_eq]
  refine (congrArg (γ.hom.app (op U)) (quotientObjectClass_of_trivialization U y b τ)).trans ?_
  exact ConcreteCategory.congr_hom (congrArg (fun q => q.hom.app (op U)) hγ) b

end HodgeAtoms.Stack
