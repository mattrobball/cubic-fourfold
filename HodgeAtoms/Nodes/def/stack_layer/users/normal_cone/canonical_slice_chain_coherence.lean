module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_chain_coherence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.canonical_derived_picard_slice_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data_public.sliceRestrictionCompatibility.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.over_pullback_good_truncation_restriction_triangle
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_choose_data.quotient_picard_over_map_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_chain_pasting
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.picard_restriction_of_roofs.isIsomorphic_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_chain_coherence_primed_natural
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.canonical_slice_chain_coherence_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_slice_comparison_public.IsCompositeRestriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.CohomologyOfALocalizedSite

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

/-- Apply functoriality of pushforward to the two sides of an arrow triangle. -/
private theorem primedSquareT
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    {d x y z w' : Arrow (Sheaf J AddCommGrpCat.{w})}
    (b : d ⟶ x) (i : x ⟶ y) (t : y ⟶ z) (c : d ⟶ w') (j : w' ⟶ z)
    (htri : b ≫ i ≫ t = c ≫ j) :
    (((additiveQuotientPushforward J b).comp (additiveQuotientPushforward J i)).comp
      (additiveQuotientPushforward J t)).IsIsomorphic
      ((additiveQuotientPushforward J c).comp (additiveQuotientPushforward J j)) :=
  (additiveQuotientPushforward_comp_triangle3 J b i t (c ≫ j) htri).trans
    (additiveQuotientPushforward_comp_triangle J c j (c ≫ j) rfl).symm

section Arrows

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
  [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
  [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
  [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
  [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]

variable (d : Arrow (Sheaf J AddCommGrpCat.{w}))
  (x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
  (y z : Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
  (b : (J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d ≅ x)
  (i : (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x ≅ y) (t : y ⟶ z)
  (c : (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj
      ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d) ⟶
      (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d)
  (j : (J.overPullback AddCommGrpCat.{w} V).mapArrow.obj d ≅ z)
  (q : ∀ x : Arrow (Sheaf (J.over U) AddCommGrpCat.{w}),
      ((PicardStackDiagram.ofArrow (J.over U) x).reindex (Over.map f).op).Hom
        (PicardStackDiagram.ofArrow (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x))
        (PicardStackDiagram.reindexTransition (Over.map f).op
          (quotientPicardRestriction (J.over U) x))
        (quotientPicardRestriction (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.obj x)))

  (hcomp : PicardStackDiagram.IsCompositeRestriction (Over.forget U).op (Over.map f).op
    (quotientPicardSliceRestriction J U d)
    (q ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)) (additiveQuotientPushforward (J.over V) c)
    (quotientPicardSliceRestriction J V d))
  (hsq : (((additiveQuotientPushforward (J.over U) b.hom).reindex (Over.map f).op).comp (q x)).IsIsomorphic
    ((q ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)).comp
      (additiveQuotientPushforward (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map b.hom))))
  (htri : (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map b.hom ≫ i.hom ≫ t = c ≫ j.hom)

include hcomp htri

include hsq in
/-- Paste the two squares on sheaf arrows before substituting the comparison formulas. -/
private theorem primedCompositeCore :
    PicardStackDiagram.IsCompositeRestriction (Over.forget U).op (Over.map f).op
      ((quotientPicardSliceRestriction J U d).comp (additiveQuotientPushforward (J.over U) b.hom))
      ((q x).comp (additiveQuotientPushforward (J.over V) i.hom)) (additiveQuotientPushforward (J.over V) t)
      ((quotientPicardSliceRestriction J V d).comp (additiveQuotientPushforward (J.over V) j.hom)) := by
  exact PicardStackDiagram.IsCompositeRestriction.of_comp_squares
    (Over.forget U).op (Over.map f).op
    (quotientPicardSliceRestriction J U d)
    (q ((J.overPullback AddCommGrpCat.{w} U).mapArrow.obj d)) (additiveQuotientPushforward (J.over V) c)
    (quotientPicardSliceRestriction J V d)
    (additiveQuotientPushforward (J.over U) b.hom)
    (additiveQuotientPushforward (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map b.hom))
    (q x) (additiveQuotientPushforward (J.over V) i.hom)
    (additiveQuotientPushforward (J.over V) t) (additiveQuotientPushforward (J.over V) j.hom) hcomp hsq
    (primedSquareT (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map b.hom) i.hom t c j.hom htri)

/-- Agreement of the two slice comparisons for a commuting triangle on arrows. -/
private theorem primedCompositeAt
    (hall : ∀ {x x' : Arrow (Sheaf (J.over U) AddCommGrpCat.{w})} (s : x ⟶ x'),
      (((additiveQuotientPushforward (J.over U) s).reindex (Over.map f).op).comp
        (q x')).IsIsomorphic
        ((q x).comp (additiveQuotientPushforward (J.over V) ((J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map s)))) :
    PicardStackDiagram.IsCompositeRestriction (Over.forget U).op (Over.map f).op
      (quotientPicardSliceComparison J U (d := d) b)
      ((q x).comp (additiveQuotientPushforward (J.over V) i.hom)) (additiveQuotientPushforward (J.over V) t)
      (quotientPicardSliceComparison J V (d := d) j) := by
  have core := primedCompositeCore J f d x y z b i t c j q hcomp (hall b.hom) htri
  exact (congrArg₂ (fun first direct =>
    PicardStackDiagram.IsCompositeRestriction (Over.forget U).op (Over.map f).op
      (P := PicardStackDiagram.ofArrow J d) (hP := quotientPicardRestriction J d)
      (Q := PicardStackDiagram.ofArrow (J.over U) x) (hQ := quotientPicardRestriction (J.over U) x)
      (R := PicardStackDiagram.ofArrow (J.over V) y) (hR := quotientPicardRestriction (J.over V) y)
      (S := PicardStackDiagram.ofArrow (J.over V) z) (hS := quotientPicardRestriction (J.over V) z)
      first ((q x).comp (additiveQuotientPushforward (J.over V) i.hom))
      (additiveQuotientPushforward (J.over V) t) direct)
    (quotientPicardSliceComparison_def J U (d := d) b)
    (quotientPicardSliceComparison_def J V (d := d) j)).mpr core

end Arrows

/-- Primed (arrow-level) slice restriction compatibility along `f`, from the
quotient family `q`, the truncation triangle, and naturality: the assembly
half of `canonical_slice_chain_coherence`, isolated over explicit arguments. -/
private theorem primedCompatibilityAt
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {X XU XV : Type*} [Category* X] [Category* XU] [Category* XV]
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w}))
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (TV : XV ⥤ Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
    (RU : X ⥤ XU) (RV : X ⥤ XV) (R : XU ⥤ XV)
    (eU : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅ RU ⋙ TU)
    (eV : T ⋙ (J.overPullback AddCommGrpCat.{w} V).mapArrow ≅ RV ⋙ TV)
    (triangle :
      let c := eqToIso (congrArg Functor.mapArrow
        (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)
      ∃ (a : RU ⋙ R ≅ RV) (e : TU ⋙ (J.overMapPullback AddCommGrpCat.{w} f).mapArrow ≅ R ⋙ TV),
        ∀ K : X, (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map (eU.app K).hom ≫
          (e.app (RU.obj K)).hom ≫ TV.map (a.hom.app K) =
            c.hom.app (T.obj K) ≫ (eV.app K).hom) :
    sliceRestrictionCompatibility f RU RV (𝟭 _) (𝟭 _)
      (fun K => PicardStackDiagram.ofArrow J (T.obj K))
      (fun L => PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
      (fun L => PicardStackDiagram.ofArrow (J.over V) (TV.obj L))
      (fun K => quotientPicardRestriction J (T.obj K))
      (fun L => quotientPicardRestriction (J.over U) (TU.obj L))
      (fun L => quotientPicardRestriction (J.over V) (TV.obj L))
      (fun {_ _} g => additiveQuotientPushforward (J.over U) (TU.map g))
      (fun {_ _} g => additiveQuotientPushforward (J.over V) (TV.map g))
      (fun K => quotientPicardSliceComparison J U (d := T.obj K) (eU.app K))
      (fun K => quotientPicardSliceComparison J V (d := T.obj K) (eV.app K))
      (fun {_ _} g => additiveQuotientPushforward (J.over V) (TV.map g))
      R := by
  let c := eqToIso (congrArg Functor.mapArrow
    (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)
  obtain ⟨a, e, htri⟩ := triangle
  obtain ⟨q, hq, hsq, hcomp⟩ := quotientPicardOverMapRestriction_exists.{u,v,w} J f
  refine (sliceRestrictionCompatibility_def f RU RV (𝟭 _) (𝟭 _) _ _ _ _ _ _ _ _ _ _ _ R).mpr ?_
  let η : ∀ L, ((PicardStackDiagram.ofArrow (J.over U) (TU.obj L)).reindex
      (Over.map f).op).Hom
      (PicardStackDiagram.ofArrow (J.over V) (TV.obj (R.obj L)))
      (PicardStackDiagram.reindexTransition (Over.map f).op
        (quotientPicardRestriction (J.over U) (TU.obj L)))
      (quotientPicardRestriction (J.over V) (TV.obj (R.obj L))) :=
    fun L => (q (TU.obj L)).comp
      (additiveQuotientPushforward (J.over V) (e.app L).hom)
  refine ⟨R, Functor.leftUnitor R ≪≫ (Functor.rightUnitor R).symm, a, η, ?_, ?_⟩
  · exact primedNaturalAt J f TU TV R e q hq hsq
  · intro K
    exact primedCompositeAt J f (T.obj K) (TU.obj (RU.obj K))
      (TV.obj (R.obj (RU.obj K))) (TV.obj (RV.obj K))
      (eU.app K) (e.app (RU.obj K)) (TV.map (a.hom.app K)) (c.hom.app (T.obj K)) (eV.app K)
      q (hcomp (T.obj K)) (htri K) hsq

/-- A chain representative satisfying the pushforward specification agrees
with the chosen pushforward, independently of its original diagram type. -/
theorem chainMapAgreement {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    {x y : Arrow (Sheaf J AddCommGrpCat.{w})} {s : x ⟶ y} {M : Type (max u v (w+1))} {m : M}
    (h : ∃ g : (PicardStackDiagram.ofArrow J x).Hom (PicardStackDiagram.ofArrow J y)
        (quotientPicardRestriction J x) (quotientPicardRestriction J y),
      IsAdditiveQuotientPushforward J s g ∧ HEq m g) :
    HEq m (additiveQuotientPushforward J s) := by
  obtain ⟨g, hg, hmg⟩ := h
  exact hmg.trans (additiveQuotientPushforward_unique J hg
    (additiveQuotientPushforward_spec J s)).heq

/-- Transport the compatibility of the quotient diagrams before specializing to complexes. -/
private theorem primedTransportAt
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {U V : C} (f : V ⟶ U)
    [∀ X : C, HasWeakSheafify (J.over X) (Type w)]
    [∀ X : C, (J.over X).WEqualsLocallyBijective (Type w)]
    [∀ (X : C) (Y : Over X), HasWeakSheafify ((J.over X).over Y) (Type w)]
    [∀ (X : C) (Y : Over X), ((J.over X).over Y).WEqualsLocallyBijective (Type w)]
    {X XU XV : Type*} [Category* X] [Category* XU] [Category* XV]
    (T : X ⥤ Arrow (Sheaf J AddCommGrpCat.{w}))
    (TU : XU ⥤ Arrow (Sheaf (J.over U) AddCommGrpCat.{w}))
    (TV : XV ⥤ Arrow (Sheaf (J.over V) AddCommGrpCat.{w}))
    (RU : X ⥤ XU) (RV : X ⥤ XV) (R : XU ⥤ XV)
    (eU : T ⋙ (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅ RU ⋙ TU)
    (eV : T ⋙ (J.overPullback AddCommGrpCat.{w} V).mapArrow ≅ RV ⋙ TV)
    (triangle :
      let c := eqToIso (congrArg Functor.mapArrow
        (Stacks.ConstantSheaf.overPullback_eq_comp J AddCommGrpCat.{w} f).symm)
      ∃ (a : RU ⋙ R ≅ RV) (e : TU ⋙ (J.overMapPullback AddCommGrpCat.{w} f).mapArrow ≅ R ⋙ TV),
        ∀ K : X, (J.overMapPullback AddCommGrpCat.{w} f).mapArrow.map (eU.app K).hom ≫
          (e.app (RU.obj K)).hom ≫ TV.map (a.hom.app K) =
            c.hom.app (T.obj K) ≫ (eV.app K).hom) :
    ∀ (H : X → PicardStackDiagram.{u,v,max u v (w+1),max u v w} Cᵒᵖ)
      (HU : XU → PicardStackDiagram.{max u v,v,max u v (w+1),max u v w} (Over U)ᵒᵖ)
      (HV : XV → PicardStackDiagram.{max u v,v,max u v (w+1),max u v w} (Over V)ᵒᵖ)
      (h : ∀ K, (H K).Transition) (hU : ∀ L, (HU L).Transition) (hV : ∀ L, (HV L).Transition)
      (cu : ∀ {K L : XU}, (K ⟶ L) → (HU K).Hom (HU L) (hU K) (hU L))
      (cv : ∀ {K L : XV}, (K ⟶ L) → (HV K).Hom (HV L) (hV K) (hV L))
      (first : ∀ K, ((H K).reindex (Over.forget U).op).Hom (HU (RU.obj K))
        (PicardStackDiagram.reindexTransition (Over.forget U).op (h K)) (hU (RU.obj K)))
      (direct : ∀ K, ((H K).reindex (Over.forget V).op).Hom (HV (RV.obj K))
        (PicardStackDiagram.reindexTransition (Over.forget V).op (h K)) (hV (RV.obj K))),
      (∀ K, (⟨H K, h K⟩ : Σ P, P.Transition) =
        ⟨PicardStackDiagram.ofArrow J (T.obj K), quotientPicardRestriction J (T.obj K)⟩) →
      (∀ K, (⟨HU K, hU K⟩ : Σ P, P.Transition) =
        ⟨PicardStackDiagram.ofArrow (J.over U) (TU.obj K), quotientPicardRestriction (J.over U) (TU.obj K)⟩) →
      (∀ K, (⟨HV K, hV K⟩ : Σ P, P.Transition) =
        ⟨PicardStackDiagram.ofArrow (J.over V) (TV.obj K), quotientPicardRestriction (J.over V) (TV.obj K)⟩) →
      (∀ {K L : XU} (g : K ⟶ L), HEq (cu g) (additiveQuotientPushforward (J.over U) (TU.map g))) →
      (∀ {K L : XV} (g : K ⟶ L), HEq (cv g) (additiveQuotientPushforward (J.over V) (TV.map g))) →
      (∀ K, HEq (first K) (quotientPicardSliceComparison J U (d := T.obj K) (eU.app K))) →
      (∀ K, HEq (direct K) (quotientPicardSliceComparison J V (d := T.obj K) (eV.app K))) →
      sliceRestrictionCompatibility f RU RV (𝟭 _) (𝟭 _) H HU HV h hU hV (@cu) (@cv) first direct (@cv) R := by
  intro H HU HV h hU hV cu cv first direct hd hdU hdV hu hv hf hg
  have hprimed := primedCompatibilityAt J f T TU TV RU RV R eU eV triangle
  exact transportPrimed f RU RV (H := H) (HU := HU) (HV := HV)
    (h := h) (hU := hU) (hV := hV) (FU := @cu) (FV := @cv) (first := first) (direct := direct)
    (H' := fun K => PicardStackDiagram.ofArrow J (T.obj K))
    (HU' := fun L => PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
    (HV' := fun L => PicardStackDiagram.ofArrow (J.over V) (TV.obj L))
    (h' := fun K => quotientPicardRestriction J (T.obj K))
    (hU' := fun L => quotientPicardRestriction (J.over U) (TU.obj L))
    (hV' := fun L => quotientPicardRestriction (J.over V) (TV.obj L))
    (FU' := fun {_ _} g => additiveQuotientPushforward (J.over U) (TU.map g))
    (FV' := fun {_ _} g => additiveQuotientPushforward (J.over V) (TV.map g))
    (first' := fun K => quotientPicardSliceComparison J U (d := T.obj K) (eU.app K))
    (direct' := fun K => quotientPicardSliceComparison J V (d := T.obj K) (eV.app K))
    R hprimed hd hdU hdV (@hu) (@hv) hf hg

section AbelianSheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})] [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

variable [hSlice : ∀ U : C, Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ (U : C) (V : Over U), HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ (U : C) (V : Over U), ((J.over U).over V).WEqualsLocallyBijective (Type w)]

set_option quotPrecheck false in
local notation "restrictComplexes[" J' "," X "," A "]" =>
  HodgeAtoms.Stack.overPullbackCochainComplex J' X A

omit hA hSlice [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})] in
/-- Exactness of all three functors used in the restriction triangle. -/
private theorem auxOverPullbackTriangle {U V : C} (f : V ⟶ U) :
    let G := J.overPullback AddCommGrpCat.{w} U
    let S := J.overMapPullback AddCommGrpCat.{w} f
    let D := J.overPullback AddCommGrpCat.{w} V
    PreservesFiniteLimits G ∧ PreservesFiniteLimits S ∧ PreservesFiniteLimits D ∧
    PreservesFiniteColimits G ∧ PreservesFiniteColimits S ∧ PreservesFiniteColimits D := by
  intro G S D
  have hLimG : PreservesFiniteLimits G := by
    change PreservesFiniteLimits ((Over.forget U).sheafPushforwardContinuous
      AddCommGrpCat.{w} (J.over U) J)
    infer_instance
  have hLimD : PreservesFiniteLimits D := by
    change PreservesFiniteLimits ((Over.forget V).sheafPushforwardContinuous
      AddCommGrpCat.{w} (J.over V) J)
    infer_instance
  have hLimS : PreservesFiniteLimits S := by
    change PreservesFiniteLimits ((Over.map f).sheafPushforwardContinuous
      AddCommGrpCat.{w} (J.over V) (J.over U))
    infer_instance
  have : HasSheafify J AddCommGrpCat.{w} := (abelianSheafification_of_slices J).1
  have : J.WEqualsLocallyBijective AddCommGrpCat.{w} := (abelianSheafification_of_slices J).2
  have : HasSheafify (J.over U) AddCommGrpCat.{w} :=
    (abelianSheafification_of_slices (J.over U)).1
  have : (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w} :=
    (abelianSheafification_of_slices (J.over U)).2
  have : HasSheafify (J.over V) AddCommGrpCat.{w} :=
    (abelianSheafification_of_slices (J.over V)).1
  have hColG : PreservesFiniteColimits G :=
    Stacks.Cohomology.LocalizedSite.preservesFiniteColimits_overPullback J U
  have hColS : PreservesFiniteColimits S :=
    Stacks.Cohomology.LocalizedSite.preservesFiniteColimits_overMapPullback J f
  have hColD : PreservesFiniteColimits D :=
    Stacks.Cohomology.LocalizedSite.preservesFiniteColimits_overPullback J V
  exact ⟨hLimG, hLimS, hLimD, hColG, hColS, hColD⟩

omit [HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
    [∀ U : C, HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})] in
/-- Compatibility for good truncation at any compatible auxiliary zeros. -/
theorem primedAtSlices {U V : C} (f : V ⟶ U)
    {z'J : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w})}
      [hKJ' : @HasKernels (Sheaf J AddCommGrpCat.{w}) _ z'J]
      [hCJ' : @HasCokernels (Sheaf J AddCommGrpCat.{w}) _ z'J]
      {z'U : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w})}
      [hKU' : @HasKernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ z'U]
      [hCU' : @HasCokernels (Sheaf (J.over U) AddCommGrpCat.{w}) _ z'U]
      {z'V : HasZeroMorphisms (Sheaf (J.over V) AddCommGrpCat.{w})}
      [hKV' : @HasKernels (Sheaf (J.over V) AddCommGrpCat.{w}) _ z'V]
      [hCV' : @HasCokernels (Sheaf (J.over V) AddCommGrpCat.{w}) _ z'V]
      [hG : @Functor.PreservesZeroMorphisms _ _ _ _ z'J z'U (J.overPullback AddCommGrpCat.{w} U)]
      [hS : @Functor.PreservesZeroMorphisms _ _ _ _ z'U z'V (J.overMapPullback AddCommGrpCat.{w} f)]
      [hD : @Functor.PreservesZeroMorphisms _ _ _ _ z'J z'V (J.overPullback AddCommGrpCat.{w} V)] :
    let zJ := @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    let zU := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice U).toPreadditive
    let zV := @Preadditive.preadditiveHasZeroMorphisms _ _ (hSlice V).toPreadditive
    let G := J.overPullback AddCommGrpCat.{w} U
    let S := J.overMapPullback AddCommGrpCat.{w} f
    let D := J.overPullback AddCommGrpCat.{w} V
    let RU := overPullbackCochainComplex J U AddCommGrpCat.{w}
    let RV := overPullbackCochainComplex J V AddCommGrpCat.{w}
    let R := transportComplexZero zU z'U ⋙
      @Functor.mapHomologicalComplex ℤ _ _ _ _ z'U z'V S hS (ComplexShape.up ℤ) ⋙
        transportComplexZero z'V zV
    let T := @transportedGoodTruncationArrow (Sheaf J AddCommGrpCat.{w}) _
      zJ z'J hKJ' hCJ'
    let TU := @transportedGoodTruncationArrow (Sheaf (J.over U) AddCommGrpCat.{w}) _
      zU z'U hKU' hCU'
    let TV := @transportedGoodTruncationArrow (Sheaf (J.over V) AddCommGrpCat.{w}) _
      zV z'V hKV' hCV'
    let eU : T ⋙ G.mapArrow ≅ RU ⋙ TU :=
      @overPullbackGoodTruncationIso _ _ J U hA (hSlice U) _ _ z'J hKJ' hCJ' z'U hKU' hCU'
    let eV : T ⋙ D.mapArrow ≅ RV ⋙ TV :=
      @overPullbackGoodTruncationIso _ _ J V hA (hSlice V) _ _ z'J hKJ' hCJ' z'V hKV' hCV'
    sliceRestrictionCompatibility f RU RV (𝟭 _) (𝟭 _)
      (fun K => PicardStackDiagram.ofArrow J (T.obj K))
      (fun L => PicardStackDiagram.ofArrow (J.over U) (TU.obj L))
      (fun L => PicardStackDiagram.ofArrow (J.over V) (TV.obj L))
      (fun K => quotientPicardRestriction J (T.obj K))
      (fun L => quotientPicardRestriction (J.over U) (TU.obj L))
      (fun L => quotientPicardRestriction (J.over V) (TV.obj L))
      (fun {_ _} g => additiveQuotientPushforward (J.over U) (TU.map g))
      (fun {_ _} g => additiveQuotientPushforward (J.over V) (TV.map g))
      (fun K => quotientPicardSliceComparison J U (d := T.obj K) (eU.app K))
      (fun K => quotientPicardSliceComparison J V (d := T.obj K) (eV.app K))
      (fun {_ _} g => additiveQuotientPushforward (J.over V) (TV.map g))
      R := by
  intro zJ zU zV G S D RU RV R T TU TV eU eV
  have hex := auxOverPullbackTriangle.{w,v,u} J f
  have htriangle := @overPullbackGoodTruncationRestrictionTriangle C _ J U V f
    hA (hSlice U) (hSlice V) _ _
    (preservesZeroMorphisms_changeZero _ _ hG)
    (preservesZeroMorphisms_changeZero _ _ hS)
    (preservesZeroMorphisms_changeZero _ _ hD)
    hex.1 hex.2.1 hex.2.2.1 hex.2.2.2.1 hex.2.2.2.2.1 hex.2.2.2.2.2
    z'J hKJ' hCJ' z'U hKU' hCU' z'V hKV' hCV' hG hS hD
  with_reducible
    exact primedCompatibilityAt J f T TU TV RU RV R eU eV htriangle

end AbelianSheaves

end HodgeAtoms.Stack
