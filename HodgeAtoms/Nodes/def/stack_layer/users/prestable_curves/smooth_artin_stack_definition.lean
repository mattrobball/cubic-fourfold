module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_property_list
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.etale_source_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import Mathlib.RingTheory.RingHom.FinitePresentation

/-! # Properties of morphisms from algebraic spaces to schemes, read on étale presentations

The lemmas of the smooth Artin stack definition on the new stack layer (all schemes, any
universe): independence of the étale presentation and of the chosen representation of a
2-fibre product, agreement with the scheme notions, stability under base change, and
uniqueness of the dimension of an algebraic stack at a geometric point.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

private lemma isClosedMap_iff_of_comm {A B C D : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D] {f : B → C} {f' : A → D}
    (e₁ : A ≃ₜ B) (e₂ : D ≃ₜ C) (h : f ∘ e₁ = e₂ ∘ f') : IsClosedMap f ↔ IsClosedMap f' := by
  have h₁ : f' = e₂.symm ∘ f ∘ e₁ := by rw [h]; ext; simp
  have h₂ : f = e₂ ∘ f' ∘ e₁.symm := by rw [← Function.comp_assoc, ← h]; ext; simp
  constructor
  · intro hf; rw [h₁]; exact e₂.symm.isClosedMap.comp (hf.comp e₁.isClosedMap)
  · intro hf; rw [h₂]; exact e₂.isClosedMap.comp (hf.comp e₁.symm.isClosedMap)

/-- Independence of the étale presentation for smooth, surjective, flat, locally of finite
presentation and locally of finite type. -/
@[blueprint "def.stack_layer.users.prestable_curves.smooth_artin_stack_definition.etale_presentation_independence"]
theorem holdsViaSome_iff_holdsViaEvery {P : MorphismProperty Scheme.{u}}
    (hP : P = @Smooth ∨ P = @Surjective ∨ P = @Flat ∨ P = @LocallyOfFinitePresentation ∨
      P = @LocallyOfFiniteType)
    {X : SchemePresheaf.{u}} (hX : IsAlgebraicSpace X) {T : Scheme.{u}}
    (q : X ⟶ yoneda.obj T) :
    HoldsViaSome P q ↔ HoldsViaEvery P q := by
  have hlft_desc : ∀ {W U V : Scheme.{u}} (e : W ⟶ U) (f : U ⟶ V)
      [Etale e] [Surjective e] [LocallyOfFiniteType (e ≫ f)], LocallyOfFiniteType f := by
    intro W U V e f _ _ _
    rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFiniteType)
      (RingHom.StableUnderComposition.stableUnderCompositionWithLocalizationAway
        RingHom.finiteType_stableUnderComposition
        RingHom.finiteType_holdsForLocalizationAway).left]
    intro u
    obtain ⟨V_T, U₁, W₁, hu₁, hUV, hWU, hff, _⟩ := etale_source_affine_chart e f u
    refine ⟨V_T, U₁, hu₁, hUV, ?_⟩
    have het : (e.appLE U₁.1 W₁.1 hWU).hom.Etale :=
      HasRingHomProperty.appLE @Etale e inferInstance U₁ W₁ hWU
    have hcomp : ((e.appLE U₁.1 W₁.1 hWU).hom.comp (f.appLE V_T.1 U₁.1 hUV).hom).FiniteType := by
      have hW₁V : W₁.1 ≤ (e ≫ f) ⁻¹ᵁ V_T.1 := fun x hx => hUV (hWU hx)
      have hcomp_eq : f.appLE V_T.1 U₁.1 hUV ≫ e.appLE U₁.1 W₁.1 hWU =
          (e ≫ f).appLE V_T.1 W₁.1 hW₁V :=
        Scheme.Hom.appLE_comp_appLE e f V_T.1 U₁.1 W₁.1 hUV hWU
      rw [← CommRingCat.hom_comp, hcomp_eq]
      exact HasRingHomProperty.appLE @LocallyOfFiniteType (e ≫ f) inferInstance V_T W₁ hW₁V
    exact ringHom_finiteType_of_etale_faithfullyFlat
      (f.appLE V_T.1 U₁.1 hUV).hom (e.appLE U₁.1 W₁.1 hWU).hom hff het hcomp
  have hlfp_desc : ∀ {W U V : Scheme.{u}} (e : W ⟶ U) (f : U ⟶ V)
      [Etale e] [Surjective e] [LocallyOfFinitePresentation (e ≫ f)],
      LocallyOfFinitePresentation f := by
    intro W U V e f _ _ _
    rw [HasRingHomProperty.iff_exists_appLE (P := @LocallyOfFinitePresentation)
      (RingHom.StableUnderComposition.stableUnderCompositionWithLocalizationAway
        RingHom.finitePresentation_stableUnderComposition
        RingHom.finitePresentation_holdsForLocalizationAway).left]
    intro u
    obtain ⟨V_T, U₁, W₁, hu₁, hUV, hWU, hff, hstd⟩ := etale_source_affine_chart e f u
    refine ⟨V_T, U₁, hu₁, hUV, ?_⟩
    have hcomp :
        ((e.appLE U₁.1 W₁.1 hWU).hom.comp (f.appLE V_T.1 U₁.1 hUV).hom).FinitePresentation := by
      have hW₁V : W₁.1 ≤ (e ≫ f) ⁻¹ᵁ V_T.1 := fun x hx => hUV (hWU hx)
      have hcomp_eq : f.appLE V_T.1 U₁.1 hUV ≫ e.appLE U₁.1 W₁.1 hWU =
          (e ≫ f).appLE V_T.1 W₁.1 hW₁V :=
        Scheme.Hom.appLE_comp_appLE e f V_T.1 U₁.1 W₁.1 hUV hWU
      rw [← CommRingCat.hom_comp, hcomp_eq]
      exact HasRingHomProperty.appLE @LocallyOfFinitePresentation (e ≫ f) inferInstance V_T W₁ hW₁V
    exact ringHom_finitePresentation_of_isStandardEtale_faithfullyFlat
      (f.appLE V_T.1 U₁.1 hUV).hom (e.appLE U₁.1 W₁.1 hWU).hom hff hstd hcomp
  constructor
  · rintro ⟨π₁, h₁⟩ π₂
    let f₁ : π₁.U ⟶ T := yoneda.preimage (π₁.a ≫ q)
    let f₂ : π₂.U ⟶ T := yoneda.preimage (π₂.a ≫ q)
    have hf₁ : P f₁ := h₁
    let hr := π₁.isEtaleAtlas.relativelyRepresentable
    let W : Scheme.{u} := hr.pullback π₂.a
    let p₁ : W ⟶ π₁.U := hr.fst' π₂.a
    let p₂ : W ⟶ π₂.U := hr.snd π₂.a
    have hpb : IsPullback (yoneda.map p₁) (yoneda.map p₂) π₁.a π₂.a := hr.isPullback' π₂.a
    have hp₂_et : Etale p₂ := π₁.isEtaleAtlas.etale_snd π₂.a
    have hp₂_surj : Surjective p₂ := π₁.isEtaleAtlas.surjective_snd π₂.a
    have hp₁_et : Etale p₁ := π₂.isEtaleAtlas.etale.2 π₁.a (yoneda.map p₂) p₁ hpb.flip
    have hp₁_surj : Surjective p₁ := π₂.isEtaleAtlas.surjective.2 π₁.a (yoneda.map p₂) p₁ hpb.flip
    have hcomm : p₁ ≫ f₁ = p₂ ≫ f₂ := by
      apply yoneda.map_injective
      simp only [Functor.map_comp, f₁, f₂, Functor.map_preimage, ← Category.assoc]
      rw [hpb.w]
    rcases hP with rfl | rfl | rfl | rfl | rfl
    · -- Smooth
      have : Smooth f₁ := hf₁
      have : Smooth p₁ := inferInstance
      have hsm : Smooth (p₂ ≫ f₂) := hcomm ▸ MorphismProperty.comp_mem @Smooth p₁ f₁ ‹_› ‹_›
      have : LocallyOfFinitePresentation (p₂ ≫ f₂) :=
        instLocallyOfFinitePresentationOfSmooth (p₂ ≫ f₂)
      have : LocallyOfFinitePresentation f₂ := hlfp_desc p₂ f₂
      exact Smooth.of_comp_surjective p₂ f₂
    · -- Surjective
      have : Surjective f₁ := hf₁
      refine ⟨fun y => ?_⟩
      obtain ⟨u₁, hu₁⟩ := (‹Surjective f₁›).surj y
      obtain ⟨w, hw⟩ := hp₁_surj.surj u₁
      refine ⟨p₂ w, ?_⟩
      have h1 : (p₂ ≫ f₂) w = (p₁ ≫ f₁) w := by rw [hcomm]
      simpa [Scheme.Hom.comp_apply, hw, hu₁] using h1
    · -- Flat
      have : Flat f₁ := hf₁
      have : Flat p₁ := inferInstance
      have : Flat (p₂ ≫ f₂) := hcomm ▸ MorphismProperty.comp_mem @Flat p₁ f₁ ‹_› ‹_›
      exact Flat.of_comp_surjective p₂ f₂
    · -- LocallyOfFinitePresentation
      have : LocallyOfFinitePresentation f₁ := hf₁
      have : Smooth p₁ := inferInstance
      have : LocallyOfFinitePresentation p₁ := instLocallyOfFinitePresentationOfSmooth p₁
      have : LocallyOfFinitePresentation (p₂ ≫ f₂) :=
        hcomm ▸ MorphismProperty.comp_mem @LocallyOfFinitePresentation p₁ f₁ ‹_› ‹_›
      exact hlfp_desc p₂ f₂
    · -- LocallyOfFiniteType
      have : LocallyOfFiniteType f₁ := hf₁
      have : Smooth p₁ := inferInstance
      have : LocallyOfFinitePresentation p₁ := instLocallyOfFinitePresentationOfSmooth p₁
      have : LocallyOfFiniteType p₁ := instLocallyOfFiniteTypeOfLocallyOfFinitePresentation p₁
      have : LocallyOfFiniteType (p₂ ≫ f₂) :=
        hcomm ▸ MorphismProperty.comp_mem @LocallyOfFiniteType p₁ f₁ ‹_› ‹_›
      exact hlft_desc p₂ f₂
  · intro h
    obtain ⟨U, a, ha⟩ := hX.exists_etaleAtlas
    exact ⟨⟨U, a, ha⟩, h ⟨U, a, ha⟩⟩

/-- Independence of the chosen representation of `F ×_G h_T`. -/
@[blueprint "def.stack_layer.users.prestable_curves.smooth_artin_stack_definition.representation_invariance"]
theorem representation_invariance {P : BaseHomProperty.{u}} (hP : IsSpaceProperty P)
    {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R R' : SpaceRep f t) :
    P R.toBase ↔ P R'.toBase := by
  classical
  obtain ⟨e, he⟩ := space_representation_iso_over_base R R'
  have hsome : ∀ (Q : MorphismProperty Scheme.{u}),
      HoldsViaSome Q R.toBase ↔ HoldsViaSome Q R'.toBase := by
    intro Q
    constructor
    · rintro ⟨π, hq⟩
      let π' : EtalePresentation R'.space := ⟨π.U, π.a ≫ e.hom, π.isEtaleAtlas.comp_iso e⟩
      refine ⟨π', ?_⟩
      rw [show π'.a ≫ R'.toBase = π.a ≫ R.toBase by simp [π', Category.assoc, he]]
      exact hq
    · rintro ⟨π', hq⟩
      let π : EtalePresentation R.space := ⟨π'.U, π'.a ≫ e.symm.hom, π'.isEtaleAtlas.comp_iso e.symm⟩
      refine ⟨π, ?_⟩
      rw [show π.a ≫ R.toBase = π'.a ≫ R'.toBase by simp [π, Category.assoc, ← he]]
      exact hq
  have he_inv : e.inv ≫ R.toBase = R'.toBase := by rw [← he]; simp
  have hsep : IsSeparatedHom R.toBase ↔ IsSeparatedHom R'.toBase := by
    unfold IsSeparatedHom
    let q := R.toBase
    let q' := R'.toBase
    let pbIso : pullback q q ≅ pullback q' q' := asIso
      (pullback.map q q q' q' e.hom e.hom (𝟙 _) (by simpa using he.symm) (by simpa using he.symm))
    have hpbfst : pbIso.hom ≫ pullback.fst q' q' = pullback.fst q q ≫ e.hom := by
      simp [pbIso, pullback.map]
    have hpbsnd : pbIso.hom ≫ pullback.snd q' q' = pullback.snd q q ≫ e.hom := by
      simp [pbIso, pullback.map]
    have hdiag : e.hom ≫ pullback.diagonal q' = pullback.diagonal q ≫ pbIso.hom := by
      apply pullback.hom_ext
      · calc
          e.hom ≫ pullback.diagonal q' ≫ pullback.fst q' q' = e.hom := by simp
          _ = pullback.diagonal q ≫ (pullback.fst q q ≫ e.hom) := by simp
          _ = pullback.diagonal q ≫ (pbIso.hom ≫ pullback.fst q' q') := by rw [← hpbfst]
          _ = pullback.diagonal q ≫ pbIso.hom ≫ pullback.fst q' q' := by rw [← Category.assoc]
      · calc
          e.hom ≫ pullback.diagonal q' ≫ pullback.snd q' q' = e.hom := by simp
          _ = pullback.diagonal q ≫ (pullback.snd q q ≫ e.hom) := by simp
          _ = pullback.diagonal q ≫ (pbIso.hom ≫ pullback.snd q' q') := by rw [← hpbsnd]
          _ = pullback.diagonal q ≫ pbIso.hom ≫ pullback.snd q' q' := by rw [← Category.assoc]
    have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
    exact MorphismProperty.arrow_mk_iso_iff
      (P := MorphismProperty.presheaf @IsClosedImmersion) (Arrow.isoMk e pbIso hdiag)
  have hqc : IsQuasiCompactHom R.toBase ↔ IsQuasiCompactHom R'.toBase := by
    unfold IsQuasiCompactHom
    constructor
    · intro h V hV s
      let pbIso : pullback R.toBase (yoneda.map s) ≅ pullback R'.toBase (yoneda.map s) := asIso
        (pullback.map R.toBase (yoneda.map s) R'.toBase (yoneda.map s)
          e.hom (𝟙 _) (𝟙 _) (by simpa using he.symm) (by simp))
      let H := (pointsMap_isHomeomorph pbIso.hom).homeomorph
      exact @Homeomorph.compactSpace _ _ _ _ (h V hV s) H
    · intro h V hV s
      let pbIso : pullback R.toBase (yoneda.map s) ≅ pullback R'.toBase (yoneda.map s) := asIso
        (pullback.map R.toBase (yoneda.map s) R'.toBase (yoneda.map s)
          e.hom (𝟙 _) (𝟙 _) (by simpa using he.symm) (by simp))
      let H := (pointsMap_isHomeomorph pbIso.hom).homeomorph
      exact @Homeomorph.compactSpace _ _ _ _ (h V hV s) H.symm
  have huc : IsUniversallyClosedHom R.toBase ↔ IsUniversallyClosedHom R'.toBase := by
    unfold IsUniversallyClosedHom
    constructor
    · intro h T' s
      let q := R.toBase
      let q' := R'.toBase
      let pbIso : pullback q' (yoneda.map s) ≅ pullback q (yoneda.map s) := asIso
        (pullback.map q' (yoneda.map s) q (yoneda.map s) e.inv (𝟙 _) (𝟙 _)
          (by simpa using he_inv.symm) (by simp))
      have hproj : pbIso.hom ≫ pullback.snd q (yoneda.map s) = pullback.snd q' (yoneda.map s) := by
        simp [pbIso, pullback.map]
      have hclosed : IsClosedMap (Points.map (pullback.snd q (yoneda.map s))) := h T' s
      have hcomp : Points.map (pullback.snd q (yoneda.map s)) ∘ Points.map pbIso.hom =
          Points.map (pullback.snd q' (yoneda.map s)) := by
        funext x
        change Points.map (pullback.snd q (yoneda.map s)) (Points.map pbIso.hom x) = _
        rw [← pointsMap_comp, hproj]
      rw [← hcomp]
      exact hclosed.comp (pointsMap_isHomeomorph pbIso.hom).homeomorph.isClosedMap
    · intro h T' s
      let q := R.toBase
      let q' := R'.toBase
      let pbIso : pullback q (yoneda.map s) ≅ pullback q' (yoneda.map s) := asIso
        (pullback.map q (yoneda.map s) q' (yoneda.map s) e.hom (𝟙 _) (𝟙 _)
          (by simpa using he.symm) (by simp))
      have hproj : pbIso.hom ≫ pullback.snd q' (yoneda.map s) = pullback.snd q (yoneda.map s) := by
        simp [pbIso, pullback.map]
      have hclosed : IsClosedMap (Points.map (pullback.snd q' (yoneda.map s))) := h T' s
      have hcomp : Points.map (pullback.snd q' (yoneda.map s)) ∘ Points.map pbIso.hom =
          Points.map (pullback.snd q (yoneda.map s)) := by
        funext x
        change Points.map (pullback.snd q' (yoneda.map s)) (Points.map pbIso.hom x) = _
        rw [← pointsMap_comp, hproj]
      rw [← hcomp]
      exact hclosed.comp (pointsMap_isHomeomorph pbIso.hom).homeomorph.isClosedMap
  rcases hP with hsm | hsurj | hflat | hlfp | hlft | hsep' | hqc' | huc' | hproper
  · subst P; exact hsome @Smooth
  · subst P; exact hsome @Surjective
  · subst P; exact hsome @Flat
  · subst P; exact hsome @LocallyOfFinitePresentation
  · subst P; exact hsome @LocallyOfFiniteType
  · subst P; exact hsep
  · subst P; exact hqc
  · subst P; exact huc
  · subst P
    change (IsSeparatedHom R.toBase ∧ (IsQuasiCompactHom R.toBase ∧
      HoldsViaSome @LocallyOfFiniteType R.toBase) ∧ IsUniversallyClosedHom R.toBase) ↔
      (IsSeparatedHom R'.toBase ∧ (IsQuasiCompactHom R'.toBase ∧
      HoldsViaSome @LocallyOfFiniteType R'.toBase) ∧ IsUniversallyClosedHom R'.toBase)
    exact ⟨fun ⟨hs, ⟨hq, hlf⟩, hu⟩ => ⟨hsep.1 hs, ⟨hqc.1 hq, (hsome _).1 hlf⟩, huc.1 hu⟩,
      fun ⟨hs, ⟨hq, hlf⟩, hu⟩ => ⟨hsep.2 hs, ⟨hqc.2 hq, (hsome _).2 hlf⟩, huc.2 hu⟩⟩

/-- Agreement with the usual definitions for morphisms of schemes. -/
@[blueprint "def.stack_layer.users.prestable_curves.smooth_artin_stack_definition.scheme_agreement"]
theorem scheme_agreement {X T : Scheme.{u}} (g : X ⟶ T) :
    (HoldsViaSome @Smooth (yoneda.map g) ↔ Smooth g) ∧
    (HoldsViaSome @Surjective (yoneda.map g) ↔ Surjective g) ∧
    (HoldsViaSome @Flat (yoneda.map g) ↔ Flat g) ∧
    (HoldsViaSome @LocallyOfFinitePresentation (yoneda.map g) ↔
      LocallyOfFinitePresentation g) ∧
    (HoldsViaSome @LocallyOfFiniteType (yoneda.map g) ↔ LocallyOfFiniteType g) ∧
    (IsSeparatedHom (yoneda.map g) ↔ IsSeparated g) ∧
    (IsQuasiCompactHom (yoneda.map g) ↔ QuasiCompact g) ∧
    (IsUniversallyClosedHom (yoneda.map g) ↔ UniversallyClosed g) ∧
    (IsProperHom (yoneda.map g) ↔ IsProper g) := by
  have hpres : ∀ (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] {X Y : Scheme.{u}}
      (h : X ⟶ Y), MorphismProperty.presheaf P (yoneda.map h) ↔ P h := by
    intro P _ X Y h
    exact MorphismProperty.relative_map_iff
  let hidp : ∀ X : Scheme.{u}, EtalePresentation (yoneda.obj X) := fun X =>
    ⟨X, 𝟙 _, EtaleAtlas.of_isIso _⟩
  have hsome : ∀ {P : MorphismProperty Scheme.{u}} {X T : Scheme.{u}} (g : X ⟶ T), P g →
      HoldsViaSome P (yoneda.map g) := by
    intro P X T g hg
    refine ⟨hidp X, ?_⟩
    simpa [hidp] using hg
  -- Clauses 1–5: `holdsViaSome_iff_holdsViaEvery` on the identity presentation.
  have hclause : ∀ {P : MorphismProperty Scheme.{u}}, (P = @Smooth ∨ P = @Surjective ∨
      P = @Flat ∨ P = @LocallyOfFinitePresentation ∨ P = @LocallyOfFiniteType) →
      ∀ {X T : Scheme.{u}} (g : X ⟶ T), HoldsViaSome P (yoneda.map g) ↔ P g := by
    intro P hP X T g
    refine ⟨fun h => ?_, hsome g⟩
    have := (holdsViaSome_iff_holdsViaEvery hP (IsAlgebraicSpace.yoneda_obj X) _).1 h (hidp X)
    simpa [hidp] using this
  -- Clause 6: `yoneda` preserves pullbacks and diagonals.
  have hsep : ∀ {X T : Scheme.{u}} (g : X ⟶ T), IsSeparatedHom (yoneda.map g) ↔ IsSeparated g := by
    intro X T g
    have e₁ : yoneda.map (pullback.diagonal g) ≫ (PreservesPullback.iso yoneda g g).hom =
        pullback.diagonal (yoneda.map g) := by
      apply pullback.hom_ext <;> simp [← Functor.map_comp]
    have : (MorphismProperty.presheaf @IsClosedImmersion).RespectsIso :=
      MorphismProperty.relative_respectsIso (P := @IsClosedImmersion) (F := yoneda)
    unfold IsSeparatedHom
    rw [← e₁]
    refine (MorphismProperty.cancel_right_of_respectsIso _ _ _).trans ?_
    refine (hpres @IsClosedImmersion _).trans ?_
    exact ⟨fun h => ⟨h⟩, fun h => h.1⟩
  -- `|h_Y| ≅ Y` as topological spaces.
  have hfield : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e a, ← Scheme.hom_inv_apply e b,
      Subsingleton.elim (e.hom a) (e.hom b)]
  have hres : ∀ {S Y : Scheme.{u}}, IsSpecOfField S → ∀ f : S ⟶ Y,
      ∃ (y : Y) (k : S ⟶ Spec (Y.residueField y)), k ≫ Y.fromSpecResidueField y = f := by
    intro S Y hS f
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y (e.inv ≫ f)
    exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
  have spHomeo : ∀ Y : Scheme.{u}, IsHomeomorph (schemePoint Y) := by
    intro Y
    classical
    let pt : ∀ a : FieldPoint (yoneda.obj Y), a.S := fun a =>
      Classical.choice (hfield a.isSpecOfField).2
    have hpt : ∀ (a : FieldPoint (yoneda.obj Y)) (s : a.S), s = pt a := fun a s =>
      (hfield a.isSpecOfField).1.elim _ _
    let r : Points (yoneda.obj Y) → Y := Points.lift (fun a => (show a.S ⟶ Y from a.x) (pt a)) (by
      rintro a b ⟨L, hL, i, j, h⟩
      obtain ⟨l⟩ := (hfield hL).2
      have h₀ : i ≫ a.x = j ≫ b.x := h
      have h' := congrArg (fun φ : L ⟶ Y => φ l) h₀
      simp only [Scheme.Hom.comp_apply] at h'
      dsimp only
      rw [← hpt a (i l), ← hpt b (j l), h'])
    have hr : ∀ (U : Scheme.{u}) (v : U ⟶ Y) (z : U),
        r (Points.map (yoneda.map v) (schemePoint U z)) = v z := by
      intro U v z
      simp only [r, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk, Points.lift_mk]
      simp
    have hcont : Continuous r := by
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      obtain ⟨v, rfl⟩ := yoneda.map_surjective u
      have : (r ∘ fun y => Points.map (yoneda.map v) (schemePoint U y)) = v.base :=
        funext fun z => hr U v z
      rw [this]; exact v.base.hom.continuous
    have hcont' : Continuous (schemePoint Y) := by
      have : (fun y => Points.map (𝟙 (yoneda.obj Y)) (schemePoint Y y)) = schemePoint Y :=
        funext fun y => pointsMap_id _ _
      exact this ▸ continuous_iSup_rng (i := Y) (continuous_iSup_rng (i := 𝟙 _)
        continuous_coinduced_rng)
    have hleft : ∀ y, r (schemePoint Y y) = y := fun y => by
      have := hr Y (𝟙 Y) y
      rwa [yoneda.map_id, pointsMap_id] at this
    have hright : ∀ x, schemePoint Y (r x) = x := by
      refine Points.ind fun a => ?_
      obtain ⟨y, k, hk⟩ := hres a.isSpecOfField a.x
      have hy : (show a.S ⟶ Y from a.x) (pt a) = y := by
        rw [← hk, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
      simp only [r, Points.lift_mk]
      rw [hy, HodgeAtoms.Stack.schemePoint_eq]
      exact (Points.sound ⟨a.S, a.isSpecOfField, 𝟙 _, k, by
        change 𝟙 _ ≫ a.x = k ≫ Y.fromSpecResidueField y
        rw [hk, Category.id_comp]⟩).symm
    exact (Homeomorph.mk ⟨schemePoint Y, r, hleft, hright⟩ hcont' hcont).isHomeomorph
  have spMk : ∀ {Y : Scheme.{u}} (a : FieldPoint (yoneda.obj Y)) (s : a.S),
      schemePoint Y ((show a.S ⟶ Y from a.x) s) = Points.mk a := by
    intro Y a s
    obtain ⟨y, k, hk⟩ := hres a.isSpecOfField a.x
    have hy : (show a.S ⟶ Y from a.x) s = y := by
      rw [← hk, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    rw [hy, HodgeAtoms.Stack.schemePoint_eq]
    exact (Points.sound ⟨a.S, a.isSpecOfField, 𝟙 _, k, by
      change 𝟙 _ ≫ a.x = k ≫ Y.fromSpecResidueField y
      rw [hk, Category.id_comp]⟩).symm
  have spMap : ∀ {U Y : Scheme.{u}} (v : U ⟶ Y) (z : U),
      Points.map (yoneda.map v) (schemePoint U z) = schemePoint Y (v z) := by
    intro U Y v z
    have := spMk (Y := Y) ⟨Spec (U.residueField z),
      ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      U.fromSpecResidueField z ≫ v⟩
      (default : Spec (U.residueField z))
    have hz : (U.fromSpecResidueField z) (default : Spec (U.residueField z)) = z :=
      Scheme.fromSpecResidueField_apply _ _
    simp only [Scheme.Hom.comp_apply] at this
    rw [hz] at this
    rw [this, HodgeAtoms.Stack.schemePoint_eq, Points.map_mk]
    rfl
  have hsnd : ∀ {X T T' : Scheme.{u}} (g : X ⟶ T) (s : T' ⟶ T),
      IsClosedMap (Points.map (pullback.snd (yoneda.map g) (yoneda.map s))) ↔
        IsClosedMap (pullback.snd g s) := by
    intro X T T' g s
    let e := PreservesPullback.iso yoneda g s
    let H₁ : (pullback g s : Scheme.{u}) ≃ₜ Points (pullback (yoneda.map g) (yoneda.map s)) :=
      ((spHomeo _).homeomorph).trans ((pointsMap_isHomeomorph e.hom).homeomorph)
    let H₂ : T' ≃ₜ Points (yoneda.obj T') := (spHomeo _).homeomorph
    refine isClosedMap_iff_of_comm H₁ H₂ (funext fun z => ?_)
    simp only [Function.comp_apply, H₁, H₂, Homeomorph.trans_apply,
      IsHomeomorph.homeomorph_apply]
    rw [← pointsMap_comp, PreservesPullback.iso_hom_snd, spMap]
  have hcpt : ∀ {X T S : Scheme.{u}} (g : X ⟶ T) (s : S ⟶ T),
      CompactSpace (Points (pullback (yoneda.map g) (yoneda.map s))) ↔
        CompactSpace (pullback g s : Scheme.{u}) := by
    intro X T S g s
    let e := PreservesPullback.iso yoneda g s
    let H : (pullback g s : Scheme.{u}) ≃ₜ Points (pullback (yoneda.map g) (yoneda.map s)) :=
      ((spHomeo _).homeomorph).trans ((pointsMap_isHomeomorph e.hom).homeomorph)
    exact ⟨fun _ => H.symm.compactSpace, fun _ => H.compactSpace⟩
  -- Clause 7: quasi-compactness, tested on affine opens of the target.
  have hqc : ∀ {X T : Scheme.{u}} (g : X ⟶ T), IsQuasiCompactHom (yoneda.map g) ↔
      QuasiCompact g := by
    intro X T g
    change (∀ (V : Scheme.{u}) (_ : IsAffine V) (s : V ⟶ T), _) ↔ _
    simp only [hcpt]
    constructor
    · intro H
      rw [quasiCompact_iff_forall_isAffineOpen]
      intro U hU
      have : CompactSpace (pullback g U.ι : Scheme.{u}) := H U hU U.ι
      have h := IsOpenImmersion.range_pullbackFst U.ι g
      rw [Scheme.Opens.opensRange_ι] at h
      rw [← h]
      exact isCompact_range (pullback.fst g U.ι).continuous
    · intro hg V hV s
      exact QuasiCompact.compactSpace_of_compactSpace (pullback.snd g s)
  -- Clause 8: universal closedness, tested on base changes along schemes.
  have huc : ∀ {X T : Scheme.{u}} (g : X ⟶ T), IsUniversallyClosedHom (yoneda.map g) ↔
      UniversallyClosed g := by
    intro X T g
    change (∀ (T' : Scheme.{u}) (s : T' ⟶ T), _) ↔ _
    simp only [hsnd]
    constructor
    · intro H
      rw [universallyClosed_eq]
      refine MorphismProperty.universally_mk' _ _ fun {T₀} f _ => ?_
      have h := H T₀ f
      change IsClosedMap (pullback.fst f g)
      rw [← pullbackSymmetry_hom_comp_snd]
      refine (isClosedMap_iff_of_comm (Scheme.homeoOfIso (pullbackSymmetry f g)).symm
        (Homeomorph.refl _) (f' := pullback.snd g f) (funext fun z => ?_)).2 h
      change ((pullbackSymmetry f g).hom ≫ pullback.snd g f)
        ((pullbackSymmetry f g).inv z) = pullback.snd g f z
      rw [← Scheme.Hom.comp_apply (pullbackSymmetry f g).inv, Iso.inv_hom_id_assoc]
    · intro hg T' s
      exact (pullback.snd g s).isClosedMap
  -- Clause 9 from clauses 5–8 and `isProper_iff`.
  have h5 := hclause (P := @LocallyOfFiniteType) (by tauto) g
  refine ⟨hclause (by tauto) g, hclause (by tauto) g, hclause (by tauto) g,
    hclause (by tauto) g, h5, hsep g, hqc g, huc g, ?_⟩
  rw [IsProperHom, hsep, hqc, h5, huc, isProper_iff]
  constructor
  · rintro ⟨h1, ⟨-, h3⟩, h4⟩; exact ⟨h1, h4, h3⟩
  · rintro ⟨h1, h4, h3⟩; exact ⟨h1, ⟨inferInstance, h3⟩, h4⟩

/-- Stability under base change along morphisms of schemes `T' ⟶ T`. -/
@[blueprint "def.stack_layer.users.prestable_curves.smooth_artin_stack_definition.space_base_change"]
theorem space_base_change {P : BaseHomProperty.{u}} (hP : IsSpaceProperty P)
    {X : SchemePresheaf.{u}} {T : Scheme.{u}}
    {q : X ⟶ yoneda.obj T} (hq : P q) {T' : Scheme.{u}} (s : T' ⟶ T) :
    P (pullback.snd q (yoneda.map s)) := by
  have hsomeBC : ∀ {Q : MorphismProperty Scheme.{u}} [Q.IsStableUnderBaseChange],
      HoldsViaSome Q q → HoldsViaSome Q (pullback.snd q (yoneda.map s)) := by
    intro Q _ hf
    obtain ⟨π, hprop⟩ := hf
    obtain ⟨g, hg⟩ := yoneda.map_surjective (π.a ≫ q)
    let A' := pullback q (yoneda.map s)
    let e₁ : yoneda.obj (pullback g s) ≅ pullback (yoneda.map g) (yoneda.map s) :=
      PreservesPullback.iso yoneda g s
    let e₂ : pullback (π.a ≫ q) (yoneda.map s) ≅
        pullback π.a (pullback.fst q (yoneda.map s)) :=
      (pullbackRightPullbackFstIso q (yoneda.map s) π.a).symm
    let e : yoneda.obj (pullback g s) ≅ pullback π.a (pullback.fst q (yoneda.map s)) :=
      e₁ ≪≫ pullback.congrHom hg rfl ≪≫ e₂
    let p' : yoneda.obj (pullback g s) ⟶ A' :=
      e.hom ≫ pullback.snd π.a (pullback.fst q (yoneda.map s))
    let u' : yoneda.obj (pullback g s) ⟶ yoneda.obj π.U :=
      e.hom ≫ pullback.fst π.a (pullback.fst q (yoneda.map s))
    have hpull : IsPullback u' p' π.a (pullback.fst q (yoneda.map s)) := by
      refine IsPullback.of_iso_pullback
        ⟨by simpa [u', p', Category.assoc] using
          (pullback.condition (f := π.a) (g := pullback.fst q (yoneda.map s)))⟩ e rfl rfl
    have hpEtale : MorphismProperty.presheaf @Etale p' :=
      (MorphismProperty.relative_isStableUnderBaseChange (P := @Etale) (F := yoneda)).of_isPullback
        hpull π.isEtaleAtlas.etale
    have hpSurj : MorphismProperty.presheaf @Surjective p' :=
      (MorphismProperty.relative_isStableUnderBaseChange (P := @Surjective)
        (F := yoneda)).of_isPullback hpull π.isEtaleAtlas.surjective
    have hgQ : Q g := by
      rw [← hg] at hprop
      simpa using hprop
    have hschemeBC : Q (pullback.snd g s) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback g s) hgQ
    have hcong : (pullback.congrHom hg rfl).hom ≫ pullback.snd (π.a ≫ q) (yoneda.map s) =
        pullback.snd (yoneda.map g) (yoneda.map s) := by
      simp [pullback.congrHom, pullback.map]
    have hcomp : p' ≫ pullback.snd q (yoneda.map s) = yoneda.map (pullback.snd g s) := by
      calc
        p' ≫ pullback.snd q (yoneda.map s) =
            e₁.hom ≫ (pullback.congrHom hg rfl).hom ≫
              pullback.snd (π.a ≫ q) (yoneda.map s) := by
          simp [p', e, e₁, e₂, Category.assoc, pullbackRightPullbackFstIso_inv_snd_snd]
        _ = e₁.hom ≫ pullback.snd (yoneda.map g) (yoneda.map s) := by
          rw [hcong]
        _ = yoneda.map (pullback.snd g s) := by
          exact PreservesPullback.iso_hom_snd yoneda g s
    refine ⟨⟨pullback g s, p', ⟨hpEtale, hpSurj⟩⟩, ?_⟩
    simpa [hcomp] using hschemeBC
  have hsepBC : IsSeparatedHom q → IsSeparatedHom (pullback.snd q (yoneda.map s)) := by
    intro hs
    let D : MorphismProperty SchemePresheaf.{u} := MorphismProperty.presheaf @IsClosedImmersion
    have hD : D.IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (P := @IsClosedImmersion) (F := yoneda)
    have hDdiag : D.diagonal.IsStableUnderBaseChange := inferInstance
    change D.diagonal q at hs
    change D.diagonal (pullback.snd q (yoneda.map s))
    exact hDdiag.of_isPullback (IsPullback.of_hasPullback q (yoneda.map s)) hs
  have hqcBC : IsQuasiCompactHom q →
      IsQuasiCompactHom (pullback.snd q (yoneda.map s)) := by
    intro hqc
    change ∀ (V : Scheme.{u}) (_ : IsAffine V) (t : V ⟶ T'),
      CompactSpace (Points (pullback (pullback.snd q (yoneda.map s)) (yoneda.map t)))
    intro V hV t
    have e : pullback (pullback.snd q (yoneda.map s)) (yoneda.map t) ≅
        pullback q (yoneda.map (t ≫ s)) := by
      simpa only [Functor.map_comp] using
        (pullbackLeftPullbackSndIso q (yoneda.map s) (yoneda.map t))
    have hcompact : CompactSpace (Points (pullback q (yoneda.map (t ≫ s)))) :=
      hqc V hV (t ≫ s)
    let H := (pointsMap_isHomeomorph e.hom).homeomorph
    exact H.symm.compactSpace
  have hucBC : IsUniversallyClosedHom q →
      IsUniversallyClosedHom (pullback.snd q (yoneda.map s)) := by
    intro huc
    change ∀ (V : Scheme.{u}) (t : V ⟶ T'),
      IsClosedMap (Points.map (pullback.snd (pullback.snd q (yoneda.map s)) (yoneda.map t)))
    intro V t
    have hmap : yoneda.map t ≫ yoneda.map s = yoneda.map (t ≫ s) := by simp
    let e₀ := pullbackLeftPullbackSndIso q (yoneda.map s) (yoneda.map t)
    let e := e₀ ≪≫ pullback.congrHom rfl hmap
    have heq : e.hom ≫ pullback.snd q (yoneda.map (t ≫ s)) =
        pullback.snd (pullback.snd q (yoneda.map s)) (yoneda.map t) := by
      calc
        e.hom ≫ pullback.snd q (yoneda.map (t ≫ s)) =
            e₀.hom ≫ (pullback.congrHom rfl hmap).hom ≫
              pullback.snd q (yoneda.map (t ≫ s)) := rfl
        _ = e₀.hom ≫ pullback.snd q (yoneda.map t ≫ yoneda.map s) := by
          simp [pullback.congrHom, pullback.map]
        _ = pullback.snd (pullback.snd q (yoneda.map s)) (yoneda.map t) :=
          pullbackLeftPullbackSndIso_hom_snd q (yoneda.map s) (yoneda.map t)
    have hclosed : IsClosedMap (Points.map (pullback.snd q (yoneda.map (t ≫ s)))) :=
      huc V (t ≫ s)
    have hcomp : Points.map (pullback.snd q (yoneda.map (t ≫ s))) ∘ Points.map e.hom =
        Points.map (pullback.snd (pullback.snd q (yoneda.map s)) (yoneda.map t)) := by
      funext x
      change Points.map (pullback.snd q (yoneda.map (t ≫ s))) (Points.map e.hom x) = _
      rw [← pointsMap_comp, heq]
    rw [← hcomp]
    exact hclosed.comp (pointsMap_isHomeomorph e.hom).homeomorph.isClosedMap
  rcases hP with hsm | hsurj | hflat | hlfp | hlft | hsep | hqc | huc | hproper
  · subst P; exact hsomeBC hq
  · subst P; exact hsomeBC hq
  · subst P; exact hsomeBC hq
  · subst P; exact hsomeBC hq
  · subst P; exact hsomeBC hq
  · subst P; exact hsepBC hq
  · subst P; exact hqcBC hq
  · subst P; exact hucBC hq
  · subst P
    change IsSeparatedHom q ∧ (IsQuasiCompactHom q ∧
      HoldsViaSome @LocallyOfFiniteType q) ∧ IsUniversallyClosedHom q at hq
    rcases hq with ⟨hsep, ⟨hqc, hlft⟩, huc⟩
    exact ⟨hsepBC hsep, ⟨hqcBC hqc, hsomeBC hlft⟩, hucBC huc⟩

end HodgeAtoms.Stack
