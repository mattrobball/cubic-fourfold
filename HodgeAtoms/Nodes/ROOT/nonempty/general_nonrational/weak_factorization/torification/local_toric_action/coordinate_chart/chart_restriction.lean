module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.cartesian_neighborhood.cartesian_over_open
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Restriction of an action with an affine good quotient `π : W → Q` to the inverse image of an
affine open `O` of `Q`, with a point of `W` over `O`: the restricted action and quotient, presented
by open immersions. -/
theorem exists_affine_restriction {S : Scheme.{u}} [Nonempty S] (G : Over S) [GrpObj G]
    (W Q : Over S) [IsIntegral W.left] [LocallyOfFiniteType W.hom] [IsIntegral Q.left]
    [LocallyOfFiniteType Q.hom] [actW : ModObj G W] (π : W ⟶ Q)
    (hπ : actW.smul ≫ π = snd G W ≫ π) (hgood : affineGoodQuotient G W Q actW π hπ)
    (O : Q.left.Opens) (hO : IsAffineOpen O) (p : 𝟙_ (Over S) ⟶ W)
    (hp : Set.range (p ≫ π).left.base ⊆ (O : Set Q.left)) :
    ∃ (V Q' : Over S) (_ : IsAffine V.left) (_ : IsIntegral V.left)
      (_ : LocallyOfFiniteType V.hom) (_ : IsAffine Q'.left) (_ : IsIntegral Q'.left)
      (_ : LocallyOfFiniteType Q'.hom) (actV : ModObj G V) (i : V ⟶ W) (j : Q' ⟶ Q) (π' : V ⟶ Q')
      (hπ' : actV.smul ≫ π' = snd G V ≫ π') (p' : 𝟙_ (Over S) ⟶ V),
      affineGoodQuotient G V Q' actV π' hπ' ∧ IsModHom G i ∧ IsOpenImmersion i.left ∧
      IsOpenImmersion j.left ∧ Set.range j.left.base = (O : Set Q.left) ∧ π' ≫ j = i ≫ π ∧
      IsPullback i.left π'.left π.left j.left ∧ p' ≫ i = p := by
  obtain ⟨actV, i, j, π', hπ', hi, hj, hmod, hcompat, hπ'left, -⟩ :=
    modObjRestrict_openPreimage G W Q actW π hπ O
  have hgood' := affineGoodQuotient_restrict_preimage G W Q actW π hπ hgood O hO actV i hi j hj
    π' hπ' hmod hcompat hπ'left
  have : IsAffineHom π.left := hgood.1
  have hpr : Set.range p.left ⊆ Set.range i.left := by
    rw [hi]
    change _ ⊆ Set.range (π.left ⁻¹ᵁ O).ι
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact hp ⟨t, rfl⟩
  have oi : IsOpenImmersion i.left := by
    rw [hi]
    infer_instance
  have oj : IsOpenImmersion j.left := by
    rw [hj]
    infer_instance
  obtain ⟨s⟩ : Nonempty S := inferInstance
  have hne : Nonempty (π.left ⁻¹ᵁ O).toScheme := ⟨⟨p.left s, hp ⟨s, rfl⟩⟩⟩
  have hne' : Nonempty O.toScheme := ⟨⟨π.left (p.left s), hp ⟨s, rfl⟩⟩⟩
  have hIV : AlgebraicGeometry.IsIntegral (π.left ⁻¹ᵁ O).toScheme :=
    isIntegral_of_isOpenImmersion (π.left ⁻¹ᵁ O).ι
  have hIO : AlgebraicGeometry.IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  refine ⟨Over.mk ((π.left ⁻¹ᵁ O).ι ≫ W.hom), Over.mk (O.ι ≫ Q.hom), hO.preimage π.left, hIV,
    inferInstanceAs (LocallyOfFiniteType ((π.left ⁻¹ᵁ O).ι ≫ W.hom)), hO, hIO,
    inferInstanceAs (LocallyOfFiniteType (O.ι ≫ Q.hom)), actV, i, j, π', hπ',
    Over.homMk (IsOpenImmersion.lift i.left p.left hpr) (by
      rw [← Over.w i, IsOpenImmersion.lift_fac_assoc, Over.w p]), hgood', hmod, oi, oj, ?_,
    hcompat, ?_, ?_⟩
  · rw [hj]
    exact Scheme.Opens.range_ι O
  · rw [hi, hj, hπ'left]
    exact (isPullback_morphismRestrict π.left O).flip
  · apply Over.OverMorphism.ext
    exact IsOpenImmersion.lift_fac _ _ _

/-- A translation does not change the image in an invariant quotient. -/
theorem translation_hom_comp_invariant {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (W Q : Over S) [actW : ModObj G W] (π : W ⟶ Q) (hπ : actW.smul ≫ π = snd G W ≫ π)
    (t : 𝟙_ (Over S) ⟶ G) : (TauCeti.translation W t).hom ≫ π = π := by
  have h1 : (TauCeti.translation W t).hom = lift (toUnit W ≫ t) (𝟙 W) ≫ actW.smul := by
    rw [← Category.id_comp (TauCeti.translation W t).hom, TauCeti.comp_translation_hom,
      Hom.smul_def]
  rw [h1, Category.assoc, hπ, ← Category.assoc, lift_snd, Category.id_comp]

/-- Let `π : V → Q` be an invariant morphism which over a nonempty open `U` of `Q` is the base
change of a morphism `qY : Y → QY` along `U → QY`, by a morphism `φ : V → Y`. A translation of `V`
which `φ` does not see is trivial over `U`; so, if `V` is an equivariant open subscheme of an
integral separated scheme `W`, the translation of `W` is trivial. -/
theorem translation_eq_of_chart {S : Scheme.{u}} (G : Over S) [GrpObj G] (W V Q : Over S)
    [IsIntegral W.left] [IsSeparated W.hom] [ModObj G W] [actV : ModObj G V] (i : V ⟶ W)
    [IsModHom G i] [IsOpenImmersion i.left] (π : V ⟶ Q) (hπ : actV.smul ≫ π = snd G V ≫ π)
    {Y QY : Scheme.{u}} (φ : V.left ⟶ Y) (qY : Y ⟶ QY) (U : Q.left.Opens) (g : U.toScheme ⟶ QY)
    (hP : IsPullback ((π.left ⁻¹ᵁ U).ι ≫ φ) (π.left ∣_ U) qY g)
    [Nonempty (π.left ⁻¹ᵁ U).toScheme] (t : 𝟙_ (Over S) ⟶ G)
    (ht : (TauCeti.translation V t).hom.left ≫ φ = φ) : (TauCeti.translation W t).hom = 𝟙 W := by
  let inc := (π.left ⁻¹ᵁ U).ι
  let τ := (TauCeti.translation V t).hom.left
  have hτ : τ ≫ π.left = π.left :=
    congrArg CommaMorphism.left (translation_hom_comp_invariant G V Q π hπ t)
  have hr : Set.range (inc ≫ τ) ⊆ Set.range inc := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change π.left (τ x.1) ∈ U
    rw [← Scheme.Hom.comp_apply, hτ]
    exact x.2
  let r := IsOpenImmersion.lift inc (inc ≫ τ) hr
  have hrι : r ≫ inc = inc ≫ τ := IsOpenImmersion.lift_fac _ _ _
  have hid : r = 𝟙 _ := by
    refine hP.hom_ext ?_ ?_
    · rw [← Category.assoc, hrι, Category.assoc, ht, Category.id_comp]
    · rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, hrι, Category.assoc, hτ, Category.id_comp]
  have hι : inc ≫ τ = inc := by rw [← hrι, hid, Category.id_comp]
  have h1 : (inc ≫ i.left) ≫ (TauCeti.translation W t).hom.left = (inc ≫ i.left) ≫ 𝟙 W.left := by
    have h2 : τ ≫ i.left = i.left ≫ (TauCeti.translation W t).hom.left :=
      congrArg CommaMorphism.left (TauCeti.translation_hom_comp t i)
    rw [Category.assoc, ← h2, ← Category.assoc, hι, Category.comp_id]
  have hdom : IsDominant (inc ≫ i.left) := by
    have h3 : (Set.range (inc ≫ i.left)).Nonempty := Set.range_nonempty _
    exact ⟨(inc ≫ i.left).isOpenEmbedding.isOpen_range.dense h3⟩
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated W.hom
    ((Over.w _).trans (Category.id_comp _).symm) (inc ≫ i.left) h1

/-- Transport of a chart along open immersions. Let `i : V → W` and `j : Q' → Q` be open immersions
with `V` the inverse image of `Q'` under `π : W → Q`, and `U` an open of `Q'` over which
`π' : V → Q'` is the base change of `qY : Y → QY`. Then `π` over the image `O` of `U` in `Q` is the
base change of `qY` as well, by morphisms that factor through `V` and `Q'`. -/
theorem exists_chart_over_image {W Q V Q' Y QY : Scheme.{u}} {π : W ⟶ Q} {π' : V ⟶ Q'} {i : V ⟶ W}
    {j : Q' ⟶ Q} [IsOpenImmersion j] (h : IsPullback i π' π j) {φ : V ⟶ Y} {g : Q' ⟶ QY}
    {qY : Y ⟶ QY} (U : Q'.Opens) (hP : IsPullback ((π' ⁻¹ᵁ U).ι ≫ φ) (π' ∣_ U) qY (U.ι ≫ g))
    [Etale (U.ι ≫ g)] :
    ∃ (f : (π ⁻¹ᵁ (j ''ᵁ U)).toScheme ⟶ V) (e : (j ''ᵁ U).toScheme ⟶ Q'),
      f ≫ i = (π ⁻¹ᵁ (j ''ᵁ U)).ι ∧ e ≫ j = (j ''ᵁ U).ι ∧ Etale (e ≫ g) ∧ Etale (f ≫ φ) ∧
      IsPullback (f ≫ φ) (π ∣_ (j ''ᵁ U)) qY (e ≫ g) := by
  let O := j ''ᵁ U
  have hr : Set.range O.ι ⊆ Set.range j := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  let e := IsOpenImmersion.lift j O.ι hr
  have he : e ≫ j = O.ι := IsOpenImmersion.lift_fac _ _ _
  have heU : Set.range e ⊆ (U : Set Q') := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := x.2
    have h1 : j (e x) = j y := by
      rw [← Scheme.Hom.comp_apply, he]
      exact hyx.symm
    exact j.isOpenEmbedding.injective h1 ▸ hy
  have hw : (π ⁻¹ᵁ O).ι ≫ π = ((π ∣_ O) ≫ e) ≫ j := by
    rw [Category.assoc, he, morphismRestrict_ι]
  let f := h.lift (π ⁻¹ᵁ O).ι ((π ∣_ O) ≫ e) hw
  have hf : f ≫ i = (π ⁻¹ᵁ O).ι := h.lift_fst _ _ _
  have hf' : f ≫ π' = (π ∣_ O) ≫ e := h.lift_snd _ _ _
  have hbig : IsPullback (f ≫ i) (π ∣_ O) π (e ≫ j) := by
    rw [hf, he]
    exact (isPullback_morphismRestrict π O).flip
  have hsq : IsPullback f (π ∣_ O) π' e := IsPullback.of_right hbig hf' h
  have hfin := isPullback_comp_of_range_subset hP hsq heU
  have hU : Set.range e ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact heU
  have hoe : IsOpenImmersion e := by
    have : IsOpenImmersion (e ≫ j) := by
      rw [he]
      infer_instance
    exact IsOpenImmersion.of_comp e j
  have hlift : IsOpenImmersion.lift U.ι e hU ≫ U.ι = e := IsOpenImmersion.lift_fac _ _ _
  have hopen : IsOpenImmersion (IsOpenImmersion.lift U.ι e hU) := by
    have : IsOpenImmersion (IsOpenImmersion.lift U.ι e hU ≫ U.ι) := by
      rw [hlift]
      exact hoe
    exact IsOpenImmersion.of_comp _ U.ι
  have heg : Etale (e ≫ g) := by
    rw [← hlift, Category.assoc]
    infer_instance
  exact ⟨f, e, hf, he, heg, MorphismProperty.of_isPullback hfin.flip heg, hfin⟩

end HodgeAtoms
