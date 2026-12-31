module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization
public import Hironaka.Scheme.IdealSheaf.Defs
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.BR
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.«def».normalized_blow_up.universal_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.ideal_triple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.equivariant_projective_completion.blowup_last_integral
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.IsoLocus
import Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineTheorem36
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ClassClosure
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36Assembly
import Hironaka.Scheme.BlowUpSequence.Projective
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.RestrictIso
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# The functorial resolution followed by the canonical principalization of an ideal
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

variable {X : Scheme} [X.Over 𝐒] [LocallyOfFiniteType (X ↘ 𝐒)] [QuasiCompact (X ↘ 𝐒)]
  [IsSeparated (X ↘ 𝐒)] [AlgebraicGeometry.IsIntegral X]

/-- The functorial resolution of an integral complex variety is a smooth integral variety, proper
over the given one and isomorphic to it over its smooth locus. -/
theorem functorialResolution_properties :
    AlgebraicGeometry.IsIntegral ((Hironaka.Resolution.BRFunctor ℂ).seq X).last ∧
      IsProper ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ∧
      Smooth (((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ≫ (X ↘ 𝐒)) ∧
      IsIso (((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ∣_ (X ↘ 𝐒).smoothLocus) := by
  have hX : X.IsReducedEquidimensional ℂ :=
    Hironaka.Resolution.isReducedEquidimensional_of_isIntegral X
  have hiso := Hironaka.Resolution.BR_isIso_over_smoothLocus_of_class X hX
  have hsm := Hironaka.Resolution.BR_smooth_last_of_class X hX
  have : CompactSpace X := AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace (X ↘ 𝐒)
  have : AlgebraicGeometry.IsNoetherian X :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ 𝐒) }
  have hproj : IsGrothendieckProjective
      ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite :=
    Scheme.BlowUpSequence.isProjective_composite _
  have hη : genericPoint X ∈ (X ↘ 𝐒).smoothLocus :=
    (X ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
  have hne : Nonempty ((Hironaka.Resolution.BRFunctor ℂ).seq X).last :=
    ⟨((inv (((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ∣_ (X ↘ 𝐒).smoothLocus))
      ⟨_, hη⟩).1⟩
  exact ⟨isIntegral_blowUpSequence_last _ _ inferInstance inferInstance hne, inferInstance, hsm,
    hiso⟩

/-- Let `J` be an ideal on an integral complex variety whose support is not everything. Its pullback
to the functorial resolution is the ideal of a triple with empty boundary. -/
theorem exists_triple_functorialResolution {J : X.IdealSheafData} {x₀ : X}
    (hx₀ : x₀ ∉ J.support) :
    ∃ (T : Triple ℂ) (h : T.X.left = ((Hironaka.Resolution.BRFunctor ℂ).seq X).last),
      T.X.hom = eqToHom h ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ≫ (X ↘ 𝐒) ∧
      T.I = (J.comap ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite).comap (eqToHom h) ∧
      T.E = .empty _ := by
  obtain ⟨h1, h2, h3, h4⟩ := functorialResolution_properties (X := X)
  have hη : genericPoint X ∈ (X ↘ 𝐒).smoothLocus :=
    (X ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
  have hηJ : genericPoint X ∉ J.support := fun h =>
    hx₀ (((genericPoint_spec X).specializes (Set.mem_univ x₀)).mem_closed J.support.isClosed h)
  revert h1 h2 h3 h4
  generalize (Hironaka.Resolution.BRFunctor ℂ).seq X = S
  intro h1 h2 h3 h4
  let y : S.last := ((inv (S.composite ∣_ (X ↘ 𝐒).smoothLocus)) ⟨_, hη⟩).1
  have hy : S.composite y = genericPoint X := by
    have h : (inv (S.composite ∣_ (X ↘ 𝐒).smoothLocus) ≫
        (S.composite ⁻¹ᵁ (X ↘ 𝐒).smoothLocus).ι ≫ S.composite) ⟨_, hη⟩ = genericPoint X := by
      rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      rfl
    exact h
  refine exists_triple_of_ideal (S.composite ≫ (X ↘ 𝐒))
    (isNonzeroEverywhere_of_notMem_support (x := y) ?_)
  rw [Scheme.IdealSheafData.support_comap]
  change S.composite y ∉ J.support
  rw [hy]
  exact hηJ

/-- Let `c : S ⟶ X` be a morphism from a scheme isomorphic to that of a triple with empty boundary
whose ideal is the pullback of `J`. If `c` is an isomorphism over an open set `R₀`, then so is the
canonical principalization followed by `c` over every open set contained in `R₀` and disjoint from
the support of `J`. -/
private theorem isIso_restrict_of_comp {Y S : Scheme} (c : S ⟶ Y) {J : Y.IdealSheafData}
    (T : Triple ℂ) (e : T.X.left ≅ S) (hI : T.I = (J.comap c).comap e.hom) (hE : IsEmpty T.E.ι)
    {R₀ : Y.Opens} (R : Y.Opens) (hR : R ≤ R₀) (hJ : ∀ x ∈ R, x ∉ J.support)
    (h4 : IsIso (c ∣_ R₀)) :
    IsIso ((((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫ c) ∣_ R) := by
  have h5 : IsIso (c ∣_ R) :=
    Stacks.RestrictIso.isIso_morphismRestrict_of_le _ hR h4
  have h6 : IsIso (e.hom ∣_ c ⁻¹ᵁ R) := inferInstance
  have hle : e.hom ⁻¹ᵁ c ⁻¹ᵁ R ≤ (T.I.support ⊔ T.E.singularLocus).compl := by
    intro x hx h
    have h' : x ∈ ((T.I.support ⊔ T.E.singularLocus : Closeds T.X.left) : Set T.X.left) := h
    rw [Closeds.coe_sup] at h'
    rcases h' with h' | h'
    · rw [hI, Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap] at h'
      exact hJ _ hx h'
    · have h8 : T.E.singularLocus = ⊥ := by
        simp only [Scheme.DivisorFamily.singularLocus]
        exact iSup_eq_bot.mpr fun i => hE.elim i
      rw [h8] at h'
      exact h'
  have h7 : IsIso ((Hironaka.Sequence.BP T).composite ∣_ e.hom ⁻¹ᵁ c ⁻¹ᵁ R) :=
    Stacks.RestrictIso.isIso_morphismRestrict_of_le _ hle (Hironaka.Sequence.BP_isIso_restrict T)
  rw [morphismRestrict_comp, morphismRestrict_comp]
  have h9 := IsIso.comp_isIso' h7 h6
  exact IsIso.comp_isIso' h9 h5

/-- The functorial resolution followed by the canonical principalization is an isomorphism over every
open set of smooth points outside the support of the ideal. -/
theorem resolution_principalization_isIso_restrict {J : X.IdealSheafData} (T : Triple ℂ)
    (e : T.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq X).last) (hE : IsEmpty T.E.ι)
    (hI : T.I = (J.comap ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite).comap e.hom)
    (R : X.Opens) (hR : R ≤ (X ↘ 𝐒).smoothLocus) (hJ : ∀ x ∈ R, x ∉ J.support) :
    IsIso ((((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
      ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite) ∣_ R) :=
  isIso_restrict_of_comp _ T e hI hE R hR hJ functorialResolution_properties.2.2.2

/-- Let `J` be an ideal on an integral complex variety `X` whose support is not everything. The
functorial resolution of `X` followed by the canonical principalization of the pullback of `J` is a
smooth integral variety, proper over `X`, on which `J` becomes invertible, and it is isomorphic to
`X` over the smooth points outside the support of `J`. -/
theorem resolution_principalization_properties {J : X.IdealSheafData} {x₀ : X}
    (hx₀ : x₀ ∉ J.support) (T : Triple ℂ)
    (e : T.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq X).last)
    (he : e.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ≫ (X ↘ 𝐒) = T.X.hom)
    (hE : IsEmpty T.E.ι)
    (hI : T.I = (J.comap ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite).comap e.hom) :
    AlgebraicGeometry.IsIntegral (Hironaka.Sequence.BP T).last ∧
      IsProper (Hironaka.Sequence.BP T).composite ∧
      Smooth ((((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
        ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite) ≫ (X ↘ 𝐒)) ∧
      (J.comap (((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
        ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite)).IsInvertible ∧
      ∃ R : X.Opens, genericPoint X ∈ R ∧ (∀ x ∈ R, x ∉ J.support) ∧
        IsIso ((((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
          ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite) ∣_ R) := by
  obtain ⟨h1, h2, h3, h4⟩ := functorialResolution_properties (X := X)
  have hη : genericPoint X ∈ (X ↘ 𝐒).smoothLocus :=
    (X ↘ 𝐒).genericPoint_mem_smoothLocus_of_perfectField
  have hηJ : genericPoint X ∉ J.support := fun h =>
    hx₀ (((genericPoint_spec X).specializes (Set.mem_univ x₀)).mem_closed J.support.isClosed h)
  revert h1 h2 h3 h4
  revert e
  generalize (Hironaka.Resolution.BRFunctor ℂ).seq X = S
  intro e he hI h1 h2 h3 h4
  let R : X.Opens := (X ↘ 𝐒).smoothLocus ⊓ J.support.compl
  have hηR : genericPoint X ∈ R := ⟨hη, hηJ⟩
  have hiso := isIso_restrict_of_comp S.composite T e hI hE R inf_le_left (fun x hx => hx.2) h4
  have : Nonempty T.X.left := ⟨e.inv (genericPoint S.last)⟩
  have : AlgebraicGeometry.IsIntegral T.X.left := isIntegral_of_isOpenImmersion e.hom
  have : AlgebraicGeometry.IsNoetherian T.X.left :=
    (T.X.left ↘ Spec (CommRingCat.of ℂ)).isNoetherian_of_field
  have hproj : IsGrothendieckProjective (Hironaka.Sequence.BP T).composite :=
    Scheme.BlowUpSequence.isProjective_composite _
  have hne : Nonempty (Hironaka.Sequence.BP T).last :=
    ⟨((inv ((((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫ S.composite) ∣_ R)) ⟨_, hηR⟩).1⟩
  refine ⟨isIntegral_blowUpSequence_last _ _ inferInstance inferInstance hne, inferInstance, ?_, ?_,
    R, hηR, fun x hx => hx.2, hiso⟩
  · have h10 := Hironaka.Resolution.smooth_composite_BP T
    have h11 : (((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫ S.composite) ≫ (X ↘ 𝐒) =
        (Hironaka.Sequence.BP T).composite ≫ T.X.hom := by
      rw [← he]
      simp only [Category.assoc]
    rw [h11]
    exact h10
  · have h10 := Hironaka.Resolution.isInvertible_comap_composite_BP T
    rwa [hI, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp] at h10

/-- Let `J` be an ideal on an integral complex variety `X` whose support is not everything. The
canonical principalization of the pullback of `J` to the functorial resolution of `X` maps to the
normalized blow-up of `X` along `J`. -/
theorem IsNormalizedBlowUp.exists_lift_principalization {J : X.IdealSheafData} {X' : Scheme}
    {f : X' ⟶ X} (hf : IsNormalizedBlowUp J f) {x₀ : X} (hx₀ : x₀ ∉ J.support) (T : Triple ℂ)
    (e : T.X.left ≅ ((Hironaka.Resolution.BRFunctor ℂ).seq X).last)
    (he : e.hom ≫ ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite ≫ (X ↘ 𝐒) = T.X.hom)
    (hE : IsEmpty T.E.ι)
    (hI : T.I = (J.comap ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite).comap e.hom) :
    ∃ h : (Hironaka.Sequence.BP T).last ⟶ X',
      h ≫ f = ((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
        ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite := by
  obtain ⟨h1, -, h3, h4, R, hR, -, h5⟩ :=
    resolution_principalization_properties hx₀ T e he hE hI
  revert h3 h4 h5
  generalize ((Hironaka.Sequence.BP T).composite ≫ e.hom) ≫
    ((Hironaka.Resolution.BRFunctor ℂ).seq X).composite = g
  intro h3 h4 h5
  have hnormal : TauCeti.AlgebraicGeometry.IsNormalScheme (Hironaka.Sequence.BP T).last := by
    have : TauCeti.AlgebraicGeometry.IsRegular (Hironaka.Sequence.BP T).last :=
      TauCeti.AlgebraicGeometry.IsRegular.of_smooth (target := 𝐒) (g ≫ (X ↘ 𝐒))
    infer_instance
  have hdom : IsDominant g := by
    refine ⟨(R.isOpen.dense ⟨_, hR⟩).mono fun y hy => ?_⟩
    refine ⟨((inv (g ∣_ R)) ⟨y, hy⟩).1, ?_⟩
    have h : (inv (g ∣_ R) ≫ (g ⁻¹ᵁ R).ι ≫ g) ⟨y, hy⟩ = y := by
      rw [← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
      rfl
    exact h
  exact hf.exists_lift hnormal.isIntegrallyClosed_stalk g h4

end HodgeAtoms
