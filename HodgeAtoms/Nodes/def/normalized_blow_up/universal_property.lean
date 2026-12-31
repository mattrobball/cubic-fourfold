module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import Hironaka.Scheme.IdealSheaf.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.normal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge
import Hironaka.Resolution.Algebraic.Kol07.RefineFamily
import Hironaka.Scheme.BlowUp.BlowUpMap
import Hironaka.Scheme.BlowUp.Glue.BlowUp
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.Glue.Trivial
import Hironaka.Scheme.IdealSheaf.Invertible
import Mathlib.AlgebraicGeometry.FunctionField
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.NormalProperModel.Basic
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalHomeomorphism
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty

/-!
# The universal property of the normalized blow-up for dominant morphisms from normal schemes
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

universe u

/-- The generic point of an integral scheme does not lie in the support of an invertible ideal
sheaf. -/
theorem genericPoint_notMem_support_of_isInvertible {X : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} (hI : I.IsInvertible) : genericPoint X ∉ I.support := by
  obtain ⟨g, hg, hs⟩ :=
    Scheme.IdealSheafData.IsInvertible.exists_ne_zero_stalkIdeal_eq_span hI (genericPoint X)
  apply Hironaka.Sequence.notMem_support_of_stalkIdeal_eq_top
  rw [hs]
  have h : ∀ a : X.functionField, a ≠ 0 → IsUnit a := fun a ha => isUnit_iff_ne_zero.mpr ha
  exact Ideal.span_singleton_eq_top.mpr (h g hg)

/-- Two normalized blow-ups of an integral scheme along the same ideal are isomorphic over it. -/
theorem IsNormalizedBlowUp.exists_iso {X X₁ X₂ : Scheme.{u}} [IsIntegral X]
    {I : X.IdealSheafData} {f₁ : X₁ ⟶ X} {f₂ : X₂ ⟶ X} (h₁ : IsNormalizedBlowUp I f₁)
    (h₂ : IsNormalizedBlowUp I f₂) : ∃ φ : X₁ ≅ X₂, φ.hom ≫ f₂ = f₁ := by
  have hblow := h₁.isIntegral_blowUp
  obtain ⟨hi₁, hc₁, ν₁, hν₁, hb₁, hf₁⟩ := (isNormalizedBlowUp_iff I f₁).mp h₁
  obtain ⟨hi₂, hc₂, ν₂, hν₂, hb₂, hf₂⟩ := (isNormalizedBlowUp_iff I f₂).mp h₂
  have hn₁ : Stacks.AlgebraicGeometry.IsNormal X₁ := ⟨fun _ => inferInstance, hc₁⟩
  have hn₂ : Stacks.AlgebraicGeometry.IsNormal X₂ := ⟨fun _ => inferInstance, hc₂⟩
  have hgen : ∀ {X₃ : Scheme.{u}} [IsIntegral X₃] (ν : X₃ ⟶ I.blowUp),
      Stacks.AlgebraicGeometry.IsBirational ν →
        ∀ η ∈ genericPoints X₃, ν η ∈ genericPoints I.blowUp := fun ν hb η hη => by
    have h := isDominant_of_isBirational ν hb
    exact map_mem_genericPoints_of_isDominant ν hη
  obtain ⟨a, ha, -⟩ := existsUnique_lift_of_isIntegralHom_of_isBirational ν₂ hb₂ ν₁ (hgen ν₁ hb₁)
  obtain ⟨b, hb, -⟩ := existsUnique_lift_of_isIntegralHom_of_isBirational ν₁ hb₁ ν₂ (hgen ν₂ hb₂)
  have ha' : a ≫ ν₂ = ν₁ := ha
  have hb' : b ≫ ν₁ = ν₂ := hb
  have hab : a ≫ b = 𝟙 X₁ :=
    (existsUnique_lift_of_isIntegralHom_of_isBirational ν₁ hb₁ ν₁ (hgen ν₁ hb₁)).unique
      (show (a ≫ b) ≫ ν₁ = ν₁ by rw [Category.assoc, hb', ha']) (Category.id_comp ν₁)
  have hba : b ≫ a = 𝟙 X₂ :=
    (existsUnique_lift_of_isIntegralHom_of_isBirational ν₂ hb₂ ν₂ (hgen ν₂ hb₂)).unique
      (show (b ≫ a) ≫ ν₂ = ν₂ by rw [Category.assoc, ha', hb']) (Category.id_comp ν₂)
  exact ⟨⟨a, b, hab, hba⟩, by rw [← hf₁, ← hf₂, ← Category.assoc, ha']⟩

/-- A dominant morphism from a normal integral scheme that pulls the ideal back to an invertible
ideal factors through the normalized blow-up. -/
theorem IsNormalizedBlowUp.exists_lift {X X' Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (hZ : ∀ z : Z, IsIntegrallyClosed (Z.presheaf.stalk z)) {I : X.IdealSheafData} {f : X' ⟶ X}
    (hf : IsNormalizedBlowUp I f) (g : Z ⟶ X) [IsDominant g] (hg : (I.comap g).IsInvertible) :
    ∃ h : Z ⟶ X', h ≫ f = g := by
  have hblow := hf.isIntegral_blowUp
  obtain ⟨hint, hcl, ν, hν, hbir, hfac⟩ := (isNormalizedBlowUp_iff I f).mp hf
  have hn : Stacks.AlgebraicGeometry.IsNormal X' := ⟨fun _ => inferInstance, hcl⟩
  have hnZ : Stacks.AlgebraicGeometry.IsNormal Z := ⟨fun _ => inferInstance, hZ⟩
  let l : Z ⟶ I.blowUp := Scheme.IdealSheafData.blowUp.lift I g hg
  have hl : l ≫ I.blowUpπ = g := Scheme.IdealSheafData.blowUp.lift_π I g hg
  -- the generic point of `Z` maps to a point outside the support
  have hηX : g (genericPoint Z) = genericPoint X := by
    have h := map_mem_genericPoints_of_isDominant g
      (show genericPoint Z ∈ genericPoints Z by simp [genericPoints_eq_singleton])
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using h
  have hηU : genericPoint X ∈ I.support.compl := by
    intro h
    have h1 := genericPoint_notMem_support_of_isInvertible hg
    rw [Scheme.IdealSheafData.support_comap] at h1
    refine h1 ?_
    change g (genericPoint Z) ∈ I.support
    rw [hηX]
    exact h
  have hiso : IsIso (I.blowUpπ ∣_ I.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  have ha : I.blowUpπ (l (genericPoint Z)) = genericPoint X := by
    rw [← Scheme.Hom.comp_apply, hl, hηX]
  have hb : I.blowUpπ (genericPoint I.blowUp) = genericPoint X := by
    have h1 : genericPoint I.blowUp ⤳ l (genericPoint Z) :=
      (genericPoint_spec I.blowUp).specializes (Set.mem_univ _)
    have h2 := h1.map I.blowUpπ.continuous
    rw [ha] at h2
    exact (h2.antisymm ((genericPoint_spec X).specializes (Set.mem_univ _))).eq
  have hηl : l (genericPoint Z) = genericPoint I.blowUp := by
    have ha' : l (genericPoint Z) ∈ I.blowUpπ ⁻¹ᵁ I.support.compl := by
      change I.blowUpπ (l (genericPoint Z)) ∈ I.support.compl
      rw [ha]
      exact hηU
    have hb' : genericPoint I.blowUp ∈ I.blowUpπ ⁻¹ᵁ I.support.compl := by
      change I.blowUpπ (genericPoint I.blowUp) ∈ I.support.compl
      rw [hb]
      exact hηU
    have h1 : (I.blowUpπ ∣_ I.support.compl) ⟨_, ha'⟩ =
        (I.blowUpπ ∣_ I.support.compl) ⟨_, hb'⟩ := by
      apply Subtype.ext
      refine (morphismRestrict_base_coe I.blowUpπ _ _).trans
        (Eq.trans ?_ (morphismRestrict_base_coe I.blowUpπ _ _).symm)
      exact ha.trans hb.symm
    exact congrArg Subtype.val
      ((I.blowUpπ ∣_ I.support.compl).isOpenEmbedding.injective h1)
  obtain ⟨h, hh, -⟩ := existsUnique_lift_of_isIntegralHom_of_isBirational ν hbir l (fun η hη => by
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hη ⊢
    rw [hη, hηl])
  have hh' : h ≫ ν = l := hh
  exact ⟨h, by rw [← hfac, ← Category.assoc, hh', hl]⟩

/-- An integral separated scheme locally of finite type over a field has a normalized blow-up along
every ideal whose support is not the whole scheme. -/
theorem exists_isNormalizedBlowUp {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
    (x : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType x] [IsSeparated x]
    {I : X.IdealSheafData} {x₀ : X} (hx₀ : x₀ ∉ I.support) :
    ∃ (X' : Scheme.{u}) (f : X' ⟶ X), IsNormalizedBlowUp I f := by
  have hiso : IsIso (I.blowUpπ ∣_ I.support.compl) :=
    Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
  have hblow : IsIntegral I.blowUp := by
    rcases hironakaIntegralSchemeBlowUpEmptyOrIntegral X I with hE | h
    · exact (hE.false ((inv (I.blowUpπ ∣_ I.support.compl)) ⟨x₀, hx₀⟩).1).elim
    · exact h
  exact ⟨_, _, isNormalizedBlowUp_normalization x I⟩

end HodgeAtoms
