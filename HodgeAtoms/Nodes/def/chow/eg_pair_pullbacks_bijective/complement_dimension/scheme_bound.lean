module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Morphisms.ProperComplementExtension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-! # Dimension of the part of a base change over a closed set

Let `E ⟶ B` be a scheme map which becomes the product `P ×_K V` after a surjective flat base
change `P ⟶ B`, and let `C ⊆ E` be the set whose preimage is `P ×_K (V ∖ U_b)` for an open `U_b`
whose complement has dimension at most `n - c`. Then `C` is closed, it is the image of a closed
subscheme of relative dimension at most `n - c` over `B`, and it is empty when `n < c`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The part of `U ×_B E` over the image of a closed subscheme `Z` of `E` of relative dimension at
most `n` over `B` has dimension at most `dim U + n`. -/
theorem krullDim_preimage_snd_le {K : Type u} [Field K] {U B E Z : Scheme.{u}}
    (s : U ⟶ Spec (CommRingCat.of K)) (hs : LocallyOfFiniteType s) (f : U ⟶ B) (π : E ⟶ B)
    (ι : Z ⟶ E) [AlgebraicGeometry.IsClosedImmersion ι] [LocallyOfFiniteType (ι ≫ π)] (n : ℕ)
    [RelativeDimensionLE n (ι ≫ π)] :
    topologicalKrullDim ((pullback.snd f π).base ⁻¹' Set.range ι.base : Set _) ≤
      topologicalKrullDim U + ((n : ℕ∞) : WithBot ℕ∞) := by
  have h1 : Set.range (pullback.fst (pullback.snd f π) ι).base =
      (pullback.snd f π).base ⁻¹' Set.range ι.base := Scheme.Pullback.range_fst _ _
  have h2 : topologicalKrullDim (Set.range (pullback.fst (pullback.snd f π) ι).base) =
      topologicalKrullDim (pullback (pullback.snd f π) ι : Scheme.{u}) :=
    topologicalKrullDim_range_of_isPreimmersion _
  rw [← h1, h2, (pullbackLeftPullbackSndIso f π
    ι).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  have : IsLocallyNoetherian U := LocallyOfFiniteType.isLocallyNoetherian s
  have : IsLocallyNoetherian (pullback f (ι ≫ π) : Scheme.{u}) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f (ι ≫ π))
  exact topologicalKrullDim_le_add_of_relativeDimensionLE (pullback.fst f (ι ≫ π))

/-- Descent of a closed set and its relative dimension from the product `P ×_K V` to `E`. -/
theorem exists_closedSubscheme_relativeDimensionLE {K : Type u} [Field K] {n c : ℕ}
    (V : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType V.hom] {U_b : Scheme.{u}}
    (ε : U_b ⟶ V.left) [IsOpenImmersion ε]
    (hcod : topologicalKrullDim ((Set.range ε)ᶜ : Set V.left) + (c : WithBot ℕ∞) ≤
      (n : WithBot ℕ∞))
    {B P E : Scheme.{u}} (π : P ⟶ B) [Surjective π] [Flat π] [LocallyOfFinitePresentation π]
    (s : P ⟶ Spec (CommRingCat.of K)) (π_E : E ⟶ B) [LocallyOfFiniteType π_E]
    (cov : pullback s V.hom ⟶ E) (hsq : IsPullback cov (pullback.fst s V.hom) π_E π)
    (C : Set E)
    (hC : cov.base ⁻¹' C = (pullback.snd s V.hom).base ⁻¹' (Set.range ε)ᶜ) :
    ∃ (Z : Scheme.{u}) (ι : Z ⟶ E), AlgebraicGeometry.IsClosedImmersion ι ∧ Set.range ι.base = C ∧
      (n < c → IsEmpty Z) ∧ RelativeDimensionLE (n - c) (ι ≫ π_E) := by
  have hcovF : Flat cov := MorphismProperty.of_isPullback hsq.flip ‹Flat π›
  have hcovS : Surjective cov := MorphismProperty.of_isPullback hsq.flip ‹Surjective π›
  have hcovP : LocallyOfFinitePresentation cov :=
    MorphismProperty.of_isPullback hsq.flip ‹LocallyOfFinitePresentation π›
  have hquot : Topology.IsQuotientMap cov.base :=
    cov.isOpenMap.isQuotientMap cov.continuous cov.surjective
  have hclosed : IsClosed C := by
    rw [← hquot.isClosed_preimage, hC]
    exact ε.isOpenEmbedding.isOpen_range.isClosed_compl.preimage (pullback.snd s V.hom).continuous
  obtain ⟨Z, ι, hι, hrange⟩ :=
    Stacks.AlgebraicGeometry.exists_isClosedImmersion_range_eq C hclosed
  let Ω : E.Opens := ⟨Cᶜ, hclosed.isOpen_compl⟩
  have hΩ : Set.range Ω.ι = Cᶜ := Scheme.Opens.range_ι Ω
  let e : (pullback π_E π : Scheme.{u}) ≅ pullback V.hom s :=
    hsq.isoPullback.symm ≪≫ pullbackSymmetry s V.hom
  have he_snd : e.hom ≫ pullback.snd V.hom s = pullback.snd π_E π := by
    simp [e]
  have he_fst : e.hom ≫ pullback.fst V.hom s = hsq.isoPullback.inv ≫ pullback.snd s V.hom := by
    simp [e]
  have key : ∀ x, (pullback.fst π_E π).base x ∈ Set.range Ω.ι ↔
      (pullback.fst V.hom s).base (e.hom.base x) ∈ Set.range ε := by
    intro x
    have h1 : (pullback.fst π_E π).base x = cov.base (hsq.isoPullback.inv.base x) := by
      rw [← Scheme.Hom.comp_apply, hsq.isoPullback_inv_fst]
    have h2 : (pullback.fst V.hom s).base (e.hom.base x) =
        (pullback.snd s V.hom).base (hsq.isoPullback.inv.base x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, he_fst]
    have h3 : cov.base (hsq.isoPullback.inv.base x) ∈ C ↔
        (pullback.snd s V.hom).base (hsq.isoPullback.inv.base x) ∈ (Set.range ε)ᶜ :=
      Set.ext_iff.mp hC (hsq.isoPullback.inv.base x)
    rw [hΩ, h1, h2, Set.mem_compl_iff, h3, Set.mem_compl_iff, not_not]
  have he_open : e.hom.base '' ((pullback.fst π_E π).base ⁻¹' Set.range Ω.ι) =
      (pullback.fst V.hom s).base ⁻¹' Set.range ε := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (key x).mp hx
    · intro hy
      have hxy : e.hom.base (e.inv.base y) = y := by
        rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
        rfl
      exact ⟨e.inv.base y, (key _).mpr (by rw [hxy]; exact hy), hxy⟩
  have hZ : Set.range ι = (Set.range Ω.ι)ᶜ := by rw [hΩ, compl_compl]; exact hrange
  have : LocallyOfFiniteType (ι ≫ π_E) := inferInstance
  exact ⟨Z, ι, hι, hrange,
    eg_closed_complement_relDim V ε hcod π s π_E Ω.ι ι hZ e he_snd he_open⟩

end HodgeAtoms.Stack
