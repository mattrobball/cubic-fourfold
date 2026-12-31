module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.respectsOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_marked_open.api

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- A closed point of an invariant open `O` lying in the open piece `L₀` has trivial stabilizer, if
translations fixing a point of the punctured piece `W ⊆ L₀` are trivial and `L₀ ∩ O` lies in `W`. -/
theorem stabilizer_eq_bot_of_mem_piece {Z W : Scheme} (z : Z ⟶ 𝐒) [LocallyOfFiniteType z]
    [IsReduced Z] [ModObj 𝐆 (Over.mk z)] (O : Z.Opens)
    (stableO : letI := action z
      ∀ (u : ℂˣ) (x : closedPoints Z), x.val ∈ O → (u • x).val ∈ O)
    {L0 : Over 𝐒} (w : W ⟶ 𝐒) [LocallyOfFiniteType w]
    (k0 : L0 ⟶ Over.mk z) [IsOpenImmersion k0.left]
    (m0 : Over.mk w ⟶ L0) [IsOpenImmersion m0.left]
    (hfreeW : ∀ (a : closedPoints W) (u : ℂˣ),
      (translation z u).hom.left (k0.left (m0.left a.val)) = k0.left (m0.left a.val) → u = 1)
    (hpunct : ∀ l : L0.left, k0.left l ∈ O → l ∈ Set.range m0.left) :
    letI := openAction z O stableO
    letI := action (O.ι ≫ z)
    ∀ y : closedPoints O.toScheme, O.ι y.val ∈ k0.left.opensRange →
      MulAction.stabilizer ℂˣ y = ⊥ := by
  letI := openAction z O stableO
  letI := action (O.ι ≫ z)
  intro y hyk
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace z
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace w
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  rw [MulAction.mem_stabilizer_iff] at hu
  obtain ⟨l, hl⟩ := hyk
  obtain ⟨a, ha⟩ := hpunct l (by rw [hl]; exact y.val.2)
  have hna : k0.left (m0.left a) = O.ι y.val := by rw [ha, hl]
  have hyZ : O.ι y.val ∈ closedPoints Z := by
    have h : y.val ∈ O.ι ⁻¹' closedPoints Z := by
      rw [O.ι.isOpenEmbedding.preimage_closedPoints]
      exact y.2
    exact h
  have haW : a ∈ closedPoints W := by
    have h : a ∈ (m0.left ≫ k0.left) ⁻¹' closedPoints Z := by
      change (m0.left ≫ k0.left) a ∈ closedPoints Z
      rw [Scheme.Hom.comp_apply]
      exact hna.symm ▸ hyZ
    have : JacobsonSpace (Over.mk z).left := ‹JacobsonSpace Z›
    exact (Set.ext_iff.mp (m0.left ≫ k0.left).isOpenEmbedding.preimage_closedPoints a).mp h
  refine hfreeW ⟨a, haW⟩ u ?_
  have hfix : (translation (O.ι ≫ z) u).hom.left y.val = y.val := by
    rw [← translation_apply, hu]
  have hT := translation_openAction_ι z O stableO u
  have h2 : (translation z u).hom.left (O.ι y.val) = O.ι y.val :=
    (congrArg (fun t => t y.val) hT).symm.trans (congrArg O.ι hfix)
  exact (congrArg (translation z u).hom.left hna).trans (h2.trans hna.symm)

/-- A birational cobordism on an open `O` of a two-ended model, cut out by the two pieces, has a
marked open over `U`, if closed points of the first piece are free and every point of `U` lifts to a
common point of the two pieces in `O`. -/
theorem exists_markedOpen_of_two_ends {Z : Scheme} (z : Z ⟶ 𝐒) (O : Z.Opens)
    [IsIntegral O.toScheme] [AlgebraicGeometry.IsSeparated (O.ι ≫ z)]
    [LocallyOfFiniteType (O.ι ≫ z)] [QuasiCompact (O.ι ≫ z)]
    (normalO : ∀ x : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk (O.ι ≫ z))]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [AlgebraicGeometry.IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [AlgebraicGeometry.IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism (O.ι ≫ z) normalO x₁ x₂ φ hφ) (U : X₁.Opens)
    {L0 L1 : Over 𝐒} (k0 : L0 ⟶ Over.mk z) (k1 : L1 ⟶ Over.mk z) [IsOpenImmersion k0.left]
    [IsOpenImmersion k1.left] (p0 : L0 ⟶ Over.mk x₁)
    (hsrc : B.sourceOpen = O.ι ⁻¹ᵁ k0.left.opensRange)
    (htgt : B.targetOpen = O.ι ⁻¹ᵁ k1.left.opensRange)
    (hminus : ∀ {T : Scheme} (a : T ⟶ B.sourceOpen.toScheme) (b : T ⟶ L0.left),
      a ≫ B.sourceOpen.ι ≫ O.ι = b ≫ k0.left → a ≫ B.piMinus.left ≫ B.kappa1.hom = b ≫ p0.left)
    (hfree : letI := action (O.ι ≫ z)
      ∀ y : closedPoints O.toScheme, O.ι y.val ∈ k0.left.opensRange →
        MulAction.stabilizer ℂˣ y = ⊥)
    (hover : ∀ u : X₁, u ∈ U → ∃ (a : L0.left) (b : L1.left),
      k0.left a = k1.left b ∧ p0.left a = u ∧ k0.left a ∈ O) :
    let overlap :=
      (quotients (O.ι ≫ z) normalO).2.2.2 B.sourceOpen B.targetOpen
        B.sourceOpen_nonempty B.targetOpen_nonempty
        B.sourceOpen_invariant B.targetOpen_invariant
        B.qminus B.qplus B.piMinus B.piPlus
        B.geometricMinus B.geometricPlus B.overlapOpenMinus B.overlapOpenPlus
        B.theta B.theta_compatible
    (@respectsOpen ℂ _ B.Qminus B.Qplus X₁ B.geometricMinus.1 B.geometricPlus.1 _ B.qminus x₁
        overlap.1 B.kappa1 B.kappa1_over U) ∧
      ∃ UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens,
        markedOpenCondition (O.ι ≫ z) normalO x₁ x₂ φ hφ B U UB := by
  refine exists_markedOpen_of_free (O.ι ≫ z) normalO x₁ x₂ φ hφ B U ?_ ?_
  · intro y hys _
    refine hfree y ?_
    rw [hsrc] at hys
    exact hys
  · intro u hu
    obtain ⟨a, b, hab, hau, haO⟩ := hover u hu
    let y : O.toScheme := ⟨k0.left a, haO⟩
    have h1 : y ∈ B.sourceOpen := by
      rw [hsrc]
      exact ⟨a, rfl⟩
    have h2 : y ∈ B.targetOpen := by
      rw [htgt]
      exact ⟨b, hab.symm⟩
    refine ⟨y, h1, h2, ?_⟩
    let β := L0.left.fromSpecResidueField a
    have hrange : Set.range (β ≫ k0.left) ⊆ Set.range (B.sourceOpen.ι ≫ O.ι) := by
      rintro _ ⟨t, rfl⟩
      refine ⟨⟨y, h1⟩, ?_⟩
      rw [Scheme.Hom.comp_apply β, Scheme.fromSpecResidueField_apply]
      rfl
    let α := IsOpenImmersion.lift (B.sourceOpen.ι ≫ O.ι) (β ≫ k0.left) hrange
    have hα : α ≫ B.sourceOpen.ι ≫ O.ι = β ≫ k0.left := IsOpenImmersion.lift_fac _ _ _
    have h3 := hminus α β hα
    let pt := IsLocalRing.closedPoint (L0.left.residueField a)
    have hβ : β pt = a := Scheme.fromSpecResidueField_apply _ _
    have hαpt : α pt = ⟨y, h1⟩ := by
      apply (B.sourceOpen.ι ≫ O.ι).isOpenEmbedding.injective
      refine (congrArg (fun m => m pt) hα).trans ?_
      change k0.left (β pt) = k0.left a
      rw [hβ]
    have h4 := congrArg (fun m => m pt) h3
    change B.kappa1.hom (B.piMinus.left (α pt)) = p0.left (β pt) at h4
    rw [hαpt, hβ] at h4
    exact h4.trans hau

end HodgeAtoms

end
