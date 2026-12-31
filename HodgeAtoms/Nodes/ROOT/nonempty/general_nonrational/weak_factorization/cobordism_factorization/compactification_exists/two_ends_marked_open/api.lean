module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.respectsOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.respectsOpen.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- If the closed points of the overlap of the two endpoint opens of a birational cobordism have
trivial stabilizers, and every point of an open `U ⊆ X₁` is the image of a point of the overlap,
then the cobordism respects `U` and has a marked open over `U`. -/
theorem exists_markedOpen_of_free
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (B : BirationalCobordism v normal x₁ x₂ φ hφ)
    (U : X₁.Opens)
    (hfree : letI := action v
      ∀ x : closedPoints V, x.val ∈ B.sourceOpen → x.val ∈ B.targetOpen →
        MulAction.stabilizer ℂˣ x = ⊥)
    (hsurj : ∀ u : X₁, u ∈ U → ∃ (y : V) (h1 : y ∈ B.sourceOpen) (_h2 : y ∈ B.targetOpen),
      B.kappa1.hom (B.piMinus.left ⟨y, h1⟩) = u) :
    let overlap :=
      (quotients v normal).2.2.2 B.sourceOpen B.targetOpen
        B.sourceOpen_nonempty B.targetOpen_nonempty
        B.sourceOpen_invariant B.targetOpen_invariant
        B.qminus B.qplus B.piMinus B.piPlus
        B.geometricMinus B.geometricPlus B.overlapOpenMinus B.overlapOpenPlus
        B.theta B.theta_compatible
    (@respectsOpen ℂ _ B.Qminus B.Qplus X₁ B.geometricMinus.1 B.geometricPlus.1 _ B.qminus x₁
        overlap.1 B.kappa1 B.kappa1_over U) ∧
      ∃ UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens,
        markedOpenCondition v normal x₁ x₂ φ hφ B U UB := by
  intro overlap
  let act := action v
  have hsource : overlap.1.source =
      ⟨B.piMinus.left '' {x : B.sourceOpen.toScheme | x.val ∈ B.targetOpen}, B.overlapOpenMinus⟩ :=
    overlap.2.property.2.1
  have hI : IsIntegral B.Qminus := B.geometricMinus.1
  have hI' : IsIntegral B.Qplus := B.geometricPlus.1
  refine ⟨?_, ?_⟩
  · rw [respectsOpen_iff, hsource]
    intro u hu
    obtain ⟨y, h1, h2, hy⟩ := hsurj u hu
    exact ⟨B.piMinus.left ⟨y, h1⟩, ⟨⟨y, h1⟩, h2, rfl⟩, hy⟩
  -- the quotient map is invariant under translations
  have hpiT : ∀ (u : ℂˣ) (a : B.sourceOpen.toScheme),
      letI := openAction v B.sourceOpen B.sourceOpen_invariant
      B.piMinus.left ((translation (B.sourceOpen.ι ≫ v) u).hom.left a) = B.piMinus.left a := by
    intro u a
    let actO := openAction v B.sourceOpen B.sourceOpen_invariant
    have hq := (quotients_geometric_iff v normal B.sourceOpen B.sourceOpen_invariant B.qminus
      B.piMinus).mp B.geometricMinus
    obtain ⟨-, -, -, -, hinv, -⟩ := hq
    have hT : (translation (B.sourceOpen.ι ≫ v) u).hom ≫ B.piMinus = B.piMinus := by
      have h := TauCeti.comp_translation_hom (𝟙 (Over.mk (B.sourceOpen.ι ≫ v)))
        (pointsEquiv.symm u : 𝟙_ (Over 𝐒) ⟶ 𝐆)
      rw [Category.id_comp] at h
      rw [translation_eq, h]
      change (lift (toUnit _ ≫ pointsEquiv.symm u) (𝟙 _) ≫
        γ[𝐆, Over.mk (B.sourceOpen.ι ≫ v)]) ≫ B.piMinus = B.piMinus
      rw [Category.assoc, hinv, lift_snd_assoc, Category.id_comp]
    exact congrArg (fun m : Over.mk (B.sourceOpen.ι ≫ v) ⟶ Over.mk B.qminus => m.left a) hT
  let W := B.sourceOpen ⊓ B.targetOpen
  have hle : W ≤ B.sourceOpen := inf_le_left
  let fMinus : W.toScheme ⟶ B.Qminus := V.homOfLE hle ≫ B.piMinus.left
  let UB : W.toScheme.Opens := (fMinus ≫ B.kappa1.hom) ⁻¹ᵁ U
  have hmem : ∀ y : V, y ∈ Set.range (UB.ι ≫ W.ι) ↔
      ∃ (h1 : y ∈ B.sourceOpen) (_h2 : y ∈ B.targetOpen),
        B.kappa1.hom (B.piMinus.left ⟨y, h1⟩) ∈ U := by
    have hpt : ∀ z : W.toScheme, fMinus z = B.piMinus.left ⟨z.val, z.property.1⟩ := by
      intro z
      change B.piMinus.left (V.homOfLE hle z) = _
      apply congrArg B.piMinus.left
      exact Subtype.ext (V.homOfLE_apply hle z)
    intro y
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      refine ⟨z.property.1, z.property.2, ?_⟩
      have hz' : B.kappa1.hom (fMinus z) ∈ U := hz
      rw [hpt] at hz'
      exact hz'
    · rintro ⟨h1, h2, hy⟩
      have hz : (⟨y, h1, h2⟩ : W.toScheme) ∈ UB := by
        change B.kappa1.hom (fMinus ⟨y, h1, h2⟩) ∈ U
        exact (congrArg (fun t => B.kappa1.hom t ∈ U) (hpt ⟨y, h1, h2⟩)).mpr hy
      exact ⟨⟨⟨y, h1, h2⟩, hz⟩, rfl⟩
  refine ⟨UB, ?_⟩
  unfold markedOpenCondition
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨h1, h2, -⟩ := (hmem y).mp hy
    exact ⟨h1, h2⟩
  · intro g
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2, hU⟩ := (hmem x.val).mp hx
    change (g • x).val ∈ Set.range (UB.ι ≫ W.ι)
    have h1' := B.sourceOpen_invariant g x h1
    have h2' := B.targetOpen_invariant g x h2
    refine (hmem _).mpr ⟨h1', h2', ?_⟩
    have hT := translation_openAction_ι v B.sourceOpen B.sourceOpen_invariant g
    let actO := openAction v B.sourceOpen B.sourceOpen_invariant
    have hpt : (⟨(g • x).val, h1'⟩ : B.sourceOpen.toScheme) =
        (translation (B.sourceOpen.ι ≫ v) g).hom.left ⟨x.val, h1⟩ := by
      apply Subtype.ext
      change (g • x).val = B.sourceOpen.ι
        ((translation (B.sourceOpen.ι ≫ v) g).hom.left ⟨x.val, h1⟩)
      rw [translation_apply]
      exact (congrArg (fun m => m (⟨x.val, h1⟩ : B.sourceOpen.toScheme)) hT).symm
    rw [hpt]
    exact (congrArg (fun t => B.kappa1.hom t ∈ U) (hpiT g ⟨x.val, h1⟩)).mpr hU
  · intro x hx
    obtain ⟨h1, h2, -⟩ := (hmem x.val).mp hx
    exact hfree x h1 h2
  · ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hq
      obtain ⟨y, h1, h2, hy⟩ := hsurj (B.kappa1.hom q) hq
      have hq' : B.piMinus.left ⟨y, h1⟩ = q :=
        B.kappa1.hom.isOpenEmbedding.injective hy
      have hz : fMinus ⟨y, h1, h2⟩ = q := by
        rw [← hq']
        change B.piMinus.left (V.homOfLE hle ⟨y, h1, h2⟩) = _
        apply congrArg B.piMinus.left
        exact Subtype.ext (V.homOfLE_apply hle _)
      refine ⟨⟨y, h1, h2⟩, ?_, hz⟩
      change B.kappa1.hom (fMinus ⟨y, h1, h2⟩) ∈ U
      rw [hz]
      exact hq

end HodgeAtoms

end
