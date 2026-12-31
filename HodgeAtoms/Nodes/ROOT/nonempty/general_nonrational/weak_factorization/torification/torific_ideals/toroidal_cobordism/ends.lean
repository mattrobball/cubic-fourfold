module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.overlap_over_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_cobordism.end_images

/-!
# The ends of a birational cobordism with toroidal maps to a common target
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

variable {V : Scheme} {v : V ⟶ 𝐒} [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
  [QuasiCompact v] {normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)}
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk v)]
  {X₁ X₂ : Scheme} {x₁ : X₁ ⟶ 𝐒} {x₂ : X₂ ⟶ 𝐒} [IsIntegral X₁] [IsSeparated x₁]
  [LocallyOfFiniteType x₁] [QuasiCompact x₁] [IsIntegral X₂] [IsSeparated x₂]
  [LocallyOfFiniteType x₂] [QuasiCompact x₂] {φ : X₁.PartialIso X₂} {hφ : φ.IsOver x₁ x₂}
  (cob : BirationalCobordism v normal x₁ x₂ φ hφ)

/-- Let the quotients of the two ends of a birational cobordism have toroidal morphisms to a variety
`Q` that agree on the common part of the ends. Then the birational map between the quotients is
tightly toroidal. -/
theorem BirationalCobordism.isTightlyToroidalBirationalMap_of_target
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (p : Over.mk v ⟶ Q)
    (r₁ : Over.mk cob.qminus ⟶ Q) (r₂ : Over.mk cob.qplus ⟶ Q)
    (h₁ : cob.piMinus.left ≫ r₁.left = cob.sourceOpen.ι ≫ p.left)
    (h₂ : cob.piPlus.left ≫ r₂.left = cob.targetOpen.ι ≫ p.left)
    {O₁ : (Over.mk cob.qminus).left.Opens} {O₂ : (Over.mk cob.qplus).left.Opens} {O : Q.left.Opens}
    [IsIntegral (Over.mk cob.qminus).left] [IsSeparated (Over.mk cob.qminus).hom]
    [LocallyOfFiniteType (Over.mk cob.qminus).hom] [QuasiCompact (Over.mk cob.qminus).hom]
    [IsIntegral (Over.mk cob.qplus).left] [IsSeparated (Over.mk cob.qplus).hom]
    [LocallyOfFiniteType (Over.mk cob.qplus).hom] [QuasiCompact (Over.mk cob.qplus).hom]
    (hm₁ : IsToroidalMorphism O₁ O r₁) (hm₂ : IsToroidalMorphism O₂ O r₂) :
    let overlap := (quotients v normal).2.2.2 cob.sourceOpen cob.targetOpen
      cob.sourceOpen_nonempty cob.targetOpen_nonempty cob.sourceOpen_invariant
      cob.targetOpen_invariant cob.qminus cob.qplus cob.piMinus cob.piPlus cob.geometricMinus
      cob.geometricPlus cob.overlapOpenMinus cob.overlapOpenPlus cob.theta cob.theta_compatible
    IsTightlyToroidalBirationalMap (W₁ := Over.mk cob.qminus) (W₂ := Over.mk cob.qplus) O₁ O₂
      overlap.1.toRationalMap := by
  intro overlap
  have hQs : Q.left.IsSeparated := by
    have h3 : IsSeparated (Q.hom ≫ terminal.from 𝐒) := inferInstance
    exact ⟨by rwa [Subsingleton.elim (terminal.from Q.left) (Q.hom ≫ terminal.from 𝐒)]⟩
  have h : V.homOfLE (show cob.sourceOpen ⊓ cob.targetOpen ≤ cob.sourceOpen from inf_le_left) ≫
        cob.piMinus.left ≫ r₁.left =
      V.homOfLE (show cob.sourceOpen ⊓ cob.targetOpen ≤ cob.targetOpen from inf_le_right) ≫
        cob.piPlus.left ≫ r₂.left := by
    refine (congrArg _ h₁).trans (.trans ?_ (congrArg _ h₂).symm)
    rw [Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
  exact HodgeAtoms.isTightlyToroidalBirationalMap_of_target hm₁ hm₂ overlap.1
    overlap.2.property.2.2.2.1 (cob.overlap_iso_comp r₁.left r₂.left h)

/-- Let `Q` be a variety with an invariant morphism `p` from a birational cobordism `V` and let `T`
be an open subset of `V` that is the preimage of an open subset of `Q`. If the quotients of the two
ends of `V` have toroidal morphisms to `Q` for that open subset, then the images of `T` in the two
quotients are toroidal embeddings and the birational map between them is tightly toroidal. -/
theorem BirationalCobordism.exists_toroidal_ends
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (p : Over.mk v ⟶ Q)
    (r₁ : Over.mk cob.qminus ⟶ Q) (r₂ : Over.mk cob.qplus ⟶ Q)
    (h₁ : cob.piMinus.left ≫ r₁.left = cob.sourceOpen.ι ≫ p.left)
    (h₂ : cob.piPlus.left ≫ r₂.left = cob.targetOpen.ι ≫ p.left)
    (hs₁ : Surjective cob.piMinus.left) (hs₂ : Surjective cob.piPlus.left) (T : V.Opens)
    (hT : ∀ y, p.left y ∈ p.left '' (T : Set V) ↔ y ∈ T) (hQ : IsOpen (p.left '' (T : Set V)))
    [IsIntegral (Over.mk cob.qminus).left] [IsSeparated (Over.mk cob.qminus).hom]
    [LocallyOfFiniteType (Over.mk cob.qminus).hom] [QuasiCompact (Over.mk cob.qminus).hom]
    [IsIntegral (Over.mk cob.qplus).left] [IsSeparated (Over.mk cob.qplus).hom]
    [LocallyOfFiniteType (Over.mk cob.qplus).hom] [QuasiCompact (Over.mk cob.qplus).hom]
    (hm₁ : IsToroidalMorphism (r₁.left ⁻¹ᵁ ⟨_, hQ⟩) ⟨_, hQ⟩ r₁)
    (hm₂ : IsToroidalMorphism (r₂.left ⁻¹ᵁ ⟨_, hQ⟩) ⟨_, hQ⟩ r₂) :
    ∃ (k₁ : IsOpen (cob.piMinus.left '' {x : cob.sourceOpen.toScheme | x.val ∈ T}))
      (k₂ : IsOpen (cob.piPlus.left '' {x : cob.targetOpen.toScheme | x.val ∈ T})),
      let overlap := (quotients v normal).2.2.2 cob.sourceOpen cob.targetOpen
        cob.sourceOpen_nonempty cob.targetOpen_nonempty cob.sourceOpen_invariant
        cob.targetOpen_invariant cob.qminus cob.qplus cob.piMinus cob.piPlus cob.geometricMinus
        cob.geometricPlus cob.overlapOpenMinus cob.overlapOpenPlus cob.theta cob.theta_compatible
      IsToroidalEmbedding (Over.mk cob.qminus) ⟨_, k₁⟩ ∧
        IsToroidalEmbedding (Over.mk cob.qplus) ⟨_, k₂⟩ ∧
        IsTightlyToroidalBirationalMap (W₁ := Over.mk cob.qminus) (W₂ := Over.mk cob.qplus)
          ⟨_, k₁⟩ ⟨_, k₂⟩ overlap.1.toRationalMap := by
  obtain ⟨k₁, hk₁⟩ := exists_isToroidalMorphism_image cob.piMinus hs₁ r₁
    (Over.homMk cob.sourceOpen.ι rfl : Over.mk (cob.sourceOpen.ι ≫ v) ⟶ Over.mk v) p
    (Over.OverMorphism.ext h₁) T hT hQ hm₁
  obtain ⟨k₂, hk₂⟩ := exists_isToroidalMorphism_image cob.piPlus hs₂ r₂
    (Over.homMk cob.targetOpen.ι rfl : Over.mk (cob.targetOpen.ι ≫ v) ⟶ Over.mk v) p
    (Over.OverMorphism.ext h₂) T hT hQ hm₂
  exact ⟨k₁, k₂, hk₁.1, hk₂.1, cob.isTightlyToroidalBirationalMap_of_target Q p r₁ r₂ h₁ h₂ hk₁ hk₂⟩

end HodgeAtoms
