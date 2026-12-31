module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# The image of the torified open in the quotient of an end of a cobordism
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Let `p : E ⟶ P` be surjective, and let `r : P ⟶ Q` and `q : X ⟶ Q` agree on `E`. If an open set
`T` of `X` is the preimage of its image in `Q`, then the image in `P` of the preimage of `T` in `E`
is the preimage under `r` of the image of `T` in `Q`. So it is open, and if `r` is toroidal for the
latter preimage, then it is toroidal for this image. -/
theorem exists_isToroidalMorphism_image {E P X Q : Over 𝐒} [IsIntegral P.left] [IsSeparated P.hom]
    [LocallyOfFiniteType P.hom] [QuasiCompact P.hom] [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] (p : E ⟶ P) (hp : Surjective p.left)
    (r : P ⟶ Q) (i : E ⟶ X) (q : X ⟶ Q) (hr : p ≫ r = i ≫ q) (T : X.left.Opens)
    (hT : ∀ y, q.left y ∈ q.left '' (T : Set X.left) ↔ y ∈ T)
    (hQ : IsOpen (q.left '' (T : Set X.left)))
    (h : IsToroidalMorphism (r.left ⁻¹ᵁ ⟨_, hQ⟩) ⟨_, hQ⟩ r) :
    ∃ hU : IsOpen (p.left '' {v | i.left v ∈ T}), IsToroidalMorphism ⟨_, hU⟩ ⟨_, hQ⟩ r := by
  have hrq : ∀ v, r.left (p.left v) = q.left (i.left v) := fun v =>
    congrArg (fun g : E.left ⟶ Q.left => g v) (congrArg Over.Hom.left hr)
  have h1 : p.left '' {v | i.left v ∈ T} = r.left ⁻¹' (q.left '' (T : Set X.left)) := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨i.left v, hv, (hrq v).symm⟩
    · intro hz
      obtain ⟨v, rfl⟩ := hp.surj z
      refine ⟨v, (hT _).1 ?_, rfl⟩
      rw [← hrq v]
      exact hz
  have hU : IsOpen (p.left '' {v | i.left v ∈ T}) := by
    rw [h1]
    exact hQ.preimage r.left.continuous
  refine ⟨hU, ?_⟩
  have h2 : (⟨_, hU⟩ : P.left.Opens) = r.left ⁻¹ᵁ ⟨_, hQ⟩ := TopologicalSpace.Opens.ext h1
  rw [h2]
  exact h

end HodgeAtoms
