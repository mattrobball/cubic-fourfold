module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- What the marked-open condition says about the image of `UB` in `V`: it is stable and free
on closed points, and its image in the minus quotient is `κ₁⁻¹(U)`. -/
theorem markedOpenCondition_data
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
    (UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens)
    (h : markedOpenCondition v normal x₁ x₂ φ hφ B U UB) :
    (letI := ClosedPointAction.action v
      ∀ (u : ℂˣ) (x : closedPoints V),
        x.val ∈ (B.sourceOpen ⊓ B.targetOpen).ι ''ᵁ UB →
          (u • x).val ∈ (B.sourceOpen ⊓ B.targetOpen).ι ''ᵁ UB) ∧
    (letI := ClosedPointAction.action v
      ∀ x : closedPoints V, x.val ∈ (B.sourceOpen ⊓ B.targetOpen).ι ''ᵁ UB →
        MulAction.stabilizer ℂˣ x = ⊥) ∧
    B.piMinus.left ''
        {x : B.sourceOpen.toScheme | x.val ∈ (B.sourceOpen ⊓ B.targetOpen).ι ''ᵁ UB} =
      B.kappa1.hom ⁻¹' (U : Set X₁) := by
  unfold markedOpenCondition at h
  obtain ⟨-, hstable, hfree, himage⟩ := h
  have hrange : ∀ y : V, y ∈ (B.sourceOpen ⊓ B.targetOpen).ι ''ᵁ UB ↔
      y ∈ Set.range (UB.ι ≫ (B.sourceOpen ⊓ B.targetOpen).ι) := by
    intro y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, z.property, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · letI := ClosedPointAction.action v
    intro u x hx
    have hx' : x ∈ {x : closedPoints V |
        x.val ∈ Set.range (UB.ι ≫ (B.sourceOpen ⊓ B.targetOpen).ι)} := (hrange x.val).mp hx
    exact (hrange _).mpr (hstable u (Set.smul_mem_smul_set hx'))
  · intro x hx
    exact hfree x ((hrange x.val).mp hx)
  · rw [← himage]
    ext q
    constructor
    · rintro ⟨x, ⟨z, hz, hzx⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      change B.piMinus.left (V.homOfLE _ z) = B.piMinus.left x
      apply congrArg B.piMinus.left
      apply Subtype.ext
      exact (V.homOfLE_apply (show B.sourceOpen ⊓ B.targetOpen ≤ B.sourceOpen from inf_le_left)
        z).trans hzx
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z.val, z.property.1⟩, ⟨z, hz, rfl⟩, ?_⟩
      change B.piMinus.left ⟨z.val, z.property.1⟩ = B.piMinus.left (V.homOfLE _ z)
      apply congrArg B.piMinus.left
      apply Subtype.ext
      exact (V.homOfLE_apply (show B.sourceOpen ⊓ B.targetOpen ≤ B.sourceOpen from inf_le_left)
        z).symm

end HodgeAtoms
