module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A toroidal birational map is dominant. -/
theorem HodgeAtoms.IsToroidalBirationalMap.isDominant
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left]
    [IsSeparated W₁.hom]
    [LocallyOfFiniteType W₁.hom]
    [QuasiCompact W₁.hom]
    [IsIntegral W₂.left]
    [IsSeparated W₂.hom]
    [LocallyOfFiniteType W₂.hom]
    [QuasiCompact W₂.hom]
    {U₁ : W₁.left.Opens}
    {U₂ : W₂.left.Opens}
    {ψ : W₁.left.RationalMap W₂.left}
    (h : HodgeAtoms.IsToroidalBirationalMap U₁ U₂ ψ) : ψ.IsDominant := by
  rcases h.2.2.1 with ⟨i, _, hrat⟩
  rw [hrat]
  apply (i.toPartialMap.isDominant_toRationalMap_iff).2
  change IsDominant (i.iso.hom ≫ i.target.ι)
  have : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
  infer_instance
