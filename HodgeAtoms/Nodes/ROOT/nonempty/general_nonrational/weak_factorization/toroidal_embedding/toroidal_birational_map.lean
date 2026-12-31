module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Birational.Composition

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A complete toroidal birational map admits a common complete toroidal refinement. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map"]
def HodgeAtoms.IsToroidalBirationalMap
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left]
    [IsSeparated W₁.hom]
    [LocallyOfFiniteType W₁.hom]
    [QuasiCompact W₁.hom]
    [IsIntegral W₂.left]
    [IsSeparated W₂.hom]
    [LocallyOfFiniteType W₂.hom]
    [QuasiCompact W₂.hom]
    (U₁ : W₁.left.Opens)
    (U₂ : W₂.left.Opens)
    (ψ : W₁.left.RationalMap W₂.left) : Prop :=
  IsProper W₁.hom ∧
    IsProper W₂.hom ∧
      (∃ i : Scheme.PartialIso W₁.left W₂.left,
        i.IsOver W₁.hom W₂.hom ∧
          ψ = i.toRationalMap) ∧
        ∃ (Z : Over 𝐒) (hZ_integral : IsIntegral Z.left)
          (hZ_separated : IsSeparated Z.hom)
          (hZ_finiteType : LocallyOfFiniteType Z.hom)
          (hZ_quasiCompact : QuasiCompact Z.hom),
          IsProper Z.hom ∧
            letI : IsIntegral Z.left := hZ_integral
            letI : IsSeparated Z.hom := hZ_separated
            letI : LocallyOfFiniteType Z.hom := hZ_finiteType
            letI : QuasiCompact Z.hom := hZ_quasiCompact
            ∃ U_Z : Z.left.Opens,
              ∃ z₁ : Z ⟶ W₁,
                ∃ z₂ : Z ⟶ W₂,
                ∃ h_toroidal₁ : HodgeAtoms.IsToroidalMorphism U_Z U₁ z₁,
                  letI : (z₁.left.toRationalMap).IsDominant := by
                    rcases h_toroidal₁.2.2.2 with ⟨i, hi⟩
                    rcases hi with ⟨_, hrat, _⟩
                    rw [hrat]
                    apply (i.toPartialMap.isDominant_toRationalMap_iff).2
                    change IsDominant (i.iso.hom ≫ i.target.ι)
                    have h_iso : IsDominant i.iso.hom := by infer_instance
                    have h_target : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
                    infer_instance
                  HodgeAtoms.IsToroidalMorphism U_Z U₂ z₂ ∧
                    (z₁.left.toRationalMap).comp ψ = z₂.left.toRationalMap
