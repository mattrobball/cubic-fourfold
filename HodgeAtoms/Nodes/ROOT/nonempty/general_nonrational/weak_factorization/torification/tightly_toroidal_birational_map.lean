module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Composition
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A rational map between toroidal embeddings is tightly toroidal when it is proper and
birational over `Spec ℂ` and admits a common toroidal target with proper birational toroidal
morphisms from both varieties. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_birational_map"]
def HodgeAtoms.IsTightlyToroidalBirationalMap
    {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsSeparated W₁.hom] [LocallyOfFiniteType W₁.hom] [QuasiCompact W₁.hom]
    [IsIntegral W₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₂.hom] [QuasiCompact W₂.hom]
    (U₁ : W₁.left.Opens) (U₂ : W₂.left.Opens)
    (ψ : W₁.left.RationalMap W₂.left) : Prop :=
  ∃ i : Scheme.PartialIso W₁.left W₂.left,
    ∃ (h_over : i.IsOver W₁.hom W₂.hom) (hψ : ψ = i.toRationalMap),
      letI : ψ.IsDominant := by
        rw [hψ]
        apply (i.toPartialMap.isDominant_toRationalMap_iff).2
        change IsDominant (i.iso.hom ≫ i.target.ι)
        have h_iso : IsDominant i.iso.hom := by infer_instance
        have h_target : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
        infer_instance
      let γ : i.source.toScheme ⟶ W₁.left ⨯ W₂.left :=
        Limits.prod.lift i.source.ι (i.iso.hom ≫ i.target.ι)
      IsProper (γ.imageι ≫ Limits.prod.fst) ∧
        IsProper (γ.imageι ≫ Limits.prod.snd) ∧
          ∃ (Y : Over 𝐒) (hY_integral : IsIntegral Y.left)
            (hY_separated : IsSeparated Y.hom)
            (hY_finiteType : LocallyOfFiniteType Y.hom)
            (hY_quasiCompact : QuasiCompact Y.hom),
            letI : IsIntegral Y.left := hY_integral
            letI : IsSeparated Y.hom := hY_separated
            letI : LocallyOfFiniteType Y.hom := hY_finiteType
            letI : QuasiCompact Y.hom := hY_quasiCompact
            ∃ (U_Y : Y.left.Opens) (g₁ : W₁ ⟶ Y) (g₂ : W₂ ⟶ Y),
              HodgeAtoms.IsToroidalMorphism U₁ U_Y g₁ ∧
                HodgeAtoms.IsToroidalMorphism U₂ U_Y g₂ ∧
                  ψ.comp g₂.left.toRationalMap = g₁.left.toRationalMap
