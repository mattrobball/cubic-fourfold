module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum

/-!
# API for the strata of a realized subdivision
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms.RealizesSubdivision

variable {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens}
    {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W}
    (hf : RealizesSubdivision W V U hK Δ f)
    (c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell)
    (τ : (Δ.fan c).cones)
    (hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c, 0 < v r)

/-- The unfolding equation of the stratum of a cell and a cone: the points over the cell that a
realization chart at a closed point of the cell carries into the orbit of the cone. -/
theorem mem_stratum_iff (x : V.left) :
    haveI : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
    letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
    x ∈ hf.stratum c τ hτ ↔ f.left x ∈ toroidalBoundaryComplex.carrier c ∧
    ∃ p ∈ toroidalBoundaryComplex.carrier c, IsClosed ({p} : Set W.left) ∧
    ∃ (η : ToroidalChartAtPoint W U p) (m : ℕ)
      (_ : topologicalKrullDim W.left = (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ))
      (e : η.chart.X.X ≅
        𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X),
      (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
        ∀ r, (e.hom ≫ fst _ _).left y ∉
          (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
      (∀ (r : (ConeComplex.mk _ hK).rays c) (w : η.chart.V.toScheme),
        (e.hom ≫ fst _ _).left (η.chart.eta w) ∈
          (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        η.chart.V.ι w ∈ toroidalBoundaryComplex.component r.1) ∧
      ∃ (ψ : Over.mk (f.left ∣_ η.chart.V) ≅
          Over.mk (pullback.fst (η.chart.eta ≫ e.hom.left)
            (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left))
        (x' : (f.left ⁻¹ᵁ η.chart.V).toScheme),
        (f.left ⁻¹ᵁ η.chart.V).ι x' = x ∧
        (fst ((Δ.fan c).algebraicRealization.asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left
          (pullback.snd (η.chart.eta ≫ e.hom.left)
            (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left (ψ.hom.left x')) ∈
          Set.range ((Δ.fan c).affineToricChartι τ) \
            ⋃ (ρ : (Δ.fan c).cones) (_ : ρ.1.IsFaceOf τ.1 ∧ ρ ≠ τ),
              Set.range ((Δ.fan c).affineToricChartι ρ) := by rfl

/-- A point of the stratum of a cell and a cone lies over the cell. -/
theorem apply_mem_carrier_of_mem_stratum {x : V.left} (hx : x ∈ hf.stratum c τ hτ) :
    f.left x ∈ toroidalBoundaryComplex.carrier c :=
  hx.1

end HodgeAtoms.RealizesSubdivision
