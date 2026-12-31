module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision

/-!
# Strata of a realized subdivision

Let `f : V ⟶ W` realize a subdivision `Δ` of the boundary complex of a nonsingular toroidal
embedding `U ⊆ W`. Each cell `c` and each cone `τ` of the fan of `Δ` at `c` that meets the
interior of the orthant of `c` determine a stratum of `V`: the points over `c` that a
realization chart carries into the orbit of `τ` in the toric scheme of the fan.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The stratum of a realized subdivision `f : V ⟶ W` corresponding to a cell `c` and a cone `τ` of
the fan of the subdivision at `c` containing a vector with all coordinates positive, that is, meeting
the relative interior of the orthant of `c`. It consists of the points `x` over `c` for which there
are a closed point `p` of `c`, a toroidal chart `η` at `p` whose domain contains the image of `x`,
with target `𝔸^{rays c} × 𝔾ₘ^m` where `dim W = |rays c| + m`, and an isomorphism `ψ` over the chart
domain from its inverse image to the base change of the toric subdivision morphism times the
identity of the torus, which carries `x` into the orbit of `τ`. This orbit is the range of the chart
of `τ` with the ranges of the charts of all proper faces of `τ` removed. The identification `e`
carries the dense torus of the target to the locus where all affine coordinates are nonzero,
and the inverse image of each coordinate hyperplane is the boundary component of its ray. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_stratum"]
def RealizesSubdivision.stratum {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens}
    {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W}
    (_hf : RealizesSubdivision W V U hK Δ f)
    (c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell)
    (τ : (Δ.fan c).cones)
    (_hτ : ∃ v ∈ τ.1, ∀ r : (ConeComplex.mk _ hK).rays c, 0 < v r) : Set V.left :=
  haveI : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
  letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
  {x | f.left x ∈ toroidalBoundaryComplex.carrier c ∧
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
              Set.range ((Δ.fan c).affineToricChartι ρ)}

end HodgeAtoms
