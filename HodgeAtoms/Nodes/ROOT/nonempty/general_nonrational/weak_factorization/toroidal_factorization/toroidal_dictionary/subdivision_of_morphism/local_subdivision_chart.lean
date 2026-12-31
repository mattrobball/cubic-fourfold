module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
public import Mathlib.Topology.KrullDimension

/-!
# Chart-local subdivision model of a morphism over a toroidal embedding

This records the chart-local data at a single point `p` of a cell `c` realizing a single fan `Φ`
subdividing the positive orthant of `c`, matching the local-model clause of `RealizesSubdivision`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A chart-local subdivision model for `f : W' ⟶ W` at a point `p` of a cell `c` of `K(W, U)`,
realizing a fan `Φ` subdividing the positive orthant of `c`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_chart"]
structure LocalSubdivisionChart (W W' : Over 𝐒)
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral W'.left] [IsSeparated W'.hom] [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom]
    (U : W.left.Opens)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell)
    [Fintype ((ConeComplex.mk _ hK).rays c)]
    (p : W.left)
    (Φ : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c))
    (f : W' ⟶ W) where
  /-- Toroidal chart of `(W, U)` at `p`. -/
  η : ToroidalChartAtPoint W U p
  /-- Rank of the complementary split torus. -/
  m : ℕ
  /-- The dimension of `W` splits as `|rays c| + m`. -/
  dim_eq : topologicalKrullDim W.left = (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ)
  /-- Identification of the toric chart target with `𝔸^{rays c} × 𝔾ₘ^m`. -/
  e : η.chart.X.X ≅
    𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X
  /-- The dense torus corresponds to the locus where all affine coordinates are nonzero. -/
  torus_iff : ∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
    ∀ r, (e.hom ≫ fst _ _).left y ∉
      (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}
  /-- Each affine coordinate hyperplane pulls back to the boundary component of its ray. -/
  coord_iff : ∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
    (e.hom ≫ fst _ _).left (η.chart.eta x) ∈
      (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
    η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1
  /-- `Φ` subdivides the standard affine-space fan of the positive orthant of `c`. -/
  isSubdivision : Φ.IsSubdivision
    (TauCeti.Toric.Fan.affineSpace (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c)) Φ.lattice)
  /-- Over `η.chart.V`, `f` is isomorphic to the pullback of the toric subdivision morphism of `Φ`
  times the identity of `𝔾ₘ^m`. -/
  pullback_iso : Nonempty (Over.mk (f.left ∣_ η.chart.V) ≅
    Over.mk (pullback.fst (η.chart.eta ≫ e.hom.left)
      (((isSubdivision.toFanHom.algebraicMap.asOver 𝐒 ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso
          (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c)) Φ.lattice).hom.asOver 𝐒) ▷
        (splitTorusOver 𝐒 (Fin m)).X).left)))

end HodgeAtoms
