module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.nonsingular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap

/-!
# Realizations of a subdivision of the boundary complex

Let `U ⊆ W` be a nonsingular toroidal embedding without self-intersection over `ℂ` and `Δ` a
subdivision of its boundary complex. A proper birational morphism `f : W' ⟶ W` that is an
isomorphism over `U` realizes `Δ` when, near every closed point of `W`, it is the pullback along a
toroidal chart of the toric morphism of the subdivision of the orthant of the stratum, times
the identity of a split torus.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The morphism `f : W' ⟶ W` realizes the subdivision `Δ` of the boundary complex of the
nonsingular toroidal embedding `U ⊆ W` without self-intersection. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision"]
structure RealizesSubdivision (W W' : Over 𝐒)
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral W'.left] [IsSeparated W'.hom] [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom]
    (U : W.left.Opens)
    (hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular)
    (Δ : (ConeComplex.mk _ hK).Subdivision) (f : W' ⟶ W) : Prop where
  /-- `U ⊆ W` is a nonsingular toroidal embedding. -/
  nonsingular : IsNonsingularToroidalEmbedding W U
  /-- No self-intersection: each boundary component, with its reduced structure, is smooth
  over `ℂ`. -/
  smooth_component : ∀ r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
    Smooth (reducedClosedSubschemeι
      ⟨toroidalBoundaryComplex.component r,
        (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W.hom)
  /-- The morphism is proper. -/
  isProper : IsProper f.left
  /-- The morphism is birational over `ℂ`. -/
  birational : ∃ i : Scheme.PartialIso W'.left W.left,
    i.IsOver W'.hom W.hom ∧ f.left.toRationalMap = i.toRationalMap
  /-- The morphism restricts to an isomorphism from `f⁻¹(U)` to `U`. -/
  isIso_restrict : IsIso (f.left ∣_ U)
  /-- The local model at a closed point `p` in the cell `c`: a toroidal chart `η` at `p` with
  target `𝔸^{rays c} × 𝔾ₘ^m`, where `dim W = |rays c| + m` (so `m = n - k`). The identification `e`
  carries the dense torus of the target to the locus where all affine coordinates are nonzero,
  the pullback of each coordinate hyperplane is the boundary component of its ray, and over the
  chart domain `f` is the base change of the toric subdivision morphism times the identity
  of the torus. The pullback of a hyperplane along an étale morphism is reduced, so comparing points
  compares the reduced closed subschemes. -/
  exists_chart : ∀ p : W.left, IsClosed ({p} : Set W.left) →
    ∀ c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell,
    p ∈ toroidalBoundaryComplex.carrier c →
    haveI : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray := hK.finite_ray
    letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
    ∃ (η : ToroidalChartAtPoint W U p) (m : ℕ)
      (_ : topologicalKrullDim W.left = (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ))
      (e : η.chart.X.X ≅
        𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X),
      (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
        ∀ r, (e.hom ≫ fst _ _).left y ∉
          (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
      (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
        (e.hom ≫ fst _ _).left (η.chart.eta x) ∈
          (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1) ∧
      Nonempty (Over.mk (f.left ∣_ η.chart.V) ≅
        Over.mk (pullback.fst (η.chart.eta ≫ e.hom.left)
          (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left))

end HodgeAtoms
