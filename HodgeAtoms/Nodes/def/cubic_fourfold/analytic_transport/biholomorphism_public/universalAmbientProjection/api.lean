module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import all HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection

/-!
# The natural biholomorphism from a smooth universal cubic fiber to its projective zero set

For a nonzero cubic form `F` with smooth hypersurface `H_F = Proj (ℂ[x₀, …, x₅] / (F))`, let
`b : Spec ℂ ⟶ ℙV` be the `ℂ`-point of the projective space of cubic forms represented by the
line `ℂ F`, and `X_b = U ×_{ℙV, b} Spec ℂ` the scheme-theoretic fiber of the universal cubic
hypersurface (the fiber of `def.cubic_fourfold.fiber_identification`, written here as
`Over.mk (pullback.snd π b)`). `X_b` is smooth of relative dimension `4`, so its complex points
carry HodgeConjecture's complex-analytic manifold structure (`AlgebraicGeometry.ComplexPoint`,
with charts from algebraic étale coordinates); this is `X_b^an`.

The natural map `X_b^an → T_F = {p ∈ ℙ⁵(ℂ) : F(p) = 0}` is induced by the ambient projection
`U ⟶ ℙ⁵_ℂ`: a complex point of `X_b` goes to the line whose vanishing ideal is the homogeneous
prime of its image in `ℙ⁵_ℂ`. Since `φ_F : X_b ≅ H_F` followed by the embedding `H_F ⟶ ℙ⁵_ℂ` is
this projection, it is the map induced by `φ_F` and the projective embedding, and it commutes
with the embeddings into `ℙ⁵(ℂ)`. Holomorphy is stated through the standard affine coordinates
`v ↦ (vᵢ / vⱼ)ᵢ` of `ℙ⁵(ℂ)`, since `T_F` (an embedded complex submanifold of `ℙ⁵(ℂ)` for its
analytic cubic charts) has no manifold instance: the map is continuous and its affine
coordinates are analytic, and its inverse is continuous and, inside the chart of `X_b^an` at each
image point, locally an analytic function of the affine coordinates.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HodgeAtoms












/-- The comparison with `ℙ⁵(ℂ)` determines the map: two maps from the complex points of `X_b` to
`ℙ⁵(ℂ)` that are both ambient comparisons are equal. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.comparison_unique"]
theorem ambientComparison_unique
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (g g' : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) →
        Projectivization ℂ (Fin 6 → ℂ))
    (hg : IsAmbientComparison b g) (hg' : IsAmbientComparison b g') : g = g' := by
  funext x
  let p := g x
  let q := g' x
  let v := p.rep
  let w := q.rep
  have hv : v ≠ 0 := p.rep_ne_zero
  have hw : w ≠ 0 := q.rep_ne_zero
  have hp : Projectivization.mk ℂ v hv = g x := by
    simp [v, p]
  have hq : Projectivization.mk ℂ w hw = g' x := by
    simp [w, q]
  have heval (d : ℕ) (f : MvPolynomial (Fin 6) ℂ)
      (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d) :
      MvPolynomial.eval v f = 0 ↔ MvPolynomial.eval w f = 0 := by
    exact (hg x v hv hp d f hf).symm.trans (hg' x w hw hq d f hf)
  obtain ⟨j, hvj⟩ : ∃ j : Fin 6, v j ≠ 0 := by
    by_contra h
    apply hv
    funext i
    exact not_ne_iff.mp (not_exists.mp h i)
  have hX (i : Fin 6) :
      MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 := by
    exact (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X ℂ i)
  have hwj : w j ≠ 0 := by
    intro hzero
    have hzero' : MvPolynomial.eval w (MvPolynomial.X j) = 0 := by
      simpa using hzero
    have hvzero : MvPolynomial.eval v (MvPolynomial.X j) = 0 :=
      (heval 1 (MvPolynomial.X j) (hX j)).mpr hzero'
    exact hvj (by simpa using hvzero)
  have hscale : (w j / v j) • v = w := by
    funext i
    let f : MvPolynomial (Fin 6) ℂ :=
      MvPolynomial.X i - MvPolynomial.C (v i / v j) * MvPolynomial.X j
    have hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 := by
      exact (MvPolynomial.mem_homogeneousSubmodule 1 _).2 <| by
        dsimp [f]
        exact (MvPolynomial.isHomogeneous_X ℂ i).sub
          (MvPolynomial.isHomogeneous_C_mul_X (v i / v j) j)
    have hfv : MvPolynomial.eval v f = 0 := by
      dsimp [f]
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      field_simp [hvj]; ring
    have hfw : MvPolynomial.eval w f = 0 := (heval 1 f hf).mp hfv
    have hcoord : w i = (v i / v j) * w j := by
      have hzero : w i - (v i / v j) * w j = 0 := by
        simpa [f, MvPolynomial.eval_sub, MvPolynomial.eval_mul,
          MvPolynomial.eval_C, MvPolynomial.eval_X] using hfw
      exact sub_eq_zero.mp hzero
    change (w j / v j) * v i = w i
    calc
      (w j / v j) * v i = (v i / v j) * w j := by
        field_simp [hvj]
      _ = w i := hcoord.symm
  have hα : w j / v j ≠ 0 := div_ne_zero hwj hvj
  have hproj : Projectivization.mk ℂ w hw = Projectivization.mk ℂ v hv :=
    (Projectivization.mk_eq_mk_iff ℂ w v hw hv).2
      ⟨Units.mk0 (w j / v j) hα, by simpa using hscale⟩
  calc
    g x = p := rfl
    _ = Projectivization.mk ℂ v hv := p.mk_rep.symm
    _ = Projectivization.mk ℂ w hw := hproj.symm
    _ = q := q.mk_rep
    _ = g' x := rfl


/-- `IsAmbientComparison` unfolds to the stated homogeneous-prime/evaluation criterion. -/
theorem isAmbientComparison_iff
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (g : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) →
        Projectivization ℂ (Fin 6 → ℂ)) :
    IsAmbientComparison b g ↔
      (letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      ∀ (x : ComplexPoint (Over.mk (pullback.snd
          «def.parameter_space_of_cubics.universal_hypersurface».hom b)))
        (v : Fin 6 → ℂ) (hv : v ≠ 0),
        Projectivization.mk ℂ v hv = g x →
          ∀ (d : ℕ) (f : MvPolynomial (Fin 6) ℂ)
            (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d),
            f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
                (x.left ≫ pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
                  universalAmbientProjection).base (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
              MvPolynomial.eval v f = 0) :=
  Iff.rfl

/-- The ambient projection of the universal cubic hypersurface is its zero-scheme
inclusion in the projective product followed by the second projection. -/
theorem universalAmbientProjection_def :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
    let P := pullback PV.hom P5.hom
    let L := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».1
    let σ := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.evaluation_section».2
    HodgeAtoms.universalAmbientProjection =
      (HodgeAtoms.sectionZeroSchemeIdeal P L σ).subschemeι ≫
        pullback.snd PV.hom P5.hom := by
  unfold HodgeAtoms.universalAmbientProjection
  rfl

end HodgeAtoms
