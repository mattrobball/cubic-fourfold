module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalCubicFiber_smoothOfRelativeDimension
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection.api
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_scheme_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_continuity
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Hironaka.Algebra.Proj.BaseChange
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.awayChartPolynomial
import Mathlib.Analysis.Analytic.Polynomial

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

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HodgeAtoms





/-- A map `g : X_b(ℂ) → T_F` from the complex 4-manifold of complex points of the universal fiber
at `b` to the projective zero set of `F` is holomorphic: `g` is continuous and, for each `j`, the
affine coordinates of `g` in the chart `vⱼ ≠ 0` are complex-analytic on the (open) set of points
that `g` sends into that chart. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.holomorphic_to_projective"]
def IsHolomorphicToZeroSet (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (_hb : b ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom = 𝟙 _)
    [SmoothOfRelativeDimension 4 (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)).hom]
    (g : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) →
        cubicFourfoldComplexPoints F hF hhom) : Prop :=
  Continuous g ∧ ∀ j : Fin 6, ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 6 → ℂ) ω
    (fun x => projectiveAffineCoords (g x).1 j) {x | (g x).1.rep j ≠ 0}

/-- A map `h : T_F → X_b(ℂ)` from the projective zero set of `F` to the complex 4-manifold of
complex points of the universal fiber at `b` is holomorphic: `h` is continuous and, near every
point `p` of `T_F` and in every affine chart `vⱼ ≠ 0` containing `p`, `h` stays in the source of
the chart of `X_b(ℂ)` at `h p`, and there its chart coordinates are the restriction to `T_F` of a
complex-analytic function of the affine coordinates of `ℙ⁵(ℂ)`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.holomorphic_from_zero_set"]
def IsHolomorphicFromZeroSet (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (_hb : b ≫ «def.parameter_space_of_cubics.projective_space_of_forms».hom = 𝟙 _)
    [SmoothOfRelativeDimension 4 (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)).hom]
    (h : cubicFourfoldComplexPoints F hF hhom →
      ComplexPoint (Over.mk (pullback.snd
        «def.parameter_space_of_cubics.universal_hypersurface».hom b))) : Prop :=
  Continuous h ∧
    ∀ (p : cubicFourfoldComplexPoints F hF hhom) (j : Fin 6), p.1.rep j ≠ 0 →
      ∃ G : (Fin 6 → ℂ) → (Fin 4 → ℂ), AnalyticAt ℂ G (projectiveAffineCoords p.1 j) ∧
        ∀ᶠ q in 𝓝 p, h q ∈ (chartAt (Fin 4 → ℂ) (h p)).source ∧
          chartAt (Fin 4 → ℂ) (h p) (h q) = G (projectiveAffineCoords q.1 j)


/-- Extracted from `exists_ambientComparison_equiv`: given the scheme isomorphism
`eF` of the universal fiber with the fixed cubic over `ℙ⁵` and the coordinate
bijection `ψc` of the projective zero set with the complex points of the fixed
cubic, the composite `ψc.symm ∘ Point.map eF.hom` is an ambient comparison, and
every ambient comparison to the projective zero set agrees with it. -/
theorem ambientComparison_factorization (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (eF : Over.mk (pullback.snd «def.parameter_space_of_cubics.universal_hypersurface».hom b) ≅
        ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
    (heF : eF.hom.left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom =
      pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
        HodgeAtoms.universalAmbientProjection)
    (ψc : ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F) ≃
        ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1))
    (hψc : ∀ (p : ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F))
        (v : Fin 6 → ℂ) (hv : v ≠ 0), Projectivization.mk ℂ v hv = p.1 →
      (ψc p).left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
          @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
            (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        ComplexProjectiveSpace.chartIntegralProj v hv) :
    IsAmbientComparison b (fun x => (ψc.symm (AlgebraicGeometry.Point.map eF.hom x)).1) ∧
      ∀ ψ : ComplexPoint (Over.mk (pullback.snd
          «def.parameter_space_of_cubics.universal_hypersurface».hom b)) →
          ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F),
        IsAmbientComparison b (fun x => (ψ x).1) →
          ∀ x, ψ x = ψc.symm (AlgebraicGeometry.Point.map eF.hom x) := by
  classical
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    MvPolynomial.gradedAlgebra
  have key : ∀ (q : Spec (CommRingCat.of ℂ) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
      (v : Fin 6 → ℂ) (hv : v ≠ 0),
      q ≫ @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
        (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        ComplexProjectiveSpace.chartIntegralProj v hv →
      q ≫ Proj.projToSpec (Fin 6) ℂ = 𝟙 _ →
      ∀ (d : ℕ) (f : MvPolynomial (Fin 6) ℂ)
        (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d),
        f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
          q.base (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
          MvPolynomial.eval v f = 0 := by
    intro q v hv hcompat hqC d f hf
    classical
    letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) :=
      MvPolynomial.gradedAlgebra
    letI : Algebra (ULift.{0, 0} ℤ) ℂ :=
      (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra)
    obtain ⟨j, hjv⟩ : ∃ j : Fin 6, v j ≠ 0 := by
      by_contra h
      push_neg at h
      exact hv (funext h)
    let gm := @Proj.gradedMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ _
    have hgmX : ∀ i : Fin 6, gm (MvPolynomial.X i) = MvPolynomial.X i :=
      fun i => Proj.gradedMap_X (ULift.{0, 0} ℤ) ℂ i
    have hxjZ : (MvPolynomial.X j : MvPolynomial (Fin 6) (ULift.{0, 0} ℤ)) ∈
        MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ) 1 :=
      (MvPolynomial.mem_homogeneousSubmodule 1 _).2
        (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j)
    have hxjC : gm (MvPolynomial.X j) ∈
        MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 := gm.map_mem hxjZ
    let ev : MvPolynomial (Fin 6) ℂ →+* ℂ := MvPolynomial.eval v
    have hevX : ∀ i : Fin 6, ev (gm (MvPolynomial.X i)) = v i := by
      intro i
      rw [hgmX i]
      simp [ev]
    let evAway : HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) →+* ℂ :=
      (IsLocalization.Away.lift (S := Localization.Away (gm (MvPolynomial.X j)))
        (gm (MvPolynomial.X j))
        (show IsUnit (ev (gm (MvPolynomial.X j))) by
          rw [hevX j]; exact isUnit_iff_ne_zero.mpr hjv)).comp
        (algebraMap _ _)
    let pb := Proj.isPullback_awayι_projMap (Fin 6) (ULift.{0, 0} ℤ) ℂ j
    have hchart : q ≫ @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) ≫
          Proj.awayι (ComplexProjectiveSpace.UniversalGrading 5)
            (MvPolynomial.X j) hxjZ Nat.one_pos := by
      rw [hcompat, ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv j hjv]
      rfl
    obtain ⟨l, hl1, hl2⟩ : ∃ l : Spec (CommRingCat.of ℂ) ⟶
          Spec (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)))),
        l ≫ Proj.awayι _ (gm (MvPolynomial.X j)) hxjC Nat.one_pos = q ∧
        l ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map gm
            (MvPolynomial.X j))) =
          Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) := by
      refine ⟨pb.lift _ q hchart.symm, pb.lift_snd _ _ _, pb.lift_fst _ _ _⟩
    let φ : HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) →+* ℂ :=
      (Spec.preimage l).hom
    have hlφ : l = Spec.map (CommRingCat.ofHom φ) := (Spec.map_preimage l).symm
    have hφcomp : φ.comp (HomogeneousLocalization.Away.map gm (MvPolynomial.X j)) =
        ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv := by
      have h2 : Spec.map (CommRingCat.ofHom φ) ≫
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map gm
              (MvPolynomial.X j))) =
          Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) := by
        rw [← hlφ]
        exact hl2
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h2
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
    have hφconst : ∀ c : ℂ, φ ((algebraMap ℂ
        (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)))) c) = c := by
      intro c
      have hconst : l ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ
            (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j))))) = 𝟙 _ := by
        rw [← Proj.awayι_projToSpec (Fin 6) ℂ (gm (MvPolynomial.X j)) hxjC,
          ← Category.assoc, hl1, hqC]
      have hid : φ.comp (algebraMap ℂ
            (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j)))) = RingHom.id ℂ := by
        have h3 : Spec.map (CommRingCat.ofHom (φ.comp (algebraMap ℂ
              (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (gm (MvPolynomial.X j)))))) =
            Spec.map (CommRingCat.ofHom (RingHom.id ℂ)) := by
          rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hlφ, hconst]
          simp
        simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective h3)
      have hcc := DFunLike.congr_fun hid c
      simpa using hcc
    have hX1 : ∀ k : Fin 6, (MvPolynomial.X k : MvPolynomial (Fin 6) ℂ) ∈
        MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (1 • 1) := fun k => by
      simpa [MvPolynomial.mem_homogeneousSubmodule] using
        MvPolynomial.isHomogeneous_X ℂ k
    let cc : Fin 6 → HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) :=
      fun k => HomogeneousLocalization.Away.mk _ hxjC 1 (MvPolynomial.X k) (hX1 k)
    have hφcc : ∀ k : Fin 6, φ (cc k) = v k / v j := by
      intro k
      have hcc : HomogeneousLocalization.Away.map gm (MvPolynomial.X j)
            (ComplexProjectiveSpace.chartCoordinate j k) = cc k :=
        (HomogeneousLocalization.Away.map_mk gm (MvPolynomial.X j)
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j) 1 (MvPolynomial.X k)
          (by simpa using MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) k)).trans
          (by
            show HomogeneousLocalization.Away.mk _ _ 1 (gm (MvPolynomial.X k)) _ =
              HomogeneousLocalization.Away.mk _ hxjC 1 (MvPolynomial.X k) (hX1 k)
            simp only [hgmX k])
      have h1 : φ (cc k) = ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv
          (ComplexProjectiveSpace.chartCoordinate j k) := by
        rw [← hcc]
        exact DFunLike.congr_fun hφcomp _
      rw [h1, ComplexProjectiveSpace.chartCoordinate,
        ComplexProjectiveSpace.awayCoordinateEvaluation_mk v j hjv 1 (MvPolynomial.X k)
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) k)]
      simp [div_eq_mul_inv]
    have hevcc : ∀ k : Fin 6, evAway (cc k) = v k / v j := by
      intro k
      show evAway (HomogeneousLocalization.Away.mk _ hxjC 1 (MvPolynomial.X k)
        (hX1 k)) = v k / v j
      simp only [evAway, RingHom.coe_comp, Function.comp_apply,
        HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk]
      rw [Localization.awayLift_mk ev (gm (MvPolynomial.X j)) (MvPolynomial.X k)
        (v j)⁻¹ (by rw [hevX j]; exact mul_inv_cancel₀ hjv) 1]
      simp [ev, div_eq_mul_inv]
    set_option backward.isDefEq.respectTransparency false in
    have hevconst : ∀ c : ℂ, evAway ((algebraMap ℂ
        (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)))) c) = c := by
      intro c
      have hval : ((algebraMap ℂ
            (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j)))) c).val =
          algebraMap (MvPolynomial (Fin 6) ℂ)
            (Localization.Away (gm (MvPolynomial.X j))) (MvPolynomial.C c) := by
        simp [HomogeneousLocalization.algebraMap_eq,
          HomogeneousLocalization.fromZeroRingHom, HomogeneousLocalization.val_mk,
          SetLike.GradeZero.coe_algebraMap,
          IsScalarTower.algebraMap_eq ℂ (MvPolynomial (Fin 6) ℂ)
            (Localization.Away (gm (MvPolynomial.X j))), MvPolynomial.algebraMap_eq]
      show evAway ((algebraMap ℂ
        (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)))) c) = c
      simp only [evAway, RingHom.coe_comp, Function.comp_apply,
        HomogeneousLocalization.algebraMap_apply, hval]
      rw [show algebraMap (MvPolynomial (Fin 6) ℂ)
            (Localization.Away (gm (MvPolynomial.X j))) (MvPolynomial.C c) =
          Localization.mk (MvPolynomial.C c) ⟨gm (MvPolynomial.X j) ^ 0, by use 0⟩ from by
        have h1 : (⟨gm (MvPolynomial.X j) ^ 0, by use 0⟩ :
            Submonoid.powers (gm (MvPolynomial.X j))) = 1 := by
          apply Subtype.ext
          simp
        rw [h1]
        exact (Localization.mk_one_eq_algebraMap _).symm,
        Localization.awayLift_mk ev (gm (MvPolynomial.X j)) (MvPolynomial.C c) (v j)⁻¹
          (by rw [hevX j]; exact mul_inv_cancel₀ hjv) 0]
      simp [ev]
    have hgen : ∀ (a : ℕ) (ai : Fin 6 → ℕ) (hai : ∑ i, ai i = a),
        HomogeneousLocalization.Away.mk _ hxjC a (∏ i, MvPolynomial.X i ^ ai i)
            (by
              convert SetLike.prod_pow_mem_graded
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (fun _ => (1 : ℕ))
                (fun i => MvPolynomial.X i) ai (F := Finset.univ)
                (fun i _ => hX1 i) using 1
              simp [hai]) =
          ∏ i, cc i ^ ai i := by
      intro a ai hai
      have hvalprod : (∏ i, cc i ^ ai i).val = ∏ i, (cc i).val ^ ai i := by
        induction (Finset.univ : Finset (Fin 6)) using Finset.induction with
        | empty => exact HomogeneousLocalization.val_one
        | @insert j s hjs ih =>
            rw [Finset.prod_insert hjs, Finset.prod_insert hjs,
              HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, ih]
      have hccval : ∀ i : Fin 6, (cc i).val =
          Localization.mk (MvPolynomial.X i)
            ⟨gm (MvPolynomial.X j) ^ 1, by use 1⟩ :=
        fun i => HomogeneousLocalization.Away.val_mk ..
      rw [HomogeneousLocalization.ext_iff_val, HomogeneousLocalization.Away.val_mk,
        hvalprod]
      simp_rw [hccval, Localization.mk_pow]
      rw [Localization.mk_prod Finset.univ]
      apply Localization.mk_eq_mk_iff.mpr
      rw [Localization.r_iff_exists]
      simp [Finset.prod_pow_eq_pow_sum, hai]
    have hadjZ : Algebra.adjoin (↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))
        (Set.range (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℂ)) = ⊤ := by
      apply top_unique
      intro p hp
      clear hp
      induction p using MvPolynomial.induction_on with
      | C a =>
          exact (Algebra.adjoin (↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))
            (Set.range (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℂ))).algebraMap_mem
            ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ _⟩
      | add p q hp hq => exact add_mem hp hq
      | mul_X p j hp =>
          exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hadjAw := HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top hxjC (Fin 6)
      (MvPolynomial.X) hadjZ (fun _ => 1) (fun i => hX1 i)
    have hadj : Algebra.adjoin ℂ (Set.range cc) = ⊤ := by
      apply top_unique
      intro z hzmem
      clear hzmem
      have hz : z ∈ Algebra.adjoin (↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))
          {x | ∃ (a : ℕ) (ai : Fin 6 → ℕ), ∃ hai : ∑ i, ai i • (1 : ℕ) = a • 1,
            ∃ _ : ∀ i, ai i ≤ 1,
            HomogeneousLocalization.Away.mk _ hxjC a (∏ i, MvPolynomial.X i ^ ai i)
              (hai ▸ SetLike.prod_pow_mem_graded
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (fun _ => (1 : ℕ))
                (fun i => MvPolynomial.X i) ai (F := Finset.univ)
                (fun i _ => hX1 i)) = x} := by
        rw [hadjAw]
        exact Algebra.mem_top
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
          obtain ⟨a, ai, hai, -, rfl⟩ := hx
          have hprod : ∏ i, cc i ^ ai i ∈ Algebra.adjoin ℂ (Set.range cc) := by
            apply Subalgebra.prod_mem
            intro i _
            exact Subalgebra.pow_mem _
              (Algebra.subset_adjoin (show cc i ∈ Set.range cc from ⟨i, rfl⟩)) _
          convert hprod using 1
          exact hgen a ai (by simpa using hai)
      | algebraMap r =>
          obtain ⟨c, hc⟩ : ∃ c : ℂ, (r : MvPolynomial (Fin 6) ℂ) =
              MvPolynomial.C c :=
            ⟨MvPolynomial.constantCoeff (r : MvPolynomial (Fin 6) ℂ),
              MvPolynomial.IsHomogeneous.eq_C_constantCoeff
                ((MvPolynomial.mem_homogeneousSubmodule 0 _).mp r.property)⟩
          have h1 : algebraMap (↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))
                (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                  (gm (MvPolynomial.X j))) r =
              algebraMap ℂ (HomogeneousLocalization.Away
                (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (gm (MvPolynomial.X j))) c := by
            apply HomogeneousLocalization.val_injective
            simp [HomogeneousLocalization.algebraMap_eq,
              HomogeneousLocalization.fromZeroRingHom, HomogeneousLocalization.val_mk,
              SetLike.GradeZero.coe_algebraMap, hc, Localization.mk_one_eq_algebraMap,
              IsScalarTower.algebraMap_eq ℂ (MvPolynomial (Fin 6) ℂ)
                (Localization.Away (gm (MvPolynomial.X j))),
              MvPolynomial.algebraMap_eq]
            exact (Localization.mk_one_eq_algebraMap _).symm
          rw [h1]
          exact (Algebra.adjoin ℂ (Set.range cc)).algebraMap_mem c
      | add x y _ _ ihx ihy => exact add_mem ihx ihy
      | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
    have hφev : φ = evAway := by
      let φa : HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) →ₐ[ℂ] ℂ :=
        { φ with commutes' := fun c => by simpa using hφconst c }
      let ψa : HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) →ₐ[ℂ] ℂ :=
        { evAway with commutes' := fun c => by simpa using hevconst c }
      have hAlg : φa = ψa := by
        apply AlgHom.ext_of_adjoin_eq_top hadj
        rintro z ⟨k, rfl⟩
        exact (hφcc k).trans (hevcc k).symm
      exact congrArg AlgHom.toRingHom hAlg
    have hSpecPt : (Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint ℂ) =
        ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ := by
      apply PrimeSpectrum.ext
      show ((Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint ℂ)).asIdeal =
        RingHom.ker φ
      have hclosed : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ := by
        ext x
        change x ∈ IsLocalRing.maximalIdeal ℂ ↔ x = 0
        simp [IsLocalRing.mem_maximalIdeal, isUnit_iff_ne_zero]
      change (IsLocalRing.closedPoint ℂ).asIdeal.comap φ = RingHom.ker φ
      rw [hclosed]
      ext x
      simp [RingHom.mem_ker]
    have hqeq : q = Spec.map (CommRingCat.ofHom φ) ≫
        Proj.awayι _ (gm (MvPolynomial.X j)) hxjC Nat.one_pos := by
      rw [← hl1, hlφ]
    have hmem : q.base (IsLocalRing.closedPoint ℂ) ∈
        ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)) := by
      show q.base (IsLocalRing.closedPoint ℂ) ∈
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j))
      rw [← Proj.opensRange_awayι _ _ hxjC Nat.one_pos, hqeq]
      exact ⟨(Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint ℂ), rfl⟩
    set_option backward.isDefEq.respectTransparency false in
    have hbase : ∀ z : PresheafedSpace.carrier
          (SheafedSpace.toPresheafedSpace (LocallyRingedSpace.toSheafedSpace
            (LocallyRingedSpace.restrict
              (Proj.toLocallyRingedSpace (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
              (TopologicalSpace.Opens.isOpenEmbedding
                (X := PresheafedSpace.carrier
                  (SheafedSpace.toPresheafedSpace (LocallyRingedSpace.toSheafedSpace
                    (Proj.toLocallyRingedSpace
                      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)))))
                (ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                  (gm (MvPolynomial.X j))))))),
        (Proj.basicOpenToSpec _ (gm (MvPolynomial.X j))).base z =
          ProjIsoSpecTopComponent.ToSpec.toFun (gm (MvPolynomial.X j)) z := by
      intro z
      have h1 : (Proj.basicOpenToSpec _ (gm (MvPolynomial.X j))).base z =
          PrimeSpectrum.comap
            (HomogeneousLocalization.mapId _
              (Submonoid.powers_le.mpr (show gm (MvPolynomial.X j) ∈
                Ideal.primeCompl z.val.asHomogeneousIdeal.toIdeal from
                (ProjectiveSpectrum.mem_basicOpen _ _ _).mp z.property)))
            (IsLocalRing.closedPoint
              (HomogeneousLocalization.AtPrime _
                z.val.asHomogeneousIdeal.toIdeal)) := by
        change PrimeSpectrum.comap
          (ProjectiveSpectrum.Proj.awayToΓ _ (gm (MvPolynomial.X j)) ≫
            ((Proj.toLocallyRingedSpace _).restrict
              (TopologicalSpace.Opens.isOpenEmbedding
                (X := PresheafedSpace.carrier
                  (SheafedSpace.toPresheafedSpace (LocallyRingedSpace.toSheafedSpace
                    (Proj.toLocallyRingedSpace _))))
                (ProjectiveSpectrum.basicOpen _ (gm (MvPolynomial.X j))))).presheaf.Γgerm
              z).hom
          (IsLocalRing.closedPoint
            (((Proj.toLocallyRingedSpace _).restrict
              (TopologicalSpace.Opens.isOpenEmbedding
                (X := PresheafedSpace.carrier
                  (SheafedSpace.toPresheafedSpace (LocallyRingedSpace.toSheafedSpace
                    (Proj.toLocallyRingedSpace _))))
                (ProjectiveSpectrum.basicOpen _ (gm (MvPolynomial.X j))))).presheaf.stalk
              z)) = _
        rw [ProjectiveSpectrum.Proj.awayToΓ_ΓToStalk, CommRingCat.hom_comp,
          PrimeSpectrum.comap_comp]
        congrm PrimeSpectrum.comap _ $(@IsLocalRing.comap_closedPoint
          (HomogeneousLocalization.AtPrime _ z.val.asHomogeneousIdeal.toIdeal) _ _
          (((Proj.toLocallyRingedSpace _).restrict
            (TopologicalSpace.Opens.isOpenEmbedding
              (X := PresheafedSpace.carrier
                (SheafedSpace.toPresheafedSpace (LocallyRingedSpace.toSheafedSpace
                  (Proj.toLocallyRingedSpace _))))
              (ProjectiveSpectrum.basicOpen _ (gm (MvPolynomial.X j))))).presheaf.stalk
            z) _ _ _ (isLocalHom_of_isIso _))
      rw [h1]
      refine PrimeSpectrum.ext (Ideal.ext fun w => ?_)
      show ¬ IsUnit (HomogeneousLocalization.mapId _
        (Submonoid.powers_le.mpr (show gm (MvPolynomial.X j) ∈
          Ideal.primeCompl z.val.asHomogeneousIdeal.toIdeal from
          (ProjectiveSpectrum.mem_basicOpen _ _ _).mp z.property)) w) ↔
        w ∈ ProjIsoSpecTopComponent.ToSpec.carrier z
      obtain ⟨w, rfl⟩ := HomogeneousLocalization.mk_surjective w
      refine Iff.trans ?_ (ProjIsoSpecTopComponent.ToSpec.mk_mem_carrier _ w).symm
      rw [← HomogeneousLocalization.isUnit_iff_isUnit_val]
      show ¬ IsUnit (Localization.mk w.num.val
        ⟨w.den.val, (Submonoid.powers_le.mpr (show gm (MvPolynomial.X j) ∈
          Ideal.primeCompl z.val.asHomogeneousIdeal.toIdeal from
          (ProjectiveSpectrum.mem_basicOpen _ _ _).mp z.property))
          (by obtain ⟨n, hn⟩ := w.den_mem; rw [← hn]; exact ⟨n, rfl⟩)⟩) ↔ _
      rw [Localization.mk_eq_mk', IsLocalization.AtPrime.isUnit_mk'_iff]
      exact not_not
    have hpt' : (⟨q.base (IsLocalRing.closedPoint ℂ), hmem⟩ :
          PresheafedSpace.carrier
            (SheafedSpace.toPresheafedSpace (LocallyRingedSpace.toSheafedSpace
              (LocallyRingedSpace.restrict
                (Proj.toLocallyRingedSpace (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
                (TopologicalSpace.Opens.isOpenEmbedding
                  (X := PresheafedSpace.carrier
                    (SheafedSpace.toPresheafedSpace (LocallyRingedSpace.toSheafedSpace
                      (Proj.toLocallyRingedSpace
                        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)))))
                  (ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                    (gm (MvPolynomial.X j)))))))) =
        (Proj.basicOpenIsoSpec _ (gm (MvPolynomial.X j)) hxjC Nat.one_pos).inv.base
          ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ := by
      apply Subtype.ext
      show q.base (IsLocalRing.closedPoint ℂ) =
        ((Proj.basicOpenIsoSpec _ (gm (MvPolynomial.X j)) hxjC Nat.one_pos).inv.base
          ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩).val
      rw [hqeq]
      change (Proj.awayι _ (gm (MvPolynomial.X j)) hxjC Nat.one_pos).base
        ((Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint ℂ)) = _
      rw [hSpecPt]
      rfl
    have h2 : ProjIsoSpecTopComponent.ToSpec.toFun (gm (MvPolynomial.X j))
          ⟨q.base (IsLocalRing.closedPoint ℂ), hmem⟩ =
        ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ := by
      refine (hbase _).symm.trans ?_
      rw [hpt', ← Proj.basicOpenIsoSpec_hom _ _ hxjC Nat.one_pos]
      have hcomp := congrFun (congrArg (fun g => g.base)
        (Iso.inv_hom_id (Proj.basicOpenIsoSpec _ (gm (MvPolynomial.X j)) hxjC
          Nat.one_pos))) ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
      exact hcomp
    have hpt : (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          from q.base (IsLocalRing.closedPoint ℂ)) =
        (ProjIsoSpecTopComponent.FromSpec.toFun hxjC Nat.one_pos
          ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩).1 := by
      have h3 := ProjIsoSpecTopComponent.fromSpec_toSpec _ hxjC Nat.one_pos
        ⟨q.base (IsLocalRing.closedPoint ℂ), hmem⟩
      have h2' : ProjIsoSpecTopComponent.toSpec _ (gm (MvPolynomial.X j))
            ⟨q.base (IsLocalRing.closedPoint ℂ), hmem⟩ =
          ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ := h2
      rw [h2'] at h3
      exact (congrArg Subtype.val h3).symm
    rw [hpt]
    change f ∈ ProjIsoSpecTopComponent.FromSpec.carrier hxjC
      ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ ↔ MvPolynomial.eval v f = 0
    rw [ProjIsoSpecTopComponent.FromSpec.mem_carrier_iff_of_mem hxjC Nat.one_pos
      ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ f hf]
    change _ ∈ RingHom.ker φ ↔ MvPolynomial.eval v f = 0
    rw [RingHom.mem_ker, hφev]
    simp only [evAway, RingHom.coe_comp, Function.comp_apply,
      HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mk]
    rw [Localization.awayLift_mk ev (gm (MvPolynomial.X j)) (f ^ 1) (v j)⁻¹
      (by rw [hevX j]; exact mul_inv_cancel₀ hjv) d]
    simp only [pow_one]
    constructor
    · intro hzero
      exact (mul_eq_zero.mp hzero).resolve_right (pow_ne_zero _ (inv_ne_zero hjv))
    · intro hzero
      rw [show ev f = 0 from hzero]
      simp
  let ePt : ComplexPoint (Over.mk (pullback.snd
        «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃
      ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) :=
    { toFun := AlgebraicGeometry.Point.map eF.hom
      invFun := AlgebraicGeometry.Point.map eF.inv
      left_inv := by
        intro x
        change x ≫ eF.hom ≫ eF.inv = x
        rw [Iso.hom_inv_id, Category.comp_id]
      right_inv := by
        intro y
        change y ≫ eF.inv ≫ eF.hom = y
        rw [Iso.inv_hom_id, Category.comp_id] }
  have hamb : IsAmbientComparison b (fun x => ((ePt.trans ψc.symm) x).1) := by
    rw [isAmbientComparison_iff]
    intro x v hv hmk d f hf
    set p := ψc.symm (ePt x) with hp
    have hψp : ψc p = ePt x := by
      rw [hp]
      exact ψc.apply_symm_apply _
    have hmk' : Projectivization.mk ℂ v hv = p.1 := hmk
    have hcomp := hψc p v hv hmk'
    rw [hψp] at hcomp
    set q := (ePt x).left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom with hq
    have hcompat : q ≫ @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        ComplexProjectiveSpace.chartIntegralProj v hv := by
      rw [hq, Category.assoc]
      exact hcomp
    have hcompatC : q ≫ Proj.projToSpec (Fin 6) ℂ = 𝟙 _ := by
      have hstruct : Proj.projToSpec (Fin 6) ℂ =
          (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom := by
        rw [relativeProjOverComplex_hom, Proj.toSpecCoeff_def]
        rfl
      have h2 : (ePt x).left ≫ HodgeAtoms.cubicHypersurfaceInclusion F hF hhom ≫
          (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom = 𝟙 _ := by
        rw [HodgeAtoms.cubicHypersurfaceInclusion_comp_structure]
        exact Over.w (ePt x)
      rw [hq, hstruct]
      exact (Category.assoc _ _ _).trans h2
    have hm : x.left ≫ pullback.fst
          «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
          universalAmbientProjection = q := by
      rw [← heF, ← Category.assoc, hq]
      congr 1
    rw [hm]
    exact key q v hv hcompat hcompatC d f hf
  refine ⟨hamb, ?_⟩
  intro ψ hψ x
  have heq := ambientComparison_unique b (fun x => (ψ x).1)
    (fun x => (ψc.symm (AlgebraicGeometry.Point.map eF.hom x)).1) hψ hamb
  exact Subtype.ext (congrFun heq x)

/-- The ambient projection induces a bijection from the complex points of the smooth fiber
`X_b` at the point `b = [F]` onto the concrete zero set `T_F`, compatible with `ℙ⁵(ℂ)`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.natural_bijection"]
theorem exists_ambientComparison_equiv (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : IsCubicFormPoint F hhom b) :
    ∃ ψ : ComplexPoint (Over.mk (pullback.snd
        «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃
        cubicFourfoldComplexPoints F hF hhom,
      IsAmbientComparison b (fun x => (ψ x).1) := by
  classical
  obtain ⟨eF, heF, -⟩ := «def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
    F hF hhom b hb
  obtain ⟨ψc, hψc⟩ := cubicCoordinateBijection F hF hhom
  let ePt : ComplexPoint (Over.mk (pullback.snd
        «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃
      ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) :=
    { toFun := AlgebraicGeometry.Point.map eF.hom
      invFun := AlgebraicGeometry.Point.map eF.inv
      left_inv := by
        intro x
        change x ≫ eF.hom ≫ eF.inv = x
        rw [Iso.hom_inv_id, Category.comp_id]
      right_inv := by
        intro y
        change y ≫ eF.inv ≫ eF.hom = y
        rw [Iso.inv_hom_id, Category.comp_id] }
  exact ⟨ePt.trans ψc.symm,
    (ambientComparison_factorization F hF hhom b eF heF ψc hψc).1⟩

/-- A bijection from the complex points of the smooth fiber `X_b` onto `T_F` that is compatible
with `ℙ⁵(ℂ)` is a homeomorphism for the analytic topology of `X_b(ℂ)` and the topology of `T_F`
induced from `ℙ⁵(ℂ)`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.comparison_homeomorph"]
theorem ambientComparison_continuous (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : IsCubicFormPoint F hhom b)
    (ψ : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃
        cubicFourfoldComplexPoints F hF hhom)
    (hψ : IsAmbientComparison b (fun x => (ψ x).1)) :
    Continuous ψ ∧ Continuous ψ.symm := by
  classical
  obtain ⟨eF, heF, -⟩ := «def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
    F hF hhom b hb
  obtain ⟨ψc, hψc⟩ := cubicCoordinateBijection F hF hhom
  have hfactor := ambientComparison_factorization F hF hhom b eF heF ψc hψc
  have hψeq : ∀ x, ψ x = ψc.symm (AlgebraicGeometry.Point.map eF.hom x) :=
    hfactor.2 (fun x => ψ x) hψ
  have hcont := cubicCoordinateContinuity F hF hhom ψc hψc
  have hinv : ∀ y, ψ.symm y =
      AlgebraicGeometry.Point.map eF.inv (ψc y) := by
    intro y
    apply ψ.injective
    have hmap : AlgebraicGeometry.Point.map eF.hom
        (AlgebraicGeometry.Point.map eF.inv (ψc y)) = ψc y := by
      change (ψc y) ≫ eF.inv ≫ eF.hom = ψc y
      rw [Iso.inv_hom_id, Category.comp_id]
    rw [ψ.apply_symm_apply, hψeq, hmap]
    exact (ψc.symm_apply_apply y).symm
  have hψfun : ⇑ψ = ψc.symm ∘ AlgebraicGeometry.Point.map eF.hom :=
    funext hψeq
  have hψsymmfun : ⇑ψ.symm = AlgebraicGeometry.Point.map eF.inv ∘ ψc :=
    funext hinv
  constructor
  · rw [hψfun]
    exact hcont.2.comp (AlgebraicGeometry.Point.continuousMap eF.hom).continuous
  · rw [hψsymmfun]
    exact (AlgebraicGeometry.Point.continuousMap eF.inv).continuous.comp hcont.1

/-- The ambient comparison homeomorphism `X_b(ℂ) ≃ₜ T_F` is holomorphic. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.comparison_holomorphic"]
theorem ambientComparison_holomorphic (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : IsCubicFormPoint F hhom b)
    (ψ : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
        cubicFourfoldComplexPoints F hF hhom)
    (hψ : IsAmbientComparison b (fun x => (ψ x).1)) :
    haveI := universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
    IsHolomorphicToZeroSet F hF hhom hsmooth b hb.1 ψ := by
  classical
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    MvPolynomial.gradedAlgebra
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) :=
    MvPolynomial.gradedAlgebra
  haveI : SmoothOfRelativeDimension 4 (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)).hom :=
    universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
  haveI : SmoothOfRelativeDimension 4
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  -- Evaluation of a regular section is holomorphic on the analytic open over its domain.
  have heval : ∀ {X : Over (Spec (CommRingCat.of ℂ))} {d : ℕ}
      [SmoothOfRelativeDimension d X.hom] (V : X.left.Opens) (s : Γ(X.left, V)),
      ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (Point.evaluate V s) (Point.overOpen V) := by
    intro X d _ V s x hx
    apply ContMDiffAt.contMDiffWithinAt
    refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin d → ℂ)) (I' := 𝓘(ℂ))).2 ⟨?_, ?_⟩
    · have hcontWithin : ContinuousWithinAt (Point.evaluate V s) (Point.overOpen V) x := by
        intro t ht
        rw [Filter.mem_map]
        obtain ⟨u, hut, huo, hfxu⟩ := mem_nhds_iff.mp ht
        rw [mem_nhdsWithin]
        exact ⟨Point.overOpen V ∩ Point.evaluate V s ⁻¹' u,
          Point.isOpen_overOpen_inter_preimage V s u huo, ⟨hx, hfxu⟩,
          fun y hy => hut hy.1.2⟩
      exact hcontWithin.continuousAt ((Point.isOpen_overOpen V).mem_nhds hx)
    · have hzmem := ComplexPoint.mem_localChart_source X d x
      have hw : (ComplexPoint.localChart X d x) x ∈
          (ComplexPoint.localChart X d x).target :=
        (ComplexPoint.localChart X d x).map_source hzmem
      have hV : (ComplexPoint.localChart X d x).symm
          ((ComplexPoint.localChart X d x) x) ∈ Point.overOpen V := by
        rw [(ComplexPoint.localChart X d x).left_inv hzmem]
        exact hx
      have ha := ComplexPoint.analyticAt_localChart_symm_evaluate X d x hw V s hV
      have hSource : chartAt (Fin d → ℂ) x = ComplexPoint.localChart X d x := rfl
      have hcd : ContDiffAt ℂ ω
          (fun v => Point.evaluate V s ((ComplexPoint.localChart X d x).symm v))
          ((ComplexPoint.localChart X d x) x) := ha.contDiffAt
      have hfun : (extChartAt 𝓘(ℂ) (Point.evaluate V s x) ∘ Point.evaluate V s ∘
            (extChartAt 𝓘(ℂ, Fin d → ℂ) x).symm) =
          (fun v => Point.evaluate V s ((ComplexPoint.localChart X d x).symm v)) := by
        funext v
        simp [extChartAt_coe, extChartAt_coe_symm, hSource, modelWithCornersSelf_coe,
          modelWithCornersSelf_coe_symm]
      have hpt : extChartAt 𝓘(ℂ, Fin d → ℂ) x x = (ComplexPoint.localChart X d x) x := by
        simp [extChartAt_coe, hSource, modelWithCornersSelf_coe]
      rw [hfun, hpt]
      exact hcd.contDiffWithinAt
  -- The graded map to the complex polynomial ring and the chart sections `X_i / X_j`.
  letI : Algebra (ULift.{0, 0} ℤ) ℂ :=
    (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra)
  let gm := @Proj.gradedMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ _
  have hgmX : ∀ i : Fin 6, gm (MvPolynomial.X i) = MvPolynomial.X i :=
    fun i => Proj.gradedMap_X (ULift.{0, 0} ℤ) ℂ i
  have hxjZ : ∀ j : Fin 6, (MvPolynomial.X j : MvPolynomial (Fin 6) (ULift.{0, 0} ℤ)) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ) 1 :=
    fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j)
  have hxjC : ∀ j : Fin 6, gm (MvPolynomial.X j) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 :=
    fun j => gm.map_mem (hxjZ j)
  have hX1 : ∀ i : Fin 6, (MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (1 • 1) := fun i => by
    simpa [MvPolynomial.mem_homogeneousSubmodule] using
      MvPolynomial.isHomogeneous_X ℂ i
  let cc : ∀ j i : Fin 6, HomogeneousLocalization.Away
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) :=
    fun j i => HomogeneousLocalization.Away.mk _ (hxjC j) 1 (MvPolynomial.X i) (hX1 i)
  -- Evaluation of `X_i / X_j` at a complex point of `ℙ⁵_ℂ` with coordinates `v` is `v_i / v_j`.
  have hEvalProj : ∀ (q : Spec (CommRingCat.of ℂ) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
      (hqC : q ≫ Proj.projToSpec (Fin 6) ℂ = 𝟙 _)
      (v : Fin 6 → ℂ) (hv : v ≠ 0) (j : Fin 6) (hjv : v j ≠ 0)
      (hcompat : q ≫ @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        ComplexProjectiveSpace.chartIntegralProj v hv),
      (Over.homMk q hqC : ComplexPoint (Over.mk (Proj.projToSpec (Fin 6) ℂ))) ∈
        Point.overOpen (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j))) ∧
      ∀ i : Fin 6, Point.evaluate
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)) (cc j i))
          (Over.homMk q hqC : ComplexPoint (Over.mk (Proj.projToSpec (Fin 6) ℂ))) =
        v i / v j := by
    intro q hqC v hv j hjv hcompat
    let pb := Proj.isPullback_awayι_projMap (Fin 6) (ULift.{0, 0} ℤ) ℂ j
    have hchart : q ≫ @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) ≫
          Proj.awayι (ComplexProjectiveSpace.UniversalGrading 5)
            (MvPolynomial.X j) (hxjZ j) Nat.one_pos := by
      rw [hcompat, ComplexProjectiveSpace.chartIntegralProj_eq_chartIntegralProjAt v hv j hjv]
      rfl
    obtain ⟨l, hl1, hl2⟩ : ∃ l : Spec (CommRingCat.of ℂ) ⟶
          Spec (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)))),
        l ≫ Proj.awayι _ (gm (MvPolynomial.X j)) (hxjC j) Nat.one_pos = q ∧
        l ≫ Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map gm
              (MvPolynomial.X j))) =
          Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) :=
      ⟨pb.lift _ q hchart.symm, pb.lift_snd _ _ _, pb.lift_fst _ _ _⟩
    let φ : HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) →+* ℂ :=
      (Spec.preimage l).hom
    have hlφ : l = Spec.map (CommRingCat.ofHom φ) := (Spec.map_preimage l).symm
    have hφcomp : φ.comp (HomogeneousLocalization.Away.map gm (MvPolynomial.X j)) =
        ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv := by
      have h2 : Spec.map (CommRingCat.ofHom φ) ≫
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map gm
              (MvPolynomial.X j))) =
          Spec.map (CommRingCat.ofHom
            (ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv)) := by
        rw [← hlφ]
        exact hl2
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h2
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
    have hφcc : ∀ i : Fin 6, φ (cc j i) = v i / v j := by
      intro i
      have hcc : HomogeneousLocalization.Away.map gm (MvPolynomial.X j)
            (ComplexProjectiveSpace.chartCoordinate j i) = cc j i :=
        (HomogeneousLocalization.Away.map_mk gm (MvPolynomial.X j)
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j) 1 (MvPolynomial.X i)
          (by simpa using MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)).trans
          (by
            show HomogeneousLocalization.Away.mk _ _ 1 (gm (MvPolynomial.X i)) _ =
              HomogeneousLocalization.Away.mk _ (hxjC j) 1 (MvPolynomial.X i) (hX1 i)
            simp only [hgmX i])
      have h1 : φ (cc j i) = ComplexProjectiveSpace.awayCoordinateEvaluation v j hjv
          (ComplexProjectiveSpace.chartCoordinate j i) := by
        rw [← hcc]
        exact DFunLike.congr_fun hφcomp _
      rw [h1, ComplexProjectiveSpace.chartCoordinate,
        ComplexProjectiveSpace.awayCoordinateEvaluation_mk v j hjv 1 (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) i)]
      simp [div_eq_mul_inv]
    have hqeq : q = Spec.map (CommRingCat.ofHom φ) ≫
        Proj.awayι _ (gm (MvPolynomial.X j)) (hxjC j) Nat.one_pos := by
      rw [← hl1, hlφ]
    have hmem : q.base (IsLocalRing.closedPoint ℂ) ∈
        ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)) := by
      show q.base (IsLocalRing.closedPoint ℂ) ∈
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))
      rw [← Proj.opensRange_awayι _ _ (hxjC j) Nat.one_pos, hqeq]
      exact ⟨(Spec.map (CommRingCat.ofHom φ)).base (IsLocalRing.closedPoint ℂ), rfl⟩
    -- Transport the evaluation to the affine chart `Spec (Away …)`.
    let ι := Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
      (gm (MvPolynomial.X j)) (hxjC j) Nat.one_pos
    let ιOver : Over.mk (ι ≫ Proj.projToSpec (Fin 6) ℂ) ⟶
        Over.mk (Proj.projToSpec (Fin 6) ℂ) := Over.homMk ι rfl
    let wpt : ComplexPoint (Over.mk (ι ≫ Proj.projToSpec (Fin 6) ℂ)) :=
      Over.homMk l (by
        simp only [Over.mk_hom]
        rw [← Category.assoc, hl1]
        exact hqC)
    have hmapw : Point.map ιOver wpt = Over.homMk q hqC := Over.OverMorphism.ext hl1
    have heqtop : ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (gm (MvPolynomial.X j)) = ⊤ :=
      le_antisymm le_top (Proj.top_le_awayι_preimage_basicOpen (hxjC j) Nat.one_pos)
    refine ⟨hmem, fun i => ?_⟩
    have hsect : (Spec (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).presheaf.map
          (eqToHom heqtop.symm).op
          (ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j)) (cc j i))) =
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).inv
          (cc j i) := by
      have happ := DFunLike.congr_fun (congrArg CategoryTheory.ConcreteCategory.hom
        (Proj.awayToSection_comp_awayι_appLE (hxjC j) Nat.one_pos)) (cc j i)
      simp only [Scheme.Hom.appLE, CategoryTheory.ConcreteCategory.comp_apply] at happ
      have hhom : eqToHom heqtop.symm =
          homOfLE (Proj.top_le_awayι_preimage_basicOpen (hxjC j) Nat.one_pos) :=
        Subsingleton.elim _ _
      rw [hhom]
      exact happ
    calc Point.evaluate (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)) (cc j i))
          (Over.homMk q hqC : ComplexPoint (Over.mk (Proj.projToSpec (Fin 6) ℂ))) =
        Point.evaluate (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)))
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)) (cc j i)) (Point.map ιOver wpt) := by rw [hmapw]
      _ = Point.evaluate (ι ⁻¹ᵁ Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)))
          (ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)))
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j)) (cc j i))) wpt :=
        Point.evaluate_map ιOver _ _ _
      _ = Point.evaluate ⊤ ((Spec (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).presheaf.map
            (eqToHom heqtop.symm).op
            (ι.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j)))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (gm (MvPolynomial.X j)) (cc j i)))) wpt :=
        ComplexPoint.evaluate_eq heqtop _ _
      _ = Point.evaluate ⊤ ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).inv
            (cc j i)) wpt := by rw [hsect]
      _ = φ (cc j i) := by
          rw [ComplexPoint.evaluate_top_eq_appTop]
          exact (ComplexProjectiveSpace.specPreimage_apply l (cc j i)).symm
      _ = v i / v j := hφcc i
  -- Factor `ψ` through the fixed cubic and its coordinate bijection.
  obtain ⟨eF, heF, -⟩ := «def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
    F hF hhom b hb
  obtain ⟨ψc, hψc⟩ := cubicCoordinateBijection F hF hhom
  have hfactor := ambientComparison_factorization F hF hhom b eF heF ψc hψc
  have hψeq : ∀ x, ψ x = ψc.symm (AlgebraicGeometry.Point.map eF.hom x) :=
    hfactor.2 (fun x => ψ x) hψ
  have hΦ : ContMDiff 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω
      (AlgebraicGeometry.Point.map eF.hom) := by
    intro z
    refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin 4 → ℂ)) (I' := 𝓘(ℂ, Fin 4 → ℂ))).2
      ⟨(AlgebraicGeometry.Point.continuous_map eF.hom).continuousAt, ?_⟩
    have hz := ComplexPoint.mem_localChart_source _ 4 z
    have ha := ComplexPoint.analyticAt_localChart_symm_map _ _ eF.hom 4 4 z
      ((ComplexPoint.localChart _ 4 z).map_source hz)
      (by
        rw [(ComplexPoint.localChart _ 4 z).left_inv hz]
        exact ComplexPoint.mem_localChart_source _ 4 _)
    have hSource : chartAt (Fin 4 → ℂ) z = ComplexPoint.localChart _ 4 z := rfl
    have hTarget : chartAt (Fin 4 → ℂ) (AlgebraicGeometry.Point.map eF.hom z) =
        ComplexPoint.localChart _ 4 (AlgebraicGeometry.Point.map eF.hom z) := rfl
    convert ha.contDiffAt.contDiffWithinAt using 1
    · rw [extChartAt_coe, extChartAt_coe_symm, hSource, hTarget]
      funext v
      simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        ComplexPoint.localChart_symm_apply]
    · rw [extChartAt_coe, hSource]
      simp [modelWithCornersSelf_coe]
  -- The embedding of the fixed cubic into `ℙ⁵_ℂ` as a morphism over `Spec ℂ`.
  have hstruct : Proj.projToSpec (Fin 6) ℂ =
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom := by
    rw [relativeProjOverComplex_hom, Proj.toSpecCoeff_def]
    rfl
  let iOver : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 ⟶
      Over.mk (Proj.projToSpec (Fin 6) ℂ) :=
    Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
      rw [hstruct]
      exact cubicHypersurfaceInclusion_comp_structure F hF hhom)
  -- Affine coordinates along `ψc.symm` are holomorphic on the fixed cubic.
  have hΨ : ∀ j : Fin 6, ContMDiffOn 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 6 → ℂ) ω
      (fun y => projectiveAffineCoords (ψc.symm y).1 j)
      {y | (ψc.symm y).1.rep j ≠ 0} := by
    intro j
    have hratio : ∀ y : ComplexPoint
          ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1),
        (ψc.symm y).1.rep j ≠ 0 →
        y ∈ Point.overOpen (iOver.left ⁻¹ᵁ Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))) ∧
        ∀ i : Fin 6, Point.evaluate (iOver.left ⁻¹ᵁ Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)))
          (iOver.left.app _ (Proj.awayToSection
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) (cc j i))) y =
          projectiveAffineCoords (ψc.symm y).1 j i := by
      intro y hy
      have hcomp := hψc (ψc.symm y) ((ψc.symm y).1.rep) (ψc.symm y).1.rep_ne_zero
        (by rw [(ψc.symm y).1.mk_rep])
      rw [ψc.apply_symm_apply] at hcomp
      have hqC : (y.left ≫ cubicHypersurfaceInclusion F hF hhom) ≫
          Proj.projToSpec (Fin 6) ℂ = 𝟙 _ := by
        have h2 : y.left ≫ cubicHypersurfaceInclusion F hF hhom ≫
            (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
              (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom = 𝟙 _ := by
          rw [HodgeAtoms.cubicHypersurfaceInclusion_comp_structure]
          exact Over.w y
        rw [hstruct]
        exact (Category.assoc _ _ _).trans h2
      obtain ⟨hmem, hev⟩ := hEvalProj (y.left ≫ cubicHypersurfaceInclusion F hF hhom) hqC
        ((ψc.symm y).1.rep) (ψc.symm y).1.rep_ne_zero j hy hcomp
      have hmapy : Point.map iOver y =
          Over.homMk (y.left ≫ cubicHypersurfaceInclusion F hF hhom) hqC :=
        Over.OverMorphism.ext rfl
      have hmem' : Point.map iOver y ∈ Point.overOpen (Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))) := by
        rw [hmapy]
        exact hmem
      refine ⟨(Point.mem_overOpen_map_iff iOver y _).mp hmem', fun i => ?_⟩
      have hevmap := Point.evaluate_map iOver (Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)))
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)) (cc j i)) y
      rw [hmapy] at hevmap
      rw [← hevmap, hev i]
      rfl
    rw [contMDiffOn_pi_module_iff]
    intro i
    exact ((heval (iOver.left ⁻¹ᵁ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)))
      (iOver.left.app _ (Proj.awayToSection
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j)) (cc j i)))).mono
      (fun y hy => (hratio y hy).1)).congr (fun y hy => ((hratio y hy).2 i).symm)
  refine ⟨ψ.continuous, fun j => ?_⟩
  have hmaps : {x | (ψ x).1.rep j ≠ 0} ⊆
      AlgebraicGeometry.Point.map eF.hom ⁻¹' {y | (ψc.symm y).1.rep j ≠ 0} := by
    intro x hx
    show (ψc.symm (AlgebraicGeometry.Point.map eF.hom x)).1.rep j ≠ 0
    rw [← hψeq x]
    exact hx
  exact ((hΨ j).comp hΦ.contMDiffOn hmaps).congr
    (fun x _ => by simp only [Function.comp_apply, hψeq x])

/-- The inverse of the ambient comparison homeomorphism `X_b(ℂ) ≃ₜ T_F` is holomorphic for the
analytic cubic-chart structure of `T_F`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism.comparison_inverse_holomorphic"]
theorem ambientComparison_symm_holomorphic (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : IsCubicFormPoint F hhom b)
    (ψ : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
        cubicFourfoldComplexPoints F hF hhom)
    (hψ : IsAmbientComparison b (fun x => (ψ x).1)) :
    haveI := universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
    IsHolomorphicFromZeroSet F hF hhom hsmooth b hb.1 ψ.symm := by
  classical
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    MvPolynomial.gradedAlgebra
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ)) :=
    MvPolynomial.gradedAlgebra
  haveI : SmoothOfRelativeDimension 4 (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)).hom :=
    universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
  haveI : SmoothOfRelativeDimension 4
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  obtain ⟨eF, heF, -⟩ := «def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
    F hF hhom b hb
  obtain ⟨ψc, hψc⟩ := cubicCoordinateBijection F hF hhom
  have hfactor := ambientComparison_factorization F hF hhom b eF heF ψc hψc
  have hψeq : ∀ x, ψ x = ψc.symm (AlgebraicGeometry.Point.map eF.hom x) :=
    hfactor.2 (fun x => ψ x) hψ
  have hinv : ∀ y, ψ.symm y =
      AlgebraicGeometry.Point.map eF.inv (ψc y) := by
    intro y
    apply ψ.injective
    have hmap : AlgebraicGeometry.Point.map eF.hom
        (AlgebraicGeometry.Point.map eF.inv (ψc y)) = ψc y := by
      change (ψc y) ≫ eF.inv ≫ eF.hom = ψc y
      rw [Iso.inv_hom_id, Category.comp_id]
    rw [ψ.apply_symm_apply, hψeq, hmap]
    exact (ψc.symm_apply_apply y).symm
  have hmapψc : ∀ q, AlgebraicGeometry.Point.map eF.hom (ψ.symm q) = ψc q := by
    intro q
    rw [hinv q]
    change (ψc q) ≫ eF.inv ≫ eF.hom = ψc q
    rw [Iso.inv_hom_id, Category.comp_id]
  have hψccont : Continuous ψc :=
    (cubicCoordinateContinuity F hF hhom ψc hψc).1
  have hstruct : Proj.projToSpec (Fin 6) ℂ =
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom := by
    rw [relativeProjOverComplex_hom, Proj.toSpecCoeff_def]
    rfl
  let iOver : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 ⟶
      Over.mk (Proj.projToSpec (Fin 6) ℂ) :=
    Over.homMk (cubicHypersurfaceInclusion F hF hhom) (by
      rw [hstruct]
      exact cubicHypersurfaceInclusion_comp_structure F hF hhom)
  haveI : IsClosedImmersion (cubicHypersurfaceInclusion F hF hhom) :=
    cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  letI : Algebra (ULift.{0, 0} ℤ) ℂ :=
    (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra)
  let gm := @Proj.gradedMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _ _
  have hgmX : ∀ i : Fin 6, gm (MvPolynomial.X i) = MvPolynomial.X i :=
    fun i => Proj.gradedMap_X (ULift.{0, 0} ℤ) ℂ i
  have hxjZ : ∀ j : Fin 6, (MvPolynomial.X j : MvPolynomial (Fin 6) (ULift.{0, 0} ℤ)) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0, 0} ℤ) 1 :=
    fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X (ULift.{0, 0} ℤ) j)
  have hxjC : ∀ j : Fin 6, (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 :=
    fun j => (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X ℂ j)
  have hxjC_gm : ∀ j : Fin 6, gm (MvPolynomial.X j) ∈
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1 :=
    fun j => gm.map_mem (hxjZ j)
  refine ⟨ψ.continuous_symm, ?_⟩
  intro p j hpj
  -- Chart data at `x0 = ψ.symm p`, transported to the fixed cubic `H_F`.
  let x0 : ComplexPoint (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) := ψ.symm p
  let y0 : ComplexPoint («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 :=
    ψc p
  let D := ComplexPoint.localEtaleCoordinates (Over.mk (pullback.snd
    «def.parameter_space_of_cubics.universal_hypersurface».hom b)) 4 x0
  let V := D.ambientCoordinateOpen
  let t : Fin 4 → Γ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left,
      eF.inv.left ⁻¹ᵁ V) :=
    fun i => eF.inv.left.app V (D.ambientCoordinateSection i)
  have hmemx0V : x0 ∈ Point.overOpen V := by
    have h := ComplexPoint.mem_localEtaleCoordinates (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)) 4 x0
    simpa only [V, LocalEtaleCoordinates.ambientCoordinateOpen,
      Scheme.Opens.ι_image_top] using h
  have hy0V : y0.underlying ∈ eF.inv.left ⁻¹ᵁ V := by
    have h2 : Point.map eF.inv (ψc p) ∈ Point.overOpen V := by
      rw [← hinv p]
      exact hmemx0V
    have h : Point.map eF.inv y0 ∈ Point.overOpen V := h2
    exact (Point.mem_overOpen_map_iff eF.inv y0 V).mp h
  have hchart_t : ∀ (q : cubicFourfoldComplexPoints F hF hhom) (i : Fin 4),
      Point.evaluate V (D.ambientCoordinateSection i) (ψ.symm q) =
        Point.evaluate (eF.inv.left ⁻¹ᵁ V) (t i) (ψc q) := by
    intro q i
    rw [hinv q]
    exact Point.evaluate_map eF.inv V _ _
  -- Lift the germ of each transported chart section through the closed
  -- immersion `H_F → ℙ⁵_ℂ`, then shrink to an open where the sections agree.
  have hgermdata : ∀ i : Fin 4, ∃ (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).Opens)
      (u : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ), W))
      (W0 : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.Opens)
      (hW0V : W0 ≤ eF.inv.left ⁻¹ᵁ V)
      (hW0pre : W0 ≤ cubicHypersurfaceInclusion F hF hhom ⁻¹ᵁ W),
      cubicHypersurfaceInclusion F hF hhom y0.underlying ∈ W ∧
        y0.underlying ∈ W0 ∧
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf.map
            (homOfLE hW0V).op (t i) =
          («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf.map
            (homOfLE hW0pre).op
              ((cubicHypersurfaceInclusion F hF hhom).app W u) := by
    intro i
    obtain ⟨η, hη⟩ := Scheme.Hom.stalkMap_surjective
      (cubicHypersurfaceInclusion F hF hhom) y0.underlying
      ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf.germ
        _ y0.underlying hy0V (t i))
    obtain ⟨W, hWmem, u, hu⟩ := TopCat.Presheaf.exists_germ_eq
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).presheaf η
    have hgermeq : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf.germ
          (cubicHypersurfaceInclusion F hF hhom ⁻¹ᵁ W) y0.underlying hWmem
          ((cubicHypersurfaceInclusion F hF hhom).app W u) =
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf.germ
          _ y0.underlying hy0V (t i) := by
      have h1 := (cubicHypersurfaceInclusion F hF hhom).germ_stalkMap_apply W
        y0.underlying hWmem u
      rw [hu] at h1
      rw [← h1, hη]
    obtain ⟨W0, hW0mem, f1, f2, hEq0⟩ := TopCat.Presheaf.germ_eq
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf
      y0.underlying hWmem hy0V
      ((cubicHypersurfaceInclusion F hF hhom).app W u) (t i) hgermeq
    have hW0pre : W0 ≤ cubicHypersurfaceInclusion F hF hhom ⁻¹ᵁ W := leOfHom f1
    have hW0V : W0 ≤ eF.inv.left ⁻¹ᵁ V := leOfHom f2
    refine ⟨W, u, W0, hW0V, hW0pre, hWmem, hW0mem, ?_⟩
    have e1 : homOfLE hW0V = f2 := Subsingleton.elim _ _
    have e2 : homOfLE hW0pre = f1 := Subsingleton.elim _ _
    rw [e1, e2]
    exact hEq0.symm
  choose W u W0 hW0V hW0pre hWmem hW0mem hEq using hgermdata
  -- The standard affine chart of `ℙ⁵_ℂ` at `j` and its ring of functions,
  -- formed at `gm (X j)` so that it matches the pullback square used in
  -- `awayChartEvaluation`.
  let SA : Scheme := Spec (CommRingCat.of (HomogeneousLocalization.Away
    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))
  let ιC : SA ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))
      (hxjC_gm j) Nat.one_pos
  let SAOver : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ιC ≫ Proj.projToSpec (Fin 6) ℂ)
  let ιOver : SAOver ⟶ Over.mk (Proj.projToSpec (Fin 6) ℂ) := Over.homMk ιC rfl
  -- `q.1.rep j ≠ 0` iff the image point lies in the standard chart at `j`.
  have hrep_iff : ∀ q : cubicFourfoldComplexPoints F hF hhom,
      q.1.rep j ≠ 0 ↔ Point.map iOver (ψc q) ∈ Point.overOpen
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j))) := by
    intro q
    have hcomp_eq : (ψc q).left ≫ cubicHypersurfaceInclusion F hF hhom =
        (ψ.symm q).left ≫ pullback.fst
            «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
            universalAmbientProjection := by
      have h1 : (ψc q).left = (ψ.symm q).left ≫ eF.hom.left :=
        (congrArg (fun z => z.left) (hmapψc q)).symm
      rw [h1, Category.assoc, heF, ← Category.assoc]
    have hamb := (isAmbientComparison_iff b (fun x => (ψ x).1)).mp hψ
      (ψ.symm q) q.1.rep q.1.rep_ne_zero
      (by rw [ψ.apply_symm_apply]; exact q.1.mk_rep) 1 (MvPolynomial.X j) (hxjC j)
    simp only [← hcomp_eq, MvPolynomial.eval_X] at hamb
    have hnot : (MvPolynomial.X j ∉ (show ProjectiveSpectrum
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
          ((ψc q).left ≫ cubicHypersurfaceInclusion F hF hhom).base
            (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal) ↔ q.1.rep j ≠ 0 :=
      not_congr hamb
    simp only [Point.overOpen, Set.mem_setOf_eq, Proj.mem_basicOpen, hgmX j]
    exact hnot.symm
  -- Evaluation at a chart point is given by a `ℂ`-algebra map from the chart
  -- ring sending the normalized coordinates to the affine coordinates.
  have hEvalAway : ∀ (q : cubicFourfoldComplexPoints F hF hhom), q.1.rep j ≠ 0 →
      ∃ (l : Spec (CommRingCat.of ℂ) ⟶ SA)
        (φl : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)) →ₐ[ℂ] ℂ)
        (hlι : l ≫ ιC = (Point.map iOver (ψc q)).left)
        (hlo : l ≫ (ιC ≫ Proj.projToSpec (Fin 6) ℂ) = 𝟙 _),
        (∀ a : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)),
          Point.evaluate ⊤ ((Scheme.ΓSpecIso (CommRingCat.of
            (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j))))).inv a)
            (Over.homMk l hlo : ComplexPoint SAOver) = φl a) ∧
        ∀ i : Fin 6, φl (HomogeneousLocalization.Away.mk _ (hxjC_gm j) 1
            (MvPolynomial.X i)
            ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
              (MvPolynomial.isHomogeneous_X ℂ i))) =
          projectiveAffineCoords q.1 j i := by
    intro q hjq
    have hqC : (Point.map iOver (ψc q)).left ≫ Proj.projToSpec (Fin 6) ℂ = 𝟙 _ :=
      Over.w _
    have hcompat : (Point.map iOver (ψc q)).left ≫ @Proj.projMap (Fin 6) (ULift.{0, 0} ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) =
        ComplexProjectiveSpace.chartIntegralProj q.1.rep q.1.rep_ne_zero :=
      hψc q q.1.rep q.1.rep_ne_zero q.1.mk_rep
    exact awayChartEvaluation j (hgmX j) (hxjC_gm j) (Point.map iOver (ψc q)).left hqC
      q.1.rep q.1.rep_ne_zero hjq hcompat
  -- Shrink each lifted section, in the chart ring, to a principal open where
  -- it is a quotient `a / g ^ k` of global chart functions.
  obtain ⟨lp, φp, hlpι, hlp_o, hevalp, hcoordp⟩ := hEvalAway p hpj
  let ptp : ComplexPoint SAOver := Over.homMk lp hlp_o
  have hptp_map : Point.map ιOver ptp = Point.map iOver y0 :=
    Over.OverMorphism.ext hlpι
  have hptp_WA : ∀ i : Fin 4, ptp ∈ Point.overOpen
      (ιC ⁻¹ᵁ (W i ⊓ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (gm (MvPolynomial.X j)))) := by
    intro i
    apply (Point.mem_overOpen_map_iff ιOver ptp _).mp
    rw [hptp_map]
    have hW : Point.map iOver y0 ∈ Point.overOpen (W i) := hWmem i
    have hD : Point.map iOver y0 ∈ Point.overOpen
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j))) := (hrep_iff p).mp hpj
    exact ⟨hW, hD⟩
  haveI : IsAffine SAOver.left := by
    show IsAffine SA
    dsimp only [SA]
    infer_instance
  have hshrink : ∀ i : Fin 4, ∃ (g : Γ(SA, ⊤))
      (hg : SA.basicOpen g ≤ ιC ⁻¹ᵁ (W i ⊓ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))
      (k : ℕ) (a : Γ(SA, ⊤)),
      ptp ∈ Point.overOpen (SA.basicOpen g) ∧
        ∀ z : ComplexPoint SAOver, z ∈ Point.overOpen (SA.basicOpen g) →
          Point.evaluate (SA.basicOpen g)
            (SA.presheaf.map (homOfLE hg).op
              (ιC.app _ ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).presheaf.map
                (homOfLE inf_le_left).op (u i)))) z =
            Point.evaluate ⊤ a z / Point.evaluate ⊤ g z ^ k := by
    intro i
    obtain ⟨g, hgW, hyg⟩ := (isAffineOpen_top SA).exists_basicOpen_le
      (V := ιC ⁻¹ᵁ (W i ⊓ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        (gm (MvPolynomial.X j)))) ⟨ptp.underlying, hptp_WA i⟩ trivial
    obtain ⟨k, a, hk⟩ := ComplexPoint.exists_evaluate_affine_basicOpen_eq_div
      (X := SAOver) g (SA.presheaf.map (homOfLE hgW).op
        (ιC.app _ ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).presheaf.map
          (homOfLE inf_le_left).op (u i))))
    exact ⟨g, hgW, k, a, hyg, hk⟩
  choose g hg k asec hptmem hquot using hshrink
  have hpolyA : ∀ i : Fin 4, ∃ P : MvPolynomial (Fin 6) ℂ,
      ∀ φ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)) →ₐ[ℂ] ℂ,
        φ ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom
            (asec i)) =
          MvPolynomial.eval (fun i' => φ (HomogeneousLocalization.Away.mk _ (hxjC_gm j) 1 (MvPolynomial.X i') ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i')))) P :=
    fun i => awayChartPolynomial_eval j (hgmX j) _
  choose PA hPA using hpolyA
  have hpolyF : ∀ i : Fin 4, ∃ P : MvPolynomial (Fin 6) ℂ,
      ∀ φ : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)) →ₐ[ℂ] ℂ,
        φ ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom
            (g i)) =
          MvPolynomial.eval (fun i' => φ (HomogeneousLocalization.Away.mk _ (hxjC_gm j) 1 (MvPolynomial.X i') ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ i')))) P :=
    fun i => awayChartPolynomial_eval j (hgmX j) _
  choose PF hPF using hpolyF
  refine ⟨fun z i => MvPolynomial.eval z (PA i) / MvPolynomial.eval z (PF i) ^ k i, ?_, ?_⟩
  · apply AnalyticAt.pi
    intro i
    apply AnalyticAt.div
    · exact AnalyticOnNhd.eval_mvPolynomial (PA i) _ (Set.mem_univ _)
    · exact (AnalyticOnNhd.eval_mvPolynomial (PF i) _ (Set.mem_univ _)).pow _
    · apply pow_ne_zero
      have h1 : Point.evaluate ⊤ (g i) ptp =
          φp ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom
              (g i)) := by
        have h := hevalp ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom (g i))
        simpa using h
      have hne : Point.evaluate ⊤ (g i) ptp ≠ 0 :=
        (Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := SAOver)
          (U := (⊤ : SA.Opens)) (g i) ptp
            (show ptp ∈ Point.overOpen (⊤ : SA.Opens) from trivial)).mp
          (hptmem i)
      have heq : MvPolynomial.eval (projectiveAffineCoords p.1 j) (PF i) =
          φp ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom
              (g i)) := by
        rw [hPF i φp]
        congr 1
        congr 1
        exact funext (fun i' => (hcoordp i').symm)
      rw [heq, ← h1]
      exact hne

  · have hcontΦ : Continuous (fun q => Point.map iOver (ψc q)) :=
      (Point.continuousMap iOver).continuous.comp hψccont
    have hev_chart : ∀ᶠ q in 𝓝 p, ψ.symm q ∈ (chartAt (Fin 4 → ℂ) x0).source := by
      have hmem : x0 ∈ (chartAt (Fin 4 → ℂ) x0).source :=
        ComplexPoint.mem_localChart_source _ 4 x0
      exact ψ.continuous_symm.continuousAt
        ((chartAt (Fin 4 → ℂ) x0).open_source.mem_nhds hmem)
    have hev_rep : ∀ᶠ q in 𝓝 p, q.1.rep j ≠ 0 := by
      have hmem : Point.map iOver y0 ∈ Point.overOpen
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j))) := (hrep_iff p).mp hpj
      have hpre := hcontΦ.continuousAt ((Point.isOpen_overOpen _).mem_nhds hmem)
      filter_upwards [hpre] with q hq
      exact (hrep_iff q).mpr hq
    have hev_W0 : ∀ᶠ q in 𝓝 p, ∀ i : Fin 4, ψc q ∈ Point.overOpen (W0 i) := by
      have h1 : ∀ i : Fin 4, ∀ᶠ q in 𝓝 p, ψc q ∈ Point.overOpen (W0 i) :=
        fun i => hψccont.continuousAt ((Point.isOpen_overOpen _).mem_nhds (hW0mem i))
      have h2 := (eventually_all_finite (Set.finite_univ (α := Fin 4))).mpr
        (fun i _ => h1 i)
      simpa using h2
    have hev_B : ∀ᶠ q in 𝓝 p, ∀ i : Fin 4, Point.map iOver (ψc q) ∈ Point.overOpen
        (ιC ''ᵁ SA.basicOpen (g i)) := by
      have h1 : ∀ i : Fin 4, ∀ᶠ q in 𝓝 p, Point.map iOver (ψc q) ∈ Point.overOpen
          (ιC ''ᵁ SA.basicOpen (g i)) := by
        intro i
        apply hcontΦ.continuousAt
        apply (Point.isOpen_overOpen _).mem_nhds
        show Point.map iOver (ψc p) ∈ Point.overOpen (ιC ''ᵁ SA.basicOpen (g i))
        have hmap : Point.map iOver (ψc p) = Point.map ιOver ptp := hptp_map.symm
        rw [hmap]
        have hmem : ιC.base ptp.underlying ∈ ιC ''ᵁ SA.basicOpen (g i) :=
          ⟨ptp.underlying, hptmem i, rfl⟩
        exact hmem
      have h2 := (eventually_all_finite (Set.finite_univ (α := Fin 4))).mpr
        (fun i _ => h1 i)
      simpa using h2
    filter_upwards [hev_chart, hev_rep, hev_W0, hev_B] with q hchartq hrepq hW0q hBq
    refine ⟨hchartq, ?_⟩
    obtain ⟨lq, φq, hlqι, hlq_o, hevalq, hcoordq⟩ := hEvalAway q hrepq
    let ptq : ComplexPoint SAOver := Over.homMk lq hlq_o
    have hptq_map : Point.map ιOver ptq = Point.map iOver (ψc q) :=
      Over.OverMorphism.ext hlqι
    have hmapWD : ∀ i : Fin 4, Point.map iOver (ψc q) ∈ Point.overOpen
        (W i ⊓ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j))) := by
      intro i
      have hW : Point.map iOver (ψc q) ∈ Point.overOpen (W i) :=
        (Point.mem_overOpen_map_iff iOver (ψc q) _).mpr (hW0pre i (hW0q i))
      have hD : Point.map iOver (ψc q) ∈ Point.overOpen
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j))) := (hrep_iff q).mp hrepq
      exact ⟨hW, hD⟩
    have hptq_B : ∀ i : Fin 4, ptq ∈ Point.overOpen (SA.basicOpen (g i)) := by
      intro i
      have hinj : Function.Injective ιC.base := by
        have hmem : IsOpenImmersion ιC := inferInstance
        rw [AlgebraicGeometry.isOpenImmersion_eq_inf] at hmem
        exact hmem.1.injective
      have hpre : ptq ∈ Point.overOpen (ιC ⁻¹ᵁ (ιC ''ᵁ SA.basicOpen (g i))) := by
        apply (Point.mem_overOpen_map_iff ιOver ptq _).mp
        rw [hptq_map]
        exact hBq i
      have h2 : ιC.base ptq.underlying ∈ ιC ''ᵁ SA.basicOpen (g i) := hpre
      obtain ⟨y, hyB, hy⟩ := h2
      have hy_eq : y = ptq.underlying := hinj hy
      have hmem : ptq.underlying ∈ SA.basicOpen (g i) := hy_eq ▸ hyB
      exact hmem
    have hptq_WA : ∀ i : Fin 4, ptq ∈ Point.overOpen
        (ιC ⁻¹ᵁ (W i ⊓ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (gm (MvPolynomial.X j)))) := by
      intro i
      apply (Point.mem_overOpen_map_iff ιOver ptq _).mp
      rw [hptq_map]
      exact hmapWD i
    have hevA : ∀ i : Fin 4, Point.evaluate ⊤ (asec i) ptq =
        MvPolynomial.eval (projectiveAffineCoords q.1 j) (PA i) := by
      intro i
      have h1 : Point.evaluate ⊤ (asec i) ptq =
          φq ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom
              (asec i)) := by
        have h := hevalq ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom (asec i))
        simpa using h
      rw [h1, hPA i φq]
      congr 1
      congr 1
      exact funext hcoordq
    have hevF : ∀ i : Fin 4, Point.evaluate ⊤ (g i) ptq =
        MvPolynomial.eval (projectiveAffineCoords q.1 j) (PF i) := by
      intro i
      have h1 : Point.evaluate ⊤ (g i) ptq =
          φq ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom
              (g i)) := by
        have h := hevalq ((Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))).hom (g i))
        simpa using h
      rw [h1, hPF i φq]
      congr 1
      congr 1
      exact funext hcoordq
    funext i
    calc chartAt (Fin 4 → ℂ) x0 (ψ.symm q) i
        = Point.evaluate V (D.ambientCoordinateSection i) (ψ.symm q) :=
          ComplexPoint.localChart_apply_component_eq_evaluate _ 4 x0 _ hchartq i
      _ = Point.evaluate (eF.inv.left ⁻¹ᵁ V) (t i) (ψc q) := hchart_t q i
      _ = Point.evaluate (W0 i)
            ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf.map
              (homOfLE (hW0V i)).op (t i)) (ψc q) :=
          Point.evaluate_res (hW0V i) _ _ (hW0q i)
      _ = Point.evaluate (W0 i)
            ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left.presheaf.map
              (homOfLE (hW0pre i)).op
                ((cubicHypersurfaceInclusion F hF hhom).app (W i) (u i))) (ψc q) := by
          rw [hEq i]
      _ = Point.evaluate (cubicHypersurfaceInclusion F hF hhom ⁻¹ᵁ W i)
            ((cubicHypersurfaceInclusion F hF hhom).app (W i) (u i)) (ψc q) :=
          (Point.evaluate_res (hW0pre i) _ _ (hW0q i)).symm
      _ = Point.evaluate (W i) (u i) (Point.map iOver (ψc q)) :=
          (Point.evaluate_map iOver (W i) (u i) (ψc q)).symm
      _ = Point.evaluate (W i ⊓ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
            (gm (MvPolynomial.X j)))
            ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).presheaf.map
              (homOfLE inf_le_left).op (u i)) (Point.map iOver (ψc q)) := by
          rw [Point.evaluate_res inf_le_left (u i) (Point.map iOver (ψc q)) (hmapWD i)]
          rfl
      _ = Point.evaluate (ιC ⁻¹ᵁ (W i ⊓ Proj.basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (gm (MvPolynomial.X j))))
            (ιC.app _ ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).presheaf.map
              (homOfLE inf_le_left).op (u i))) ptq := by
          rw [← hptq_map, Point.evaluate_map]
          rfl
      _ = Point.evaluate (SA.basicOpen (g i))
            (SA.presheaf.map (homOfLE (hg i)).op
              (ιC.app _ ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).presheaf.map
                (homOfLE inf_le_left).op (u i)))) ptq := by
          rw [Point.evaluate_res (hg i)
            (ιC.app (W i ⊓ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (gm (MvPolynomial.X j)))
              ((Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).presheaf.map
                (homOfLE inf_le_left).op (u i))) ptq (hptq_B i)]
          rfl
      _ = Point.evaluate ⊤ (asec i) ptq / Point.evaluate ⊤ (g i) ptq ^ k i :=
          hquot i ptq (hptq_B i)
      _ = MvPolynomial.eval (projectiveAffineCoords q.1 j) (PA i) /
            MvPolynomial.eval (projectiveAffineCoords q.1 j) (PF i) ^ k i := by
          rw [hevA i, hevF i]


/-- The natural biholomorphism from the smooth universal cubic fiber onto its projective zero set.
Let `F` be a nonzero cubic form with `H_F` smooth, `b = [F]` the corresponding `ℂ`-point of the
smooth locus and `X_b` the universal fiber at `b`, a complex manifold of dimension `4`. There is a
homeomorphism `ψ : X_b(ℂ) ≃ₜ T_F` that is the ambient comparison, i.e. induced by the ambient
projection `X_b ⟶ ℙ⁵_ℂ` (equal to `φ_F` followed by the embedding of `H_F`), so it commutes with
the embeddings into `ℙ⁵(ℂ)`; `ψ` and its inverse are holomorphic; every ambient comparison equals
`ψ`; and for every `c ∈ ℂˣ`, `b` is also the point `[c F]`, the zero sets of `F` and `c F`
agree, and the identification for `c F` has the same underlying points as `ψ`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.biholomorphism"]
theorem universalCubicFiber_biholomorph_complexPoints (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (b : Spec (CommRingCat.of ℂ) ⟶ «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : IsCubicFormPoint F hhom b)
    (_hbB : Smooth («def.parameter_space_of_cubics.universal_hypersurface».hom.fiberToSpecResidueField
      (b.base (IsLocalRing.closedPoint ℂ)))) :
    haveI := universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
    letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) := MvPolynomial.gradedAlgebra
    ∃ ψ : ComplexPoint (Over.mk (pullback.snd
        «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
        cubicFourfoldComplexPoints F hF hhom,
      (∃ (e : pullback «def.parameter_space_of_cubics.universal_hypersurface».hom b ≅
            («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left)
          (η : cubicFourfoldComplexPoints F hF hhom ≃ₜ
            ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1)),
        e.hom ≫ («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom =
          pullback.snd «def.parameter_space_of_cubics.universal_hypersurface».hom b ∧
        e.hom ≫ cubicHypersurfaceInclusion F hF hhom =
          pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
            universalAmbientProjection ∧
        (∀ p v (hv : v ≠ 0), Projectivization.mk ℂ v hv = p.1 →
          ∀ d f (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d),
            f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
              ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
                (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔ MvPolynomial.eval v f = 0) ∧
        ∀ x, (η (ψ x)).left = x.left ≫ e.hom) ∧
      IsAmbientComparison b (fun x => (ψ x).1) ∧
      IsHolomorphicToZeroSet F hF hhom hsmooth b hb.1 ψ ∧
      IsHolomorphicFromZeroSet F hF hhom hsmooth b hb.1 ψ.symm ∧
      (∀ g : ComplexPoint (Over.mk (pullback.snd
          «def.parameter_space_of_cubics.universal_hypersurface».hom b)) →
            Projectivization ℂ (Fin 6 → ℂ),
        IsAmbientComparison b g → ∀ x, g x = (ψ x).1) ∧
      ∀ (c : ℂ) (_ : c ≠ 0),
        ∃ (hcF : c • F ≠ 0)
          (hhomc : c • F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
          (hsmoothc : («def.parameter_space_of_cubics.cubic_hypersurface» (c • F) hcF hhomc).2),
        IsCubicFormPoint (c • F) hhomc b ∧
        TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => c • F) =
          TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) ∧
        ∀ ψ' : ComplexPoint (Over.mk (pullback.snd
            «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
            cubicFourfoldComplexPoints (c • F) hcF hhomc,
          IsAmbientComparison b (fun x => (ψ' x).1) → ∀ x, (ψ' x).1 = (ψ x).1 := by
  classical
  haveI : SmoothOfRelativeDimension 4 (Over.mk (pullback.snd
      «def.parameter_space_of_cubics.universal_hypersurface».hom b)).hom :=
    universalCubicFiber_smoothOfRelativeDimension F hF hhom hsmooth b hb
  obtain ⟨ψe, hψe⟩ := exists_ambientComparison_equiv F hF hhom hsmooth b hb
  obtain ⟨hψcont, hψsymmcont⟩ :=
    ambientComparison_continuous F hF hhom hsmooth b hb ψe hψe
  let ψ : ComplexPoint (Over.mk (pullback.snd
        «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
      cubicFourfoldComplexPoints F hF hhom :=
    { toEquiv := ψe
      continuous_toFun := hψcont
      continuous_invFun := hψsymmcont }
  have hψamb : IsAmbientComparison b (fun x => (ψ x).1) := hψe
  obtain ⟨eF, heF, -⟩ := «def.cubic_fourfold.fiber_identification.fiber_scheme_iso»
    F hF hhom b hb
  obtain ⟨ψc, hψc⟩ := cubicCoordinateBijection F hF hhom
  have hfactor := ambientComparison_factorization F hF hhom b eF heF ψc hψc
  have hψeq : ∀ x, ψ x = ψc.symm (AlgebraicGeometry.Point.map eF.hom x) :=
    hfactor.2 (fun x => ψ x) hψamb
  obtain ⟨hψccont, hψccontsymm⟩ := cubicCoordinateContinuity F hF hhom ψc hψc
  let η : cubicFourfoldComplexPoints F hF hhom ≃ₜ
      ComplexPoint ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1) :=
    { toEquiv := ψc
      continuous_toFun := hψccont
      continuous_invFun := hψccontsymm }
  let e : pullback «def.parameter_space_of_cubics.universal_hypersurface».hom b ≅
      ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1).left :=
    { hom := eF.hom.left
      inv := eF.inv.left
      hom_inv_id := congrArg (fun f => f.left) (Iso.hom_inv_id eF)
      inv_hom_id := congrArg (fun f => f.left) (Iso.inv_hom_id eF) }
  have hA : e.hom ≫ ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1).hom =
      pullback.snd «def.parameter_space_of_cubics.universal_hypersurface».hom b :=
    Over.w eF.hom
  have hB : e.hom ≫ cubicHypersurfaceInclusion F hF hhom =
      pullback.fst «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
        universalAmbientProjection := heF
  have hηψ : ∀ x, η (ψ x) = AlgebraicGeometry.Point.map eF.hom x := by
    intro x
    show ψc (ψ x) = AlgebraicGeometry.Point.map eF.hom x
    rw [hψeq x]
    exact ψc.apply_symm_apply _
  have hD : ∀ x, (η (ψ x)).left = x.left ≫ e.hom := by
    intro x
    rw [hηψ x]
    rfl
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    MvPolynomial.gradedAlgebra
  have hC : ∀ (p : cubicFourfoldComplexPoints F hF hhom) (v : Fin 6 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv = p.1 →
        ∀ (d : ℕ) (f : MvPolynomial (Fin 6) ℂ)
          (_ : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d),
          f ∈ (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) from
            ((η p).left ≫ cubicHypersurfaceInclusion F hF hhom).base
              (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal ↔
            MvPolynomial.eval v f = 0 := by
    intro p v hv hmk d f hf
    have hmorph : (ψ.symm p).left ≫ pullback.fst
          «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
          universalAmbientProjection =
        (η p).left ≫ cubicHypersurfaceInclusion F hF hhom := by
      have h1 := hD (ψ.symm p)
      rw [ψ.apply_symm_apply] at h1
      calc (ψ.symm p).left ≫ pullback.fst
              «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
              universalAmbientProjection
          = (ψ.symm p).left ≫ (pullback.fst
              «def.parameter_space_of_cubics.universal_hypersurface».hom b ≫
              universalAmbientProjection) := (Category.assoc _ _ _).symm
        _ = (ψ.symm p).left ≫ (e.hom ≫ cubicHypersurfaceInclusion F hF hhom) := by
            rw [hB]
        _ = ((ψ.symm p).left ≫ e.hom) ≫ cubicHypersurfaceInclusion F hF hhom :=
            (Category.assoc _ _ _).symm
        _ = (η p).left ≫ cubicHypersurfaceInclusion F hF hhom := by rw [← h1]
    rw [← hmorph]
    exact (isAmbientComparison_iff b (fun x => (ψ x).1)).mp hψamb (ψ.symm p) v hv
      (by rw [ψ.apply_symm_apply]; exact hmk) d f hf
  have hhol : IsHolomorphicToZeroSet F hF hhom hsmooth b hb.1 ψ :=
    ambientComparison_holomorphic F hF hhom hsmooth b hb ψ hψamb
  have hholsymm : IsHolomorphicFromZeroSet F hF hhom hsmooth b hb.1 ψ.symm :=
    ambientComparison_symm_holomorphic F hF hhom hsmooth b hb ψ hψamb
  have huniq : ∀ g : ComplexPoint (Over.mk (pullback.snd
        «def.parameter_space_of_cubics.universal_hypersurface».hom b)) →
        Projectivization ℂ (Fin 6 → ℂ),
      IsAmbientComparison b g → ∀ x, g x = (ψ x).1 := by
    intro g hg x
    exact congrFun (ambientComparison_unique b g (fun x => (ψ x).1) hg hψamb) x
  have hscale : ∀ (c : ℂ) (_ : c ≠ 0),
      ∃ (hcF : c • F ≠ 0)
        (hhomc : c • F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
        (hsmoothc : («def.parameter_space_of_cubics.cubic_hypersurface» (c • F) hcF hhomc).2),
        IsCubicFormPoint (c • F) hhomc b ∧
        TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => c • F) =
          TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) ∧
        ∀ ψ' : ComplexPoint (Over.mk (pullback.snd
            «def.parameter_space_of_cubics.universal_hypersurface».hom b)) ≃ₜ
            cubicFourfoldComplexPoints (c • F) hcF hhomc,
          IsAmbientComparison b (fun x => (ψ' x).1) → ∀ x, (ψ' x).1 = (ψ x).1 := by
    intro c hc0
    have hcF : c • F ≠ 0 := by
      intro h
      apply hF
      have h1 : F = c⁻¹ • (c • F) := by
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [h1, h, smul_zero]
    have hhomc : c • F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3 :=
      Submodule.smul_mem _ c hhom
    have hsmoothc :
        («def.parameter_space_of_cubics.cubic_hypersurface» (c • F) hcF hhomc).2 := by
      let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
        MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
      have hIeq : Ideal.span {c • F} = Ideal.span {F} := by
        have hcunit : IsUnit (MvPolynomial.C c : MvPolynomial (Fin 6) ℂ) :=
          MvPolynomial.isUnit_iff_eq_C_of_isReduced.mpr
            ⟨c, isUnit_iff_ne_zero.mpr hc0, rfl⟩
        have h1 : c • F = MvPolynomial.C c * F := by
          rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        rw [h1]
        exact Ideal.span_singleton_mul_left_unit hcunit F
      let Ic : HomogeneousIdeal 𝒜 := schemeHypersurfaceIdeal 𝒜 (c • F) 3 hhomc
      let IF : HomogeneousIdeal 𝒜 := schemeHypersurfaceIdeal 𝒜 F 3 hhom
      have hI : Ic = IF := HomogeneousIdeal.ext hIeq
      letI : GradedAlgebra IF.quotientGrading :=
        TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 IF.toIdeal IF.isHomogeneous
      letI : GradedAlgebra Ic.quotientGrading :=
        TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 Ic.toIdeal Ic.isHomogeneous
      have hmapF : ((«def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1).hom =
          Proj.toSpecCoeff (R := ℂ) (A := MvPolynomial (Fin 6) ℂ ⧸ IF.toIdeal)
            IF.quotientGrading := by
        rw [cubicHypersurface_structureMap_eq]
        exact scheme_hypersurface_subscheme_ι_toSpecCoeff 𝒜 F 3 hhom
      have hmapc : ((«def.parameter_space_of_cubics.cubic_hypersurface»
            (c • F) hcF hhomc).1).hom =
          Proj.toSpecCoeff (R := ℂ) (A := MvPolynomial (Fin 6) ℂ ⧸ Ic.toIdeal)
            Ic.quotientGrading := by
        rw [cubicHypersurface_structureMap_eq]
        exact scheme_hypersurface_subscheme_ι_toSpecCoeff 𝒜 (c • F) 3 hhomc
      have hsmoothF : Smooth ((«def.parameter_space_of_cubics.cubic_hypersurface»
          F hF hhom).1).hom := (cubicHypersurface_smooth_iff F hF hhom).mp hsmooth
      rw [hmapF] at hsmoothF
      have hsmoothc' : Smooth (Proj.toSpecCoeff (R := ℂ)
          (A := MvPolynomial (Fin 6) ℂ ⧸ Ic.toIdeal) Ic.quotientGrading) :=
        Eq.mp (congrArg (fun J : HomogeneousIdeal 𝒜 =>
          letI : GradedAlgebra J.quotientGrading :=
            TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 J.toIdeal J.isHomogeneous
          Smooth (Proj.toSpecCoeff (R := ℂ) (A := MvPolynomial (Fin 6) ℂ ⧸ J.toIdeal)
            J.quotientGrading)) hI).symm hsmoothF
      apply (cubicHypersurface_smooth_iff (c • F) hcF hhomc).mpr
      rw [hmapc]
      exact hsmoothc'
    have hbc : IsCubicFormPoint (c • F) hhomc b := by
      obtain ⟨hsec, hideal⟩ := IsCubicFormPoint.section_and_ideal F hhom b hb
      apply IsCubicFormPoint.of_section_and_ideal
      refine ⟨hsec, fun d s hs => ?_⟩
      rw [hideal d s hs]
      have hmap : LinearMap.applyₗ (R := ℂ) (M₂ := ℂ)
            (⟨c • F, hhomc⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) =
          c • LinearMap.applyₗ (R := ℂ) (M₂ := ℂ)
            (⟨F, hhom⟩ : ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) := by
        ext φ
        have hsub : (⟨c • F, hhomc⟩ :
            ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)) = c • ⟨F, hhom⟩ :=
          Subtype.ext rfl
        simp only [LinearMap.applyₗ_apply_apply, LinearMap.smul_apply, hsub, map_smul]
      rw [hmap,
        TauCeti.SymmetricAlgebra.lift_smul_of_mem_homogeneousSubmodule ℂ _ _ c hs]
      simp [smul_eq_zero, pow_ne_zero d hc0]
    have hz : TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => c • F) =
        TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := by
      ext L
      have hhomF : ∀ i : Fin 1, ((fun _ : Fin 1 => F) i).IsHomogeneous 3 :=
        fun _ => (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
      have hhomc' : ∀ i : Fin 1, ((fun _ : Fin 1 => c • F) i).IsHomogeneous 3 :=
        fun _ => (MvPolynomial.mem_homogeneousSubmodule 3 (c • F)).mp hhomc
      rw [TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep hhomc' L,
        TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep hhomF L]
      constructor <;> intro h i
      · have hi := h i
        rw [MvPolynomial.smul_eval] at hi
        exact (smul_eq_zero.mp hi).resolve_left hc0
      · have hi := h i
        simp [MvPolynomial.smul_eval, hi]
    refine ⟨hcF, hhomc, hsmoothc, hbc, hz, ?_⟩
    intro ψ' hψ' x
    exact congrFun (ambientComparison_unique b (fun x => (ψ' x).1)
      (fun x => (ψ x).1) hψ' hψamb) x
  exact ⟨ψ, ⟨e, η, hA, hB, hC, hD⟩, hψamb, hhol, hholsymm, huniq, hscale⟩

end HodgeAtoms
