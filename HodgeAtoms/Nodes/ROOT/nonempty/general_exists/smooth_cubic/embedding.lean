module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.standard_projective_o1_hypotheses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.child1.homeomorphism.zero_locus_complex_point_homeomorph.coordinate_bijection
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

public section

open AlgebraicGeometry CategoryTheory
open scoped LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra
-- The library topology on the projectivization is the one of its charts.
attribute [-instance] ComplexProjectiveSpace.instTopologicalSpace

/-- The morphism from the standard projective space over `ℂ` to the projective space over the
integers. -/
local notation "toIntegral(" n ")" => (Iso.hom (standardProjectiveComparison n) ≫
  Limits.pullback.snd (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
    (Limits.terminal.from (Proj (ComplexProjectiveSpace.UniversalGrading n))))

/-- A complex point of the standard projective space over `ℂ` is determined by its morphism to the
projective space over the integers. -/
theorem complexPoint_standardProjective_ext {n : ℕ} {a b : ComplexPoint (standardProjectiveO1 n).1}
    (h : a.left ≫ toIntegral(n) = b.left ≫ toIntegral(n)) : a = b := by
  have hbase : (standardProjectiveComparison n).hom ≫
      ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) =
      (standardProjectiveO1 n).1.hom :=
    (Iso.eq_inv_comp _).mp (standardProjectiveComparison_inv_toBase n).symm
  have hfst (c : ComplexPoint (standardProjectiveO1 n).1) :
      (c.left ≫ (standardProjectiveComparison n).hom) ≫
        ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)) = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (c.left ≫ ·) hbase).trans (Over.w c))
  apply Over.OverMorphism.ext
  refine (cancel_mono (standardProjectiveComparison n).hom).mp ?_
  refine Limits.pullback.hom_ext ?_ ?_
  · exact (hfst a).trans (hfst b).symm
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

/-- The integral morphism of the point with homogeneous coordinates `v`. -/
theorem standardProjectiveComplexPointMap_toIntegral {n : ℕ} (x : TauCeti.ComplexProjectiveSpace n)
    (v : Fin (n + 1) → ℂ) (hv : v ≠ 0)
    (hx : TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n x =
      Projectivization.mk ℂ v hv) :
    (standardProjectiveComplexPointMap n x).left ≫ toIntegral(n) =
      ComplexProjectiveSpace.chartIntegralProj v hv := by
  have h1 : (standardProjectiveComplexPointMap n x).left =
      ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫ (standardProjectiveComparison n).inv := by
    have h2 : (standardProjectiveComplexPointMap n x).left =
        (ComplexProjectiveSpace.projectivizationToComplexPoint
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n x)).left ≫
            (standardProjectiveComparison n).inv := rfl
    rw [h2, hx]
    rfl
  refine (congrArg (· ≫ toIntegral(n)) h1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (ComplexProjectiveSpace.vectorToProjectiveSpace v hv ≫ ·)
    (Iso.inv_hom_id_assoc _ _)).trans ?_
  exact ComplexProjectiveSpace.vectorToProjectiveSpace_toProj v hv

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The inclusion of the hypersurface of a smooth cubic equation in the standard projective space of
dimension five. -/
noncomputable def inclusion : F.hypersurface ⟶ (standardProjectiveO1 5).1 :=
  Over.homMk (cubicHypersurfaceInclusion F.form F.ne_zero F.mem_homogeneous)
    (cubicHypersurfaceInclusion_comp_structure F.form F.ne_zero F.mem_homogeneous)

/-- The inclusion is the closed immersion of the cubic hypersurface. -/
theorem inclusion_def : F.inclusion =
    Over.homMk (cubicHypersurfaceInclusion F.form F.ne_zero F.mem_homogeneous)
      (cubicHypersurfaceInclusion_comp_structure F.form F.ne_zero F.mem_homogeneous) := by
  rfl

instance : IsClosedImmersion F.inclusion.left :=
  cubicHypersurfaceInclusion_isClosedImmersion F.form F.ne_zero F.mem_homogeneous

/-- The map from the complex points of the hypersurface of a smooth cubic equation to the space of
lines of `ℂ⁶`, given by homogeneous coordinates. -/
@[blueprint "nl_smooth_cubic_embedding"]
noncomputable def toProjective (x : F.Points) : ℙ ℂ (Fin (5 + 1) → ℂ) :=
  TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5
    ((Equiv.ofBijective _ (standardProjectiveComplexPointMapBijective 5)).symm
      (Point.map F.inclusion x))

/-- The point of the standard projective space with the homogeneous coordinates of `x`. -/
theorem standardProjectiveComplexPointMap_toProjective (x : F.Points) :
    standardProjectiveComplexPointMap 5
      ((TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5).symm (F.toProjective x)) =
      Point.map F.inclusion x := by
  rw [toProjective, Homeomorph.symm_apply_apply]
  exact Equiv.ofBijective_apply_symm_apply _ (standardProjectiveComplexPointMapBijective 5) _

open scoped Manifold ContDiff in
/-- The map to projective space is a holomorphic smooth embedding. -/
theorem isSmoothEmbedding_toProjective :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) ω F.toProjective := by
  have := (standardProjectiveO1_hypotheses 5).1
  obtain ⟨e, he⟩ := standardProjectiveComplexPointDiffeomorph 5
  have h1 := closedImmersion_complexPoint_isSmoothEmbedding F.inclusion 5 4
  have h2 := (TauCeti.ComplexProjectiveSpace.diffeomorphProjectivization 5 ω).isSmoothEmbedding_comp (by simp) (e.symm.isSmoothEmbedding_comp (by simp) h1)
  refine (congrArg _ (funext fun x => ?_)).mp h2
  refine (congrFun (TauCeti.ComplexProjectiveSpace.coe_diffeomorphProjectivization (n := 5) ω)
    _).trans ?_
  refine congrArg (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5) ?_
  apply e.injective
  refine (e.apply_symm_apply _).trans ?_
  exact (Equiv.ofBijective_apply_symm_apply _ (standardProjectiveComplexPointMapBijective 5) _).symm.trans
    (he _).symm

/-- The image of the map to projective space is the zero locus of the cubic. -/
theorem range_toProjective :
    Set.range F.toProjective = TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F.form) := by
  obtain ⟨ψ, hψ⟩ := cubicCoordinateBijection F.form F.ne_zero F.mem_homogeneous
  have key (p : ↥(TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F.form)) :
      F.toProjective (ψ p) = p.1 := by
    let q := (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5).symm p.1
    have hq : standardProjectiveComplexPointMap 5 q = Point.map F.inclusion (ψ p) := by
      refine complexPoint_standardProjective_ext ?_
      refine (standardProjectiveComplexPointMap_toIntegral q p.1.rep p.1.rep_ne_zero
        ((Homeomorph.apply_symm_apply _ _).trans p.1.mk_rep.symm)).trans ?_
      refine (hψ p p.1.rep p.1.rep_ne_zero p.1.mk_rep).symm.trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      exact congrArg (fun m => (ψ p).left ≫ cubicHypersurfaceInclusion F.form F.ne_zero
        F.mem_homogeneous ≫ m) (standardProjectiveComparison_hom_snd 5).symm
    have h1 := (standardProjectiveComplexPointMapBijective 5).1
      ((F.standardProjectiveComplexPointMap_toProjective (ψ p)).trans hq.symm)
    exact (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5).symm.injective h1
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    rw [← ψ.apply_symm_apply x, key]
    exact (ψ.symm x).2
  · intro hp
    exact ⟨ψ ⟨p, hp⟩, key ⟨p, hp⟩⟩

end SmoothCubicEquation

end HodgeAtoms
