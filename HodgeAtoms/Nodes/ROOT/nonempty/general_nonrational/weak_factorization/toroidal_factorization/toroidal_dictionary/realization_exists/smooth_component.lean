module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.coordinate_subspace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.smooth_closed_local
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import Hironaka.Resolution.Algebraic.Kol07.ComponentwiseTransforms
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Boundary components are smooth when coordinate maps exist
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A coordinate hyperplane of an affine space over the complex numbers is smooth. -/
private theorem smooth_hyperplane {n : Type} [Finite n] (r : n) :
    Smooth ((Scheme.IdealSheafData.vanishingIdeal
      (⟨(𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}, Scheme.zeroLocus_isClosed _ _⟩ :
        Closeds 𝔸(n; 𝐒))).subschemeι ≫ (𝔸(n; 𝐒) ↘ 𝐒)) := by
  let H : Closeds 𝔸(n; 𝐒) :=
    ⟨(𝔸(n; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}, Scheme.zeroLocus_isClosed _ _⟩
  let i := (Scheme.IdealSheafData.vanishingIdeal H).subschemeι
  have hi : Set.range i = (H : Set 𝔸(n; 𝐒)) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Hironaka.Sequence.support_vanishingIdeal_eq]
  obtain ⟨D, j, hj, hs, hjr⟩ := exists_smooth_coordinate_zeroLocus (𝟙 𝔸(n; 𝐒)) {r}
  have hjH : Set.range j = (H : Set 𝔸(n; 𝐒)) := by
    ext v
    rw [hjr v]
    exact ⟨fun h => h r rfl, fun h k hk => by obtain rfl := hk; exact h⟩
  have : IsReduced D := (j ≫ 𝟙 _ ≫ (𝔸(n; 𝐒) ↘ 𝐒)).isReduced_of_smooth
  have : IsReduced (Scheme.IdealSheafData.vanishingIdeal H).subscheme := inferInstance
  have h1 : Set.range j ⊆ Set.range i := (hjH.trans hi.symm).le
  have h2 : Set.range i ⊆ Set.range j := (hi.trans hjH.symm).le
  let l := Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced i j h1
  let l' := Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced j i h2
  have hl : l ≫ i = j := Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac i j h1
  have hl' : l' ≫ j = i := Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac j i h2
  have hiso : IsIso l' := by
    refine ⟨l, ?_, ?_⟩
    · rw [← cancel_mono i, Category.assoc, hl, hl', Category.id_comp]
    · rw [← cancel_mono j, Category.assoc, hl', hl, Category.id_comp]
  change Smooth (i ≫ (𝔸(n; 𝐒) ↘ 𝐒))
  have h3 : i ≫ (𝔸(n; 𝐒) ↘ 𝐒) = l' ≫ j ≫ 𝟙 _ ≫ (𝔸(n; 𝐒) ↘ 𝐒) := by
    rw [Category.id_comp, ← Category.assoc, hl']
  rw [h3]
  infer_instance

/-- Let `U` be an open subset of a scheme `W` over the complex numbers and `r` a ray of its boundary
complex. If every point of the boundary component of `r` has an open neighbourhood with a smooth
morphism over the complex numbers to a finite-dimensional affine space, one coordinate of which
vanishes exactly on this component, then the component with its reduced structure is smooth. -/
theorem smooth_component_of_coordinate_maps {W : Over 𝐒} {U : W.left.Opens}
    (r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray)
    (h : ∀ z ∈ (toroidalBoundaryComplex.component r : Set W.left), ∃ (V : W.left.Opens) (_ : z ∈ V)
      (R : Set (toroidalBoundaryComplex W.left (U : Set W.left)).Ray) (_ : Finite R)
      (b : V.toScheme ⟶ 𝔸(R; 𝐒)) (_ : Smooth b) (hr : r ∈ R), b ≫ (𝔸(R; 𝐒) ↘ 𝐒) = V.ι ≫ W.hom ∧
        ∀ x : V.toScheme, b x ∈ (𝔸(R; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 ⟨r, hr⟩} ↔
          V.ι x ∈ (toroidalBoundaryComplex.component r : Set W.left)) :
    Smooth (reducedClosedSubschemeι
      ⟨toroidalBoundaryComplex.component r, (toroidalBoundaryComplex.component r).isClosed⟩ ≫
        W.hom) := by
  refine smooth_vanishingIdeal_of_local W.hom
    ⟨toroidalBoundaryComplex.component r, (toroidalBoundaryComplex.component r).isClosed⟩
    fun z hz => ?_
  obtain ⟨V, hzV, R, hR, b, hb, hr, hover, hcoord⟩ := h z hz
  exact ⟨V, hzV, _, Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType (𝔸(R; 𝐒) ↘ 𝐒),
    𝔸(R; 𝐒) ↘ 𝐒, b, hb, ⟨_, Scheme.zeroLocus_isClosed _ _⟩, hover, hcoord, smooth_hyperplane _⟩

end HodgeAtoms
