module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import Mathlib.Data.Fin.VecNotation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.chamber_generators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.BlowupCoefficientRings

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The coordinate homomorphism, effective monoid `Q_W`, chamber cones `C_X` and `C_X̃`, and
lattice degree map of `equivariantCurveLattice` do not depend on the projective-line scaling
action model or degeneration geometry. -/
theorem equivariantCurveLattice_independent
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    {model model' : Σ T : Grp (Over Base), ModObj T.X Pline[Base]}
    (g : degenerationGeometry X.over I model)
    (g' : degenerationGeometry X.over I model') :
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim model g
    let lat' := equivariantCurveLattice ℂ X.over I r hr hcodim model' g'
    lat.1.2.1 = lat'.1.2.1 ∧
    lat.2.1.1 = lat'.2.1.1 ∧
    lat.2.1.2.1 = lat'.2.1.2.1 ∧
    lat.2.1.2.2 = lat'.2.1.2.2 ∧
    lat.1.2.2.2 = lat'.1.2.2.2 := by
  intro lat lat'
  have hinf : g.infinityComponent = g'.infinityComponent :=
    degenerationGeometry_infinityComponent_eq X.over I g g'
  have hcoord : lat.1.2.1 = lat'.1.2.1 := by
    have hc1 := (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim model g).1
    have hc2 := (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim model' g').1
    have hsheaf_eq :
        ∀ {f₁ f₂ : X.over ⟶ masterBlowup X.over I}
          (h₁ : (f₁.left ≫ eqToHom (masterBlowup_left X.over I)).ker.IsEffectiveCartier)
          (h₂ : (f₂.left ≫ eqToHom (masterBlowup_left X.over I)).ker.IsEffectiveCartier),
          f₁ = f₂ → h₁.toInvertibleSheaf = h₂.toInvertibleSheaf := by
      rintro f _ h₁ h₂ rfl
      rfl
    have hinfSheaf :
        (degenerationInfinityDivisorEffectiveCartier X.over I model g).toInvertibleSheaf =
          (degenerationInfinityDivisorEffectiveCartier X.over I model' g').toInvertibleSheaf :=
      hsheaf_eq _ _ hinf
    have hdefSheaf :
        g.deformationCartier.toInvertibleSheaf = g'.deformationCartier.toInvertibleSheaf := rfl
    refine AddMonoidHom.ext fun δ => ?_
    rw [hc1, hc2,
      coordinatesAndCurveMonomials_apply (K := ℂ) ℂ X.over I r hr hcodim model g δ,
      coordinatesAndCurveMonomials_apply (K := ℂ) ℂ X.over I r hr hcodim model' g' δ,
      hinfSheaf, hdefSheaf]
  have hQW : lat.2.1.1 = lat'.2.1.1 := by
    have hq1 := (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim model g).2
    have hq2 := (equivariantCurveLattice_coordinates ℂ X.over I r hr hcodim model' g').2
    rw [hq1, hq2, hcoord]
  have hcones1 := equivariantCurveLattice_cones ℂ X.over I r hr hcodim model g
  have hcones2 := equivariantCurveLattice_cones ℂ X.over I r hr hcodim model' g'
  have hCX : lat.2.1.2.1 = lat'.2.1.2.1 := by
    rw [hcones1.1, hcones2.1, hQW]
  have hCXt : lat.2.1.2.2 = lat'.2.1.2.2 := by
    rw [hcones1.2, hcones2.2, hQW]
  have hwt : lat.1.2.2.2 = lat'.1.2.2.2 := by
    have : IsProjective X.over.hom := X.projective
    have : IsProper (X.over.left ↘ Base) := inferInstanceAs (IsProper X.over.hom)
    have : Smooth (X.over.left ↘ Base) := inferInstanceAs (Smooth X.over.hom)
    have : SmoothOfRelativeDimension (TopologicalSpace.dim X.over.left) (X.over.left ↘ Base) :=
      SmoothOfRelativeDimension.of_isIntegral X.over.hom
    rw [equivariantCurveLattice_weight X.over I r hr hcodim model g
        (TopologicalSpace.dim X.over.left),
      equivariantCurveLattice_weight X.over I r hr hcodim model' g'
        (TopologicalSpace.dim X.over.left)]
  exact ⟨hcoord, hQW, hCX, hCXt, hwt⟩

/-- Every element of the effective monoid `Q_W` of the equivariant curve lattice has last
coordinate equal to zero. -/
theorem equivariantCurveLattice_qW_snd_two_eq_zero
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model)
    {q : N₁[X] × (Fin 3 → ℤ)}
    (hq : q ∈ (equivariantCurveLattice (K := K) R X I r hr hcodim model g).2.1.1) :
    q.2 2 = 0 := by
  have hcoords := equivariantCurveLattice_coordinates (K := K) R X I r hr hcodim model g
  rw [hcoords.2] at hq
  rcases hq with ⟨δ, -, rfl⟩
  rw [hcoords.1, coordinatesAndCurveMonomials_apply (K := K) R X I r hr hcodim model g δ]
  rfl

/-- In the equivariant curve lattice for any projective-line scaling action model and degeneration
geometry, the blowup substitution coordinates preserve the lattice degree up to the Laurent shift
`(-2 if Even r else -1)` on the second component. -/
theorem weight_blowupSubstitution_of_model
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]])
    (g : degenerationGeometry X I model)
    (l : N₁[X] × (Fin 3 → ℤ)) :
    let wt := (equivariantCurveLattice (K := K) R X I r hr hcodim model g).1.2.2.2
    let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
    wt ((blowupSubstitutionCoordinates N₁[X] s).1 l) +
      (blowupSubstitutionCoordinates N₁[X] s).2 l *
        (if Even (r : ℤ) then -2 else -1) = wt l := by
  classical
  intro wt s
  have hgen := equivariantCurveLattice_chamber_generators (K := K) R X I r hr hcodim model g
  have hS : wt (0, ![0, 0, 1]) = 2 := hgen.1
  have hq : wt (0, ![0, 1, -1]) = 2 * ((r : ℤ) - 1) := hgen.2.1
  have hdiff1 : ((0, ![0, 1, -1]) : N₁[X] × (Fin 3 → ℤ)) =
      (0, ![0, 1, 0]) - (0, ![0, 0, 1]) := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  have hy : wt (0, ![0, 1, 0]) = 2 * (r : ℤ) := by
    have h := congrArg wt hdiff1
    rw [map_sub, hq, hS] at h
    linarith
  have hdiff2 : ((0, ![0, -1, 1]) : N₁[X] × (Fin 3 → ℤ)) =
      (0, ![0, 0, 1]) - (0, ![0, 1, 0]) := by
    refine Prod.ext rfl ?_
    funext i
    fin_cases i <;> simp
  have ha2 : wt (0, ![0, -1, 1]) = 2 - 2 * (r : ℤ) := by
    have h := congrArg wt hdiff2
    rw [map_sub, hS, hy] at h
    exact h
  have hsub1 : (blowupSubstitutionCoordinates N₁[X] s).1 l =
      l - (l.2 2) • (0, ![0, -1, 1]) := by
    rw [blowupSubstitution_fst_apply]
    refine Prod.ext ?_ ?_
    · simp
    · funext i
      fin_cases i <;> simp
  have hwt1 : wt ((blowupSubstitutionCoordinates N₁[X] s).1 l) =
      wt l - (l.2 2) * (2 - 2 * (r : ℤ)) := by
    rw [hsub1, map_sub, map_zsmul, ha2, zsmul_eq_mul, Int.cast_id]
  have hs : ((s : ℕ) : ℤ) = if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) :=
    ramificationIndex_natCast (r : ℤ) (by exact_mod_cast hr)
  rw [hwt1, blowupSubstitution_snd_apply, hs]
  by_cases he : Even (r : ℤ) <;> simp [he] <;> ring

end HodgeAtoms
