module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_degree_relation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

set_option cleanup.letToHave false in
/-- The lattice degree of `(ι_*c, 0, 0, 0)` plus the determinant correction
`ν(c) · deg(a)` equals the Novikov degree of `c` on the center. -/
@[blueprint "center_degree_correction"]
theorem centerDegreeCorrection
    (X Z : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj)) :
    let i : Z.scheme ⟶ X.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    let hi : i ≫ X.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w eZ.hom
    let MZ := effectiveNumericalCurveClasses Z.over.hom
    let ρ := (degreeOnNumericalQuotient Z.over.hom
      ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)).comp MZ.subtype
    let ν := (if Even (r : ℤ) then (1 : ℤ) else 2) • ρ
    let degA : ℤ := if Even (r : ℤ) then -2 else -1
    let lat := equivariantCurveLattice ℂ X.over I r hr hcodim model g
    let QW := lat.2.1.1
    ∀ c : MZ, lat.1.2.2.2 (((numericalInclusionPushforward i hi c).1, 0)) + ν c * degA =
      novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c := by
  intro i hi MZ ρ ν degA lat _QW c
  have hgeom :
      novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c +
        2 * ρ c =
      novikov_ring.actualNovikovGrading X.over (TopologicalSpace.dim X.over.left)
        (numericalInclusionPushforward i hi c) := by
    simpa [ρ] using centerTangentDegreeRelation X Z i hi r N hN c
  have hlat :
      lat.1.2.2.2 (((numericalInclusionPushforward i hi c).1, 0)) =
        novikov_ring.actualNovikovGrading X.over (TopologicalSpace.dim X.over.left)
          (numericalInclusionPushforward i hi c) := by
    have hNotTop : topologicalKrullDim X.scheme ≠ ⊤ :=
      topologicalKrullDim_ne_top_of_locallyOfFiniteType X.structureMap
    have hNotBot : topologicalKrullDim X.scheme ≠ ⊥ := by
      rw [topologicalKrullDim, Order.krullDim_ne_bot_iff]
      obtain ⟨x⟩ := (inferInstance : Nonempty X.scheme)
      exact ⟨⟨closure ({x} : Set X.scheme), isIrreducible_singleton.closure,
        isClosed_closure⟩⟩
    let dimension := (topologicalKrullDim X.scheme).unbot hNotBot
    have hFinite : dimension ≠ ⊤ := by
      intro hTop
      apply hNotTop
      rw [← WithBot.coe_unbot (topologicalKrullDim X.scheme) hNotBot]
      change (dimension : WithBot ℕ∞) = ⊤
      rw [hTop]
      exact WithBot.coe_top
    let dimX := dimension.untop hFinite
    have hdim :
        WithTop.untop ((topologicalKrullDim X.scheme).unbot hNotBot) hFinite =
          TopologicalSpace.dim X.scheme := by
      lift topologicalKrullDim X.scheme to ℕ∞ using hNotBot with d hd
      cases d with
      | top => exact False.elim (hNotTop rfl)
      | coe n => simp [TopologicalSpace.dim, ← hd]; rfl
    dsimp [lat, equivariantCurveLattice,
      Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials]
    simp only [hdim]
    dsimp [novikov_ring.actualNovikovGrading]
    rfl
  calc
    lat.1.2.2.2 (((numericalInclusionPushforward i hi c).1, 0)) + ν c * degA =
        novikov_ring.actualNovikovGrading X.over (TopologicalSpace.dim X.over.left)
          (numericalInclusionPushforward i hi c) + ν c * degA := by rw [hlat]
    _ = novikov_ring.actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c := by
      rw [← hgeom]
      by_cases heven : Even (r : ℤ)
      · simp [ν, degA, MZ, heven]; ring
      · simp [ν, degA, MZ, heven]

end HodgeAtoms
