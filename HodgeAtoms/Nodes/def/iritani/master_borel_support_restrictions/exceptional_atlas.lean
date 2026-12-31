module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.atlas_transport
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.master_numerical_pairing_kernel.master_infinity_restriction_kernel.blowup_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.NormalCoordinates
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (I).blowUpπ ≫ (X).hom)

/-- The exceptional divisor of the deformation has finite product charts
over the original centre, with fibre of complex dimension r. -/
theorem masterExceptionalAtlas
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (e : Z[X ⊗ Pline,masterBlowupCentre X I] ≅ Z[X,I]) :
    let f := Point.continuousMap (masterExceptionalProj (X ⊗ Pline) (masterBlowupCentre X I) ≫ e.hom)
    ∃ (m : ℕ) (U : Fin m → Set (ComplexPoint Z[X,I])),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧
      ∀ i, ∃ a : TopCat.of (f ⁻¹' U i) ≅ TopCat.of (U i × TauCeti.ComplexProjectiveSpace r),
        ∀ x, ((a.hom x).1 : ComplexPoint Z[X,I]) = f x.val := by
  intro f
  let M := X ⊗ Pline
  let C := masterBlowupCentre X I
  let E := D[M,C]
  obtain ⟨n, d, _, hn, hM, hC, _, _, hInt, hProj, _⟩ :=
    masterBlowupCentre_geometry X I r hr hcodim
  let a := (Over.forget S).mapIso e
  haveI : Nonempty C.subscheme := ⟨a.inv (Classical.arbitrary I.subscheme)⟩
  haveI : AlgebraicGeometry.IsIntegral ((Over.forget S).obj Z[X,I]) :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral I.subscheme)
  haveI : AlgebraicGeometry.IsIntegral C.subscheme := isIntegral_of_isOpenImmersion a.hom
  have hd : SmoothOfRelativeDimension d (I.subschemeι ≫ X.hom) := by
    have eq : a.inv ≫ C.subschemeι ≫ M.hom = I.subschemeι ≫ X.hom := Over.w e.inv
    rw [← eq]
    simpa using smoothOfRelativeDimension_comp 0 d a.inv (C.subschemeι ≫ M.hom)
  have dim : d + r = n := by
    haveI : JacobsonSpace I.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.hom)
    obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty (α := I.subscheme)) isClosed_univ.isLocallyClosed
    have hz' : IsClosed ({z} : Set I.subscheme) := hz
    have hi : IsClosed ({I.subschemeι z} : Set X.left) := by
      simpa only [Set.image_singleton] using I.subschemeι.isClosedMap _ hz'
    obtain ⟨m, hm, hmr⟩ := hcodim z
    have hmd : m = d := Nat.cast_injective (R := ℕ∞) (hm.trans
      (SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := I.subschemeι ≫ X.hom) (d := d) z hz'))
    rw [← hmd]
    exact Nat.cast_injective (R := ℕ∞) (hmr.trans
      (SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
        (f := X.hom) (d := n) _ hi))
  have hdim : topologicalKrullDim M.left = topologicalKrullDim C.subscheme + (↑(r + 1 : ℕ)) := by
    rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (n := n + 1) M.hom,
        TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          (n := d) (C.subschemeι ≫ M.hom), ← Nat.cast_add, ← Nat.add_assoc, dim]
  haveI : SmoothOfRelativeDimension (n + 1 - (r + 1)) (C.subschemeι ≫ M.hom) := by
    rw [show n + 1 - (r + 1) = d by omega]
    exact hC
  haveI : IsProjective (C.blowUpπ ≫ M.hom) := (blowup_projectivity (X := M) C).2
  haveI : IsProper E.hom :=
    inferInstanceAs (IsProper (C.exceptionalDivisor.subschemeι ≫ C.blowUpπ ≫ M.hom))
  obtain ⟨m, U, ho, hc, ht⟩ := exceptional_power_basis_hyperplane_comparison_analytic_charts
    M.hom (n + 1) (r + 1) C (by omega) (by omega) hdim
      (separated_analytic_points_t2 E) (generalAnalyticLineBundle_finite_type_second_countable E)
  let b : ComplexPoint Z[M,C] ≃ₜ ComplexPoint Z[X,I] :=
    { toFun := Point.continuousMap e.hom
      invFun := Point.continuousMap e.inv
      left_inv := fun x => show (x ≫ e.hom) ≫ e.inv = x by simp
      right_inv := fun x => show (x ≫ e.inv) ≫ e.hom = x by simp
      continuous_toFun := (Point.continuousMap e.hom).continuous
      continuous_invFun := (Point.continuousMap e.inv).continuous }
  exact ⟨m, finite_atlas_comp_homeomorph (P := TauCeti.ComplexProjectiveSpace r)
    (Point.continuousMap (masterExceptionalProj M C)) f b
    (fun x => Category.assoc x _ _) m U ho hc ht⟩

end HodgeAtoms
