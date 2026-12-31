module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.exceptional_line_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.dual_first_chern
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_subsheaf_relation
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import Hironaka.Scheme.Smooth.ExceptionalDivisor
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalHyperplaneClass.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.local_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.local_products.analytic_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.proper_analytic_points_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)

/-- The classes chosen by the projective bundle relation on the exceptional divisor are the
complex Chern classes of the algebraic normal bundle. -/
@[blueprint "normal_chern_classes_eq_algebraic"]
theorem masterNormalChernClasses_eq_algebraic
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (n : ℕ) [SmoothOfRelativeDimension n X.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.hom)] (hnr : r ≤ n)
    {model : Σ G : Grp (Over S), ModObj G.X Pline}
    (g : degenerationGeometry X I model) :
    ∃ E : FiniteLocallyFreeSheaf.FixedRank (Z[X,I]).left r,
      Nonempty (E.obj.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj) ∧
      ∀ a : Fin (r + 1),
        Classical.choose (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists a =
          algebraicBundleChernClass (Z[X,I]) r E ℂ
            ⟨a.1, by rw [Module.finrank_fin_fun]; exact a.2⟩ := by
  classical
  obtain ⟨E, hE, M, ι, hι, ⟨eM⟩⟩ :=
    exceptional_normal_line_inclusion X I r hr hcodim g.ordinaryCartier
  refine ⟨E, hE, ?_⟩
  have rel := algebraicBundleChernClass_relation_of_line_subsheaf (D[X,I]) (Z[X,I])
    (masterExceptionalProj X I) r E (InvertibleSheaf.dual M) ι (fun x => hι x.left)
  have hp : algebraicLineBundleComplexFirstChern (D[X,I]) (InvertibleSheaf.dual M) =
      masterExceptionalHyperplaneClass X I g := by
    have hd : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r := by
      rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
            (n := n) X.hom,
          TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
            (n := n - r) (I.subschemeι ≫ X.hom), ← Nat.cast_add, Nat.sub_add_cancel hnr]
    have : AlgebraicGeometry.IsProjective (I.blowUpπ ≫ X.hom) :=
      (blowup_projectivity (X := X) I).2
    have : IsProper (D[X,I]).hom :=
      inferInstanceAs (IsProper (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ X.hom))
    have ht2 : T2Space (ComplexPoint (D[X,I])) := separated_analytic_points_t2 (D[X,I])
    have : CompactSpace (ComplexPoint (D[X,I])) := proper_analytic_points_compact (D[X,I])
    have : SmoothOfRelativeDimension (n - 1) (D[X,I]).hom :=
      smoothOfRelativeDimension_exceptional X.hom n r I hnr
    have : SecondCountableTopology (ComplexPoint (D[X,I])) :=
      generalAnalyticLineBundle_finite_type_second_countable (D[X,I])
    rw [masterExceptionalHyperplaneClass_eq]
    exact algebraicLineBundleComplexFirstChern_dual_of_iso (D[X,I]) (n - 1) _ M eM
  rw [hp] at rel
  have hfr : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
  obtain ⟨atlas⟩ := exists_topologicalVectorBundleOnPointsAtlas (Z[X,I]) r E
  have spec := masterNormalChernClass_spec (ComplexPoint (Z[X,I])) (Fin r → ℂ)
    (topologicalVectorBundleOnPoints (Z[X,I]) r E atlas).Fiber ℂ
  dsimp only at spec
  rw [← algebraicBundleChernClass_eq (Z[X,I]) r E atlas ℂ] at spec
  obtain ⟨h0, hdeg, -⟩ := spec
  let c : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint (Z[X,I])) ℂ := fun a =>
    algebraicBundleChernClass (Z[X,I]) r E ℂ ⟨a.1, by rw [hfr]; exact a.2⟩
  have hc : c 0 = 1 ∧
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint (Z[X,I]))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.1),
        c i = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Z[X,I]))).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.1) α) ∧
      ∑ i : Fin (r + 1),
        ordinaryCohomologyPullback ℂ (Point.continuousMap (masterExceptionalProj X I)) (c i) *
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (D[X,I]))).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalHyperplaneClass X I g)) ^ (r - i.1) = 0 := by
    refine ⟨h0, fun i => hdeg ⟨i.1, by rw [hfr]; exact i.2⟩, ?_⟩
    refine (Fintype.sum_equiv (finCongr (by rw [hfr])) _ _ fun i => ?_).trans rel
    have key : r - i.1 = Module.finrank ℂ (Fin r → ℂ) - i.1 := by omega
    rw [key]
    rfl
  intro a
  have U := masterNormalChernClasses_exists_unique X I r hr hcodim g
  exact congrFun (U.unique (Classical.choose_spec U.exists) hc) a

end HodgeAtoms
