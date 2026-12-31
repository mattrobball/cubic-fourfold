module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

import HodgeAtoms.Nodes.«def».qrr_flow.flow_perm.api
import HodgeAtoms.Nodes.«def».qrr_flow.perm_of_lifts
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.absolute
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.tautological

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR HodgeAtoms.Stack

/-- Permuting markings and descendant powers of the numerical flow correlator on homogeneous basis insertions multiplies it by the Koszul sign. -/
theorem qrrFlowTwistedCorrelator_snd_perm (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i)) :
    let C := fun n (d : effectiveNumericalCurveClasses F.over.hom) (k : Fin n → ℕ) =>
      (qrrFlowTwistedCorrelator F W hW V n k).2 d
    ∀ n d k (w : Fin n → I) (σ : Equiv.Perm (Fin n)),
        C n d (k ∘ σ) (fun i => φ (w (σ i))) =
          bulkKoszulSign (fun i => (deg (w i) : ℤ)) σ • C n d k (fun i => φ (w i)) := by
  intro C n d k w σ
  refine qrrFlowTwistedCorrelator_snd_perm_of_lifts F W hW V n d k φ deg hφ w σ ?_
    (fun β => flowCurveRelabel_lift F n β σ)
  intro β M r p i
  obtain ⟨ρ, hρ, hp, hs⟩ := exists_relabel_tautologicalCurve F n β σ
  obtain ⟨g, hg, he, hσ⟩ :=
    StableMapMarkedCotangentPresentation.relabel_of_slice F n β σ p ρ hρ hp hs
  exact ⟨g, hg, he, hσ i⟩

end HodgeAtoms
