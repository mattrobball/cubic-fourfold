module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Data.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.hc_projective_composite.projective_base_bridge.projective_bundle_finite_presentation
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- The structure morphism of the projective bundle of lines in a finite locally free
module of constant rank `r ≥ 1` over a smooth projective complex scheme is a projective
morphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.projective_bundle_projective"]
theorem projectiveBundleFormula_surjective.projective_bundle_projective
    (Z : Scheme.{0}) (fZ : Z ⟶ Spec (CommRingCat.of ℂ))
    [Smooth fZ] [IsProjective fZ]
    (E : Z.Modules) (hE : Scheme.Modules.isFiniteLocallyFree Z E)
    (r : ℕ) (hr : 1 ≤ r)
    (hRank : ∀ z : Z, ∃ U : Z.Opens, z ∈ U ∧ Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E ≅ SheafOfModules.free (Fin r))) :
    IsProjective
      (projectiveBundleOfLines Z E hE r hr
        (fun z => by
          obtain ⟨U, hzU, hIso⟩ := hRank z
          exact ⟨U, hzU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).1.hom := by
  classical
  set Eflf : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf Z :=
    ⟨E, hE⟩ with hEflf
  haveI : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual Eflf).obj.IsQuasicoherent :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual Eflf).obj.isQuasicoherent_of_isFiniteLocallyFree
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual Eflf).property
  haveI : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual Eflf).obj.IsFiniteType := by
    haveI hpres : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual Eflf).obj.IsFinitePresentation :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual Eflf).property.2
    infer_instance
  exact projective_bundle_finite_presentation Z fZ
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual Eflf).obj

end HodgeAtoms
