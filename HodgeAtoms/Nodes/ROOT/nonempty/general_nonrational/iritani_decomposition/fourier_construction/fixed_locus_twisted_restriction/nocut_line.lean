module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.centre_two
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
local notation "PB" => stackFiniteLocallyFree_pullback

/-- Pulling a central line first to the degree realization and then
back along the inverse identification recovers its pullback to the cover. -/
theorem bigJFixed_nocut_line {S : Scheme.{0}} {M C : StackOver S}
    (p : StackOver.Hom M C) (e : M = C) (hp : p = eqToHom (congrArg StackOver.toOver e))
    {D : StackInGroupoids.{0}} (inc : StackInGroupoids.Hom D C.X)
    (B : StackFiniteLocallyFreeModule C.X) :
    let γ := inc.vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left
    Nonempty ((PB inc B).carrier ≅ (PB γ (PB p.left B)).carrier) := by
  subst C
  subst p
  intro γ
  let u : StackInGroupoids.Hom M.X M.X := 𝟙 M.X.toSchPseudofunctor
  obtain ⟨a⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso inc u γ (Iso.refl _) B
  have h : PB u B = B := stackFiniteLocallyFree_pullback_id_eq B
  change Nonempty ((PB inc B).carrier ≅ (PB γ (PB u B)).carrier)
  exact ⟨eqToIso (congrArg (fun X => (PB inc X).carrier) h.symm) ≪≫ a ≪≫
    eqToIso (congrArg (fun X => (PB γ X).carrier) h.symm)⟩

end HodgeAtoms.Stack
