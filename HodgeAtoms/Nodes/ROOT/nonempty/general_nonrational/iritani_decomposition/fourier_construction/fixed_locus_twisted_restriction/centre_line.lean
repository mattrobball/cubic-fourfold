module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_line
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option quotPrecheck false
local notation "Tor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
variable {k : Type u} [Field k] {r : ℕ}
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (StackOver.ofSlice F.val F.property.1 F.property.2))

variable {desc : _} (hdesc : IsTorsorQuotientCoconeEvaluation (𝟙 (Tor k r)) F F
      (trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val) (𝟙 _) desc)

include hF in
/-- A line pulled back from the centre stays ordinary across the quotient square.
Its first Chern cap is therefore nilpotent on the localized equivariant group. -/
theorem bigJFixed_centre_line {Y Z : StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom Y Z)
    (inc : StackInGroupoids.Hom (StackOver.ofSlice F.val F.property.1 F.property.2).X Z)
    (p : StackInGroupoids.Hom (stackActionQuotient (Tor k r) F
      (trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val)).X Y)
    (sq : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((trivialActionQuotientProjection (Tor k r) F desc hdesc).left.vcomp inc) (p.vcomp π))
    (D : StackFiniteLocallyFreeModule Z) (hD : ∀ x t, (D.pullback x).rank t = 1)
    (V : StackFiniteLocallyFreeModule Y) (hV : ∀ x t, (V.pullback x).rank t = 1)
    (e : V.carrier ≅ (stackFiniteLocallyFree_pullback π D).carrier) :
    let B := stackFiniteLocallyFree_pullback inc D
    let M := stackFiniteLocallyFree_pullback p V
    (∀ x t, (B.pullback x).rank t = 1) ∧
      Nonempty (M.carrier ≅ (stackFiniteLocallyFree_pullback
        (trivialActionQuotientProjection (Tor k r) F desc hdesc).left B).carrier) ∧
      IsNilpotent (localizedEquivariantChernCap
        (⟨F, trivialCoherentAction (yonedaGrp.obj (Tor k r)) F.val, hF⟩ :
          AffineEquivariantDMStack k r) M 1) := by
  intro B M
  obtain ⟨s⟩ := pullback_carrier_iso_of_modification sq D
  have i : M.carrier ≅ (stackFiniteLocallyFree_pullback
      (trivialActionQuotientProjection (Tor k r) F desc hdesc).left B).carrier :=
    stackFiniteLocallyFree_pullbackCarrierIso p e ≪≫
      stackFiniteLocallyFree_pullbackCompIso p π D ≪≫ s ≪≫
      (stackFiniteLocallyFree_pullbackCompIso
        (trivialActionQuotientProjection (Tor k r) F desc hdesc).left inc D).symm
  have hB := stackFiniteLocallyFree_pullback_rank inc D 1 hD
  exact ⟨hB, ⟨i⟩, bigJFixed_fixed_line F hF hdesc B hB M
    (stackFiniteLocallyFree_pullback_rank p V 1 hV) i⟩

end HodgeAtoms
