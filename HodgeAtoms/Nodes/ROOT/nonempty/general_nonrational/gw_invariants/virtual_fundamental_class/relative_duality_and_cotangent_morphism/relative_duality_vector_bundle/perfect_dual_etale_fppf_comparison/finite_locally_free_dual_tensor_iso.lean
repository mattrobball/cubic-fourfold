module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.dual_tensor_iso_from_finite_local_bases

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- On a small ringed site, with no assumption that the site has pullbacks, the dual-tensor
comparison of a finite locally free module is an isomorphism. -/
@[blueprint "finite_locally_free_dual_tensor_iso"]
theorem isIso_dualTensorIhom_of_isFiniteLocallyFree
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    IsIso (TauCeti.dualTensorIhom M) := by
  obtain ⟨q, hq, hqf⟩ := exists_finite_local_bases (R := R) M hM
  exact isIso_dualTensorIhom_of_finite_local_bases (R := R) M hM q hq hqf

end HodgeAtoms
