module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.generatingSections_restrict_overMap

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

@[blueprint "finite_locally_free_has_finite_local_bases"]
theorem exists_finite_local_bases
    (M : SheafOfModules.{u} (ringCatSheaf R))
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) M) :
    ∃ q : M.LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧ q.IsFiniteType := by
  obtain ⟨hLoc, hPres⟩ := hM
  obtain ⟨q, hq⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M := M)
  obtain ⟨p, hp⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  let r := GrothendieckTopology.CoversTop.commonRefinement q.coversTop p.coversTop
  have h : ∀ i : r.I, ∃ ρ : (M.over (r.X i)).GeneratingSections,
      IsIso ρ.π ∧ ρ.IsFiniteType := fun i ↦ by
    obtain ⟨σ, _, _, hσ, _⟩ := generatingSections_restrict_overMap R M
      (q.generators (r.leftIndex i)) (r.left i)
    obtain ⟨τ, _, _, _, hτ⟩ := generatingSections_restrict_overMap R M
      (p.generators (r.rightIndex i)) (r.right i)
    exact SheafOfModules.GeneratingSections.exists_isIso_π_isFiniteType (R := R.over (r.X i))
      σ τ (hσ := hσ (hq.isIso (r.leftIndex i))) (hτ := hτ (hp.isFiniteType (r.rightIndex i)))
  choose ρ hρ using h
  refine ⟨{ I := r.I, X := r.X, coversTop := r.coversTop, generators := ρ }, ?_, ?_⟩
  · constructor
    intro i
    exact (hρ i).1
  · constructor
    intro i
    exact (hρ i).2

end HodgeAtoms
