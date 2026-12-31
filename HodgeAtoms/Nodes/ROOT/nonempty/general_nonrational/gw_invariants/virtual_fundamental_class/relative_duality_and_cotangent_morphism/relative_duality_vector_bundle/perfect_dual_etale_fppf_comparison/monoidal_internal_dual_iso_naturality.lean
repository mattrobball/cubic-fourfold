module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
import StacksFrontier.Algebra.Homology.InternalHomComplex

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- Naturality of the canonical internal-dual comparison along a monoidal natural
isomorphism between strong monoidal functors, in inverse form. -/
theorem monoidalInternalDualComparison_comp_iso
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E)
    [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (a : F ⋙ G ≅ H) [NatTrans.IsMonoidal a.hom] (X : C) :
    a.symm.hom.app ((ihom X).obj (𝟙_ C)) ≫
        monoidalInternalDualComparison (F ⋙ G) X =
      monoidalInternalDualComparison H X ≫
        (MonoidalClosed.pre (a.hom.app X)).app (𝟙_ E) := by
  haveI : NatTrans.IsMonoidal a.symm.hom := Iso.instIsMonoidalInvFunctor a
  have h := (monoidalInternalDualCoherence (F := H) (G := F ⋙ G)
      (H := 𝟭 E) X X (𝟙 X) a.symm).2.2.2
  have hpre : (MonoidalClosed.pre (a.symm.hom.app X)).app (𝟙_ E) ≫
      (MonoidalClosed.pre (a.hom.app X)).app (𝟙_ E) = 𝟙 _ := by
    rw [Stacks.CategoryTheory.MonoidalClosed.pre_app_comp (a.hom.app X)
      (a.symm.hom.app X) (𝟙_ E)]
    simp only [Iso.symm_hom, Iso.hom_inv_id_app, MonoidalClosed.pre_id,
      NatTrans.id_app]
  have h2 := congrArg
    (fun t => t ≫ (MonoidalClosed.pre (a.hom.app X)).app (𝟙_ E)) h
  simp only [Category.assoc] at h2
  rw [hpre] at h2
  simpa only [Category.comp_id] using h2

end HodgeAtoms
