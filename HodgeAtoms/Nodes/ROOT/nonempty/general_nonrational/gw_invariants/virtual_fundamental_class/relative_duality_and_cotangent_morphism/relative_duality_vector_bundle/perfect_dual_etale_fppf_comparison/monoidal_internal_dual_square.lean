module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- The internal-dual comparison commutes with a square of strong monoidal
functors whose comparison isomorphism is monoidal. -/
@[blueprint "monoidal_internal_dual_square"]
theorem monoidalInternalDualSquare
    {C D D' E : Type*} [Category* C] [Category* D] [Category* D'] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory D'] [MonoidalCategory E]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed D'] [MonoidalClosed E]
    (F : C ⥤ D) (G : D ⥤ E) (F' : C ⥤ D') (G' : D' ⥤ E)
    [F.Monoidal] [G.Monoidal] [F'.Monoidal] [G'.Monoidal]
    (a : F ⋙ G ≅ F' ⋙ G') [NatTrans.IsMonoidal a.hom] (P : C) :
    a.hom.app (P ⟶[C] 𝟙_ C) ≫ G'.map (monoidalInternalDualComparison F' P) ≫
        monoidalInternalDualComparison G' (F'.obj P) ≫ (pre (a.hom.app P)).app (𝟙_ E) =
      G.map (monoidalInternalDualComparison F P) ≫ monoidalInternalDualComparison G (F.obj P) := by
  have h := (monoidalInternalDualCoherence (F ⋙ G) (F' ⋙ G') (𝟭 E)
    P P (𝟙 P) a).2.2.2
  let : NatTrans.IsMonoidal (Iso.refl F).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))
  let : NatTrans.IsMonoidal (Iso.refl F').hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 F'))
  have hF := (monoidalInternalDualCoherence F F G P P (𝟙 P) (Iso.refl F)).2.2.1
  have hF' := (monoidalInternalDualCoherence F' F' G' P P (𝟙 P) (Iso.refl F')).2.2.1
  simpa only [hF, hF', Category.assoc] using h

end HodgeAtoms
