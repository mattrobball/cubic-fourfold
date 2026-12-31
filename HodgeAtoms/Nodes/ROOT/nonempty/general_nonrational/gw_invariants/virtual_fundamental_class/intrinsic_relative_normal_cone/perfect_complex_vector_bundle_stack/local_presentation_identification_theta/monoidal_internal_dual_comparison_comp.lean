module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
import TauCeti.CategoryTheory.Monoidal.Closed.Equivalence
import TauCeti.CategoryTheory.Monoidal.Closed.Naturality

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms

/-- If a monoidal functor `H` is monoidally naturally isomorphic to a composite
`F ⋙ G` where `G` is an equivalence, and the dual comparison of `F` is invertible,
then the dual comparison of `H` is invertible. -/
theorem isIso_monoidalInternalDualComparison_comp_of_equivalence
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.Monoidal] [G.Monoidal] [H.Monoidal] [G.IsEquivalence]
    (t : F ⋙ G ≅ H) [NatTrans.IsMonoidal t.hom]
    (P : C) (hF : IsIso (monoidalInternalDualComparison F P)) :
    IsIso (monoidalInternalDualComparison H P) := by
  haveI : IsIso ((F.ihomComparison P).app (𝟙_ C) ≫
      (ihom (F.obj P)).map (Functor.OplaxMonoidal.η F)) := by
    rwa [← monoidalInternalDualComparison_eq]
  haveI : IsIso ((F.ihomComparison P).app (𝟙_ C)) :=
    IsIso.of_isIso_comp_right ((F.ihomComparison P).app (𝟙_ C))
      ((ihom (F.obj P)).map (Functor.OplaxMonoidal.η F))
  haveI : IsIso (((F ⋙ G).ihomComparison P).app (𝟙_ C)) := by
    rw [Functor.ihomComparison_comp (F := F) (G := G) P (𝟙_ C)]
    haveI : IsIso (G.ihomComparison (F.obj P)) :=
      Functor.ihomComparison_isIso_of_equivalence G (F.obj P)
    haveI : IsIso ((G.ihomComparison (F.obj P)).app (F.obj (𝟙_ C))) := inferInstance
    haveI : IsIso (G.map ((F.ihomComparison P).app (𝟙_ C))) := inferInstance
    infer_instance
  haveI : IsIso ((H.ihomComparison P).app (𝟙_ C)) := by
    have hμ : Functor.LaxMonoidal.μ (F ⋙ G) P ((ihom P).obj (𝟙_ C)) ≫
        t.hom.app (P ⊗ (ihom P).obj (𝟙_ C)) =
      (t.hom.app P ⊗ₘ t.hom.app ((ihom P).obj (𝟙_ C))) ≫
        Functor.LaxMonoidal.μ H P ((ihom P).obj (𝟙_ C)) :=
      NatTrans.IsMonoidal.tensor (τ := t.hom) P ((ihom P).obj (𝟙_ C))
    exact (Functor.isIso_ihomComparison_app_iff_of_natIso (F ⋙ G) H t P (𝟙_ C) hμ).1
      (by infer_instance)
  rw [monoidalInternalDualComparison_eq H P]
  haveI : IsIso ((ihom (H.obj P)).map (Functor.OplaxMonoidal.η H)) := inferInstance
  infer_instance

end HodgeAtoms
