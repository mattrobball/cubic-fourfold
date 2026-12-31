module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_carrier_lift2
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.whitney_formula.segre_whitney_etale_lift3

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- The duals of two étale modules of constant ranks `r₁` and `r₀` joined by a
map `d : P₁ ⟶ P₀` are realized by Cartesian finite locally free modules
`M₁` and `M₀` of those ranks, joined by a map `δ` of carriers compatible with
`d` under the dual identifications. -/
@[blueprint "bf_cone_dual_modules"]
theorem dualModulesOfEtaleRanks {S : Scheme.{0}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {r₁ r₀ : ℕ}
    {P₁ P₀ : SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor))}
    (d : P₁ ⟶ P₀)
    (hr₁ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).obj P₁) r₁)
    (hr₀ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).obj P₀) r₀) :
    ∃ (M₁ : StackFiniteLocallyFreeModule Y.X)
      (M₀ : StackFiniteLocallyFreeModule Y.X) (δ : M₀.carrier ⟶ M₁.carrier)
      (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
          (stackFiniteLocallyFree_toEtale M₀) ≅ P₀.dual)
      (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
          (stackFiniteLocallyFree_toEtale M₁) ≅ P₁.dual)
      (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
            (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
          dualIso₀.hom ≫ (MonoidalClosed.pre d).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing Y.X.toSchPseudofunctor)))),
      (∀ (x : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor) (t : x.base),
        (M₁.pullback x).rank t = r₁) ∧
      (∀ (x : Pseudofunctor.CoGrothendieck Y.X.toSchPseudofunctor) (t : x.base),
        (M₀.pullback x).rank t = r₀) := by
  obtain ⟨q₁, hq₁lf, hq₁rk⟩ := hr₁.exists_frames
  obtain ⟨q₀, hq₀lf, hq₀rk⟩ := hr₀.exists_frames
  obtain ⟨q₁', hq₁'lf, hq₁'rk⟩ := rankData_of_restrictScalars_cancel
    (structureSheafComparison Y.X) P₁ r₁ q₁ hq₁lf hq₁rk
  obtain ⟨q₀', hq₀'lf, hq₀'rk⟩ := rankData_of_restrictScalars_cancel
    (structureSheafComparison Y.X) P₀ r₀ q₀ hq₀lf hq₀rk
  obtain ⟨qd₁, hqd₁lf, hqd₁rk⟩ := dual_localGeneratorsData P₁ q₁' hq₁'lf hq₁'rk
  obtain ⟨qd₀, hqd₀lf, hqd₀rk⟩ := dual_localGeneratorsData P₀ q₀' hq₀'lf hq₀'rk
  obtain ⟨qe₁, hqe₁lf, hqe₁rk⟩ := transport_rank_scalars (structureSheafComparison Y.X).symm
    P₁.dual r₁ qd₁ hqd₁lf hqd₁rk
  obtain ⟨qe₀, hqe₀lf, hqe₀rk⟩ := transport_rank_scalars (structureSheafComparison Y.X).symm
    P₀.dual r₀ qd₀ hqd₀lf hqd₀rk
  have hrL₁ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).obj P₁.dual) r₁ :=
    EtaleModuleHasRank.intro qe₁ hqe₁lf hqe₁rk
  have hrL₀ : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).obj P₀.dual) r₀ :=
    EtaleModuleHasRank.intro qe₀ hqe₀lf hqe₀rk
  obtain ⟨M₁, hM₁rank, ⟨α₁⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hY
    ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).obj P₁.dual) r₁ hrL₁
  obtain ⟨M₀, hM₀rank, ⟨α₀⟩⟩ := stackFiniteLocallyFree_ofEtale_hasRank hY
    ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).obj P₀.dual) r₀ hrL₀
  obtain ⟨e₁, he₁⟩ := sheafOfModules_restrictScalars_cancel_iso (structureSheafComparison Y.X) P₁.dual
  obtain ⟨e₀, he₀⟩ := sheafOfModules_restrictScalars_cancel_iso (structureSheafComparison Y.X) P₀.dual
  obtain ⟨δ, hδ⟩ : ∃ δ : M₀.carrier ⟶ M₁.carrier,
      stackFiniteLocallyFree_toEtaleMap δ = α₀.hom ≫
        (SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).map
          ((MonoidalClosed.pre d).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing Y.X.toSchPseudofunctor)))) ≫ α₁.inv := by
    refine ⟨etaleMap_carrierMap Y hY M₀ M₁ hM₀rank hM₁rank ?_, ?_⟩
    · exact α₀.hom ≫
        (SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).map
          ((MonoidalClosed.pre d).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing Y.X.toSchPseudofunctor)))) ≫ α₁.inv
    · exact etaleMap_carrierMap_toEtaleMap Y hY M₀ M₁ hM₀rank hM₁rank _
  refine ⟨M₁, M₀, δ,
    (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).mapIso α₀ ≪≫ e₀,
    (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).mapIso α₁ ≪≫ e₁,
    ?_, hM₁rank, hM₀rank⟩
  have hpre : e₀.hom ≫ (MonoidalClosed.pre d).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Y.X.toSchPseudofunctor))) =
      (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).map
          ((MonoidalClosed.pre d).app
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
              (structureSheafCommRing Y.X.toSchPseudofunctor))))) ≫ e₁.hom := by
    ext X s
    have h0 : ModuleCat.Hom.hom (e₀.hom.val.app X) s = s :=
      ConcreteCategory.congr_hom (he₀ X) s
    show ModuleCat.Hom.hom (((MonoidalClosed.pre d).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing Y.X.toSchPseudofunctor)))).val.app X)
        (ModuleCat.Hom.hom (e₀.hom.val.app X) s) =
      ModuleCat.Hom.hom (e₁.hom.val.app X)
        (ModuleCat.Hom.hom (((MonoidalClosed.pre d).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing Y.X.toSchPseudofunctor)))).val.app X) s)
    rw [h0]
    have h1 : ModuleCat.Hom.hom (e₁.hom.val.app X)
        (ModuleCat.Hom.hom (((MonoidalClosed.pre d).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing Y.X.toSchPseudofunctor)))).val.app X) s) =
      ModuleCat.Hom.hom (((MonoidalClosed.pre d).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing Y.X.toSchPseudofunctor)))).val.app X) s :=
      ConcreteCategory.congr_hom (he₁ X) _
    exact h1.symm
  calc (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫
        ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).mapIso α₁ ≪≫
          e₁).hom
      = (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map α₀.hom ≫
        (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
          ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).inv).map
            ((MonoidalClosed.pre d).app
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
                (structureSheafCommRing Y.X.toSchPseudofunctor))))) ≫ e₁.hom := by
        simp [hδ, Category.assoc]
    _ = ((SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).mapIso α₀ ≪≫
          e₀).hom ≫ (MonoidalClosed.pre d).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Y.X.toSchPseudofunctor))) := by
        rw [← hpre]
        simp [Category.assoc]

end HodgeAtoms.Stack
