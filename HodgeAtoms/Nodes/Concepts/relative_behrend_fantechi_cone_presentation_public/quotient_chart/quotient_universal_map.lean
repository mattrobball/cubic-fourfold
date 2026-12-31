module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.chart_terminal
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.section_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.terminal_transfer

/-! # The universal map to a point of the quotient, for a quotient part -/

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The map from the total stack of the degree-one module to the total category of its sections is
an equivalence. -/
theorem quotientPart_chartSections_isEquivalence {S : Scheme.{0}} {X : StackOver S}
    {hX : IsDeligneMumford X.X} {r₁ : ℕ}
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier}
    {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁}
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁) :
    Q.quotientChartSections.IsEquivalence :=
  isEquivalence_of_represents_sections
    ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj M₁.carrier)
    (Pseudofunctor.CoGrothendieck.map V₁.proj)
    (M₁.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat)
    (congrArg (· ⋙ CategoryTheory.forget AddCommGrpCat)
      (by rw [← bundleSectionSheaf_obj, bundleSectionSheaf_def]))
    V₁.universal V₁.represents Q.quotientChartSections Q.quotientSectionProjection
    Q.quotientUniversalSection

/-- Let `q` be the map from the total stack `V₁` to the quotient `[A₁/A₀]`, let `σ` be a point of
`V₁` over `U` and let `(g', a')` be the universal pair of a map to the image of `σ` in `X` and a
section of `A₀`. Then there is a map from a point of `V₁` to `σ` in the quotient, over `g'` up to
an isomorphism of schemes, through which every such map factors by a unique map in `V₁`. -/
theorem quotientPart_exists_universal_map {S : Scheme.{0}} {X : StackOver S}
    {hX : IsDeligneMumford X.X} {r₁ : ℕ}
    {M₀ M₁ : StackFiniteLocallyFreeModule X.X} {δ : M₀.carrier ⟶ M₁.carrier}
    {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁}
    (Q : BehrendFantechiQuotientPart X hX M₀ M₁ δ V₁)
    (qMap : StackInGroupoids.Hom V₁.total Q.ambient.X)
    (hq : qMap = (Q.bundleEq ▸ Q.quotient).left)
    (σ : V₁.total.toSchPseudofunctor.CoGrothendieck)
    (x' : X.X.toSchPseudofunctor.CoGrothendieck)
    (g' : x' ⟶ (Pseudofunctor.CoGrothendieck.map V₁.proj).obj σ)
    (a' : ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
        M₀.carrier).obj.obj (op x'))
    (huniv : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck)
      (g : x ⟶ (Pseudofunctor.CoGrothendieck.map V₁.proj).obj σ)
      (a : ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
          M₀.carrier).obj.obj (op x)),
      ∃! n : x ⟶ x', n ≫ g' = g ∧ ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))).obj
          M₀.carrier).obj.map n.op a' = a) :
    ∃ (y : V₁.total.toSchPseudofunctor.CoGrothendieck)
      (r : (Pseudofunctor.CoGrothendieck.map qMap).obj y ⟶
        (Pseudofunctor.CoGrothendieck.map qMap).obj σ)
      (i : y.base ≅ x'.base), r.base = i.hom ≫ g'.base ∧
      ∀ (v : V₁.total.toSchPseudofunctor.CoGrothendieck)
        (p : (Pseudofunctor.CoGrothendieck.map qMap).obj v ⟶
          (Pseudofunctor.CoGrothendieck.map qMap).obj σ),
        ∃! n : v ⟶ y, (Pseudofunctor.CoGrothendieck.map qMap).map n ≫ r = p := by
  have hS := quotientPart_chartSections_isEquivalence Q
  have hbase (y) : (Q.quotientChartSections.obj y).base =
      (Pseudofunctor.CoGrothendieck.map V₁.proj).obj y :=
    Functor.congr_obj Q.quotientSectionProjection y
  let FX := Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor
  obtain ⟨e, he⟩ : ∃ e : Pseudofunctor.CoGrothendieck.map qMap ⋙ Q.quotientChartEquiv.functor ≅
      Q.quotientChartSections ⋙ Pseudofunctor.CoGrothendieck.map Q.quotientChartMap,
      ∀ z, FX.map ((Pseudofunctor.CoGrothendieck.forget _).map (e.hom.app z)) ≫
          FX.map (eqToHom (hbase z)) =
        FX.map (Q.quotientHeQ.hom.app ((Pseudofunctor.CoGrothendieck.map qMap).obj z)) := by
    subst hq
    refine ⟨Q.quotientCommutation, fun z => ?_⟩
    have h := congrArg (fun k => FX.map k) (Q.quotientCommutationLaw z)
    refine (FX.map_comp _ _).symm.trans (h.trans ((FX.map_comp _ _).trans ?_))
    exact Category.comp_id _
  obtain ⟨s', p', hp', hterm⟩ := exists_chart_terminal _ _ _ _ Q.quotientChartMap
    ⟨Q.quotientTrivialization, Q.quotientRestriction⟩ (Q.quotientChartSections.obj σ) x'
    (g' ≫ eqToHom (hbase σ).symm) a' (fun x g a => by
      obtain ⟨n, ⟨hn, hna⟩, hu⟩ := huniv x (g ≫ eqToHom (hbase σ)) a
      refine ⟨n, ⟨?_, hna⟩, fun m hm => hu m ⟨?_, hm.2⟩⟩
      · rw [← Category.assoc, hn]
        simp
      · rw [← hm.1]
        simp)
  obtain ⟨y, i, r, hr, hu⟩ := exists_universal_map_of_equivalences _ _
    Q.quotientChartSections Q.quotientChartEquiv.functor e σ _ p' hterm
  let ιy := FX.mapIso (eqToIso (hbase y))
  let ιi := FX.mapIso ((Pseudofunctor.CoGrothendieck.forget _).mapIso i)
  refine ⟨y, r, ιy.symm ≪≫ ιi, ?_, hu⟩
  have hnat : FX.map ((Pseudofunctor.CoGrothendieck.forget _).map (Q.quotientChartEquiv.functor.map r)) ≫
      FX.map (Q.quotientHeQ.hom.app ((Pseudofunctor.CoGrothendieck.map qMap).obj σ)) =
      FX.map (Q.quotientHeQ.hom.app ((Pseudofunctor.CoGrothendieck.map qMap).obj y)) ≫ r.base :=
    (FX.map_comp _ _).symm.trans ((congrArg (fun k => FX.map k)
      (Q.quotientHeQ.hom.naturality r)).trans (FX.map_comp _ _))
  have hr' : FX.map ((Pseudofunctor.CoGrothendieck.forget _).map (Q.quotientChartEquiv.functor.map r)) ≫
      FX.map ((Pseudofunctor.CoGrothendieck.forget _).map (e.hom.app σ)) =
      FX.map ((Pseudofunctor.CoGrothendieck.forget _).map (e.hom.app y)) ≫ ιi.hom ≫ g'.base ≫
        FX.map (eqToHom (hbase σ).symm) := by
    have h := congrArg (fun k => FX.map ((Pseudofunctor.CoGrothendieck.forget _).map k)) hr
    have hpb : FX.map p'.base = g'.base ≫ FX.map (eqToHom (hbase σ).symm) :=
      (congrArg (fun k => FX.map k) hp').trans (FX.map_comp _ _)
    rw [← hpb]
    exact h
  have hσ : FX.map (eqToHom (hbase σ).symm) ≫ FX.map (eqToHom (hbase σ)) = 𝟙 _ := by
    rw [← FX.map_comp, eqToHom_trans, eqToHom_refl, FX.map_id]
  have : IsIso (FX.map (Q.quotientHeQ.hom.app ((Pseudofunctor.CoGrothendieck.map qMap).obj y))) :=
    inferInstance
  rw [← cancel_epi (FX.map (Q.quotientHeQ.hom.app
    ((Pseudofunctor.CoGrothendieck.map qMap).obj y))), ← hnat, ← he σ, ← he y]
  have h1 := congrArg (· ≫ FX.map (eqToHom (hbase σ))) hr'
  simp only [Category.assoc] at h1
  have hy : FX.map (eqToHom (hbase y)) ≫ ιy.inv = 𝟙 _ := ιy.hom_inv_id
  rw [h1, hσ]
  erw [Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hy]

end HodgeAtoms.Stack
