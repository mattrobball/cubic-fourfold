module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding.model.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.presentation
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_sections
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.realized_chart
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.cone_transport

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u₁ u₂

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- Transport of a marked intrinsic cone embedding to the ambient quotient stack of a
quotient part. On a slice model of `X` carrying a cone embedding for an arrow out of the
pulled-back resolution, the pulled-back resolution has a global two-term presentation and
the ambient quotient stack carries a graded closed subcone for which the marked quotient
chart condition holds. -/
@[blueprint "bf_realized_cone"]
theorem realizedCone_of_quotientPart {X B : StackOver S}
    (hX : DM X) (hB : IsAlgebraicStack B.X) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB) {r₁ : ℕ}
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ (E.resolution.X 0).dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ (E.resolution.X (-1)).dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre (E.resolution.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (hQeq : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase)
    {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
    {hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)}
    {hStk : F.IsStack (Scheme.fppfTopology.over S)}
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
      AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site)))]
    [HasDerivedCategory.{1} (Sheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
      site.siteTopology) AddCommGrpCat.{1})]
    (e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      X.X.toSchPseudofunctor)
    (overBase : e.inv ≫ (StackOver.ofSlice F hF hStk).toBase ≅ X.toBase)
    (hM : DM (StackOver.ofSlice F hF hStk))
    (a : SmoothAtlas B.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation
      (show StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B.X from e.hom ≫ p.left))
    (φ : (dmStackDerivedPullback e.hom hX.1 hM.1).obj (DerivedCategory.Q.obj E.resolution) ⟶
      A.cotangentObject hM.1 hB)
    (R : RealizesObstructionTheoryConeEmbedding.{u₁, u₂} hB F hF hStk site (e.hom ≫ p.left)
      hM.1 a A
      ((dmStackDerivedPullback e.hom hX.1 hM.1).obj (DerivedCategory.Q.obj E.resolution)) φ) :
    ∃ (P : GlobalTwoTermPresentation (StackOver.ofSlice F hF hStk).X hM.1
        ((dmStackDerivedPullback e.hom hX.1 hM.1).obj (DerivedCategory.Q.obj E.resolution)))
      (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
      (_hp : cone.p = Q.ambientProj),
      BfConeQuotientChartOnSlice.{u₁, u₂} (X := X) (B := B) (F := F) (hF := hF) (hStk := hStk)
        site hX.1 hB hM e.inv overBase (e.hom ≫ p.left) a A
        ((dmStackDerivedPullback e.hom hX.1 hM.1).obj (DerivedCategory.Q.obj E.resolution)) φ
        P cone V₁ ((Q.bundleEq ▸ Q.quotient).left) := by
  obtain ⟨qMap, hq⟩ : ∃ q : StackInGroupoids.Hom V₁.total Q.ambient.X,
      q = (Q.bundleEq ▸ Q.quotient).left := ⟨_, rfl⟩
  rw [← hq]
  obtain ⟨P, n, z, hP⟩ := exists_pulledBackPresentation E hM.1 e.hom
  obtain ⟨b₀, b₁, -, -, hb⟩ := exists_dualTerm_isos E hM.1 e.hom δ dualIso₀ dualIso₁ dualIsoEq P n z hP
  obtain ⟨Ecal, image, model, -, ⟨hModel⟩, -, hR⟩ := R.exists_model
  have hv := isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos
    F hF hStk site hM.1
  obtain ⟨c₀, c₁, hd, hlinear⟩ := exists_dualSections F hF hStk site hM.1 _ hv e δ _ b₀ b₁ hb
  obtain ⟨w, cell, _, rfl, hOver, hchart⟩ := exists_realized_chart.{0} site Q hM _ hv _ Ecal image
    model hModel P e qMap hq c₀ c₁ hd hlinear
  obtain ⟨cone, hp, hcone⟩ := exists_subcone_of_equivalence hX.1 e overBase image Q.ambientProj w
    cell V₁.proj qMap
    (IsConePresentationChart site hM (bigFlatToSmallEtaleRingedTopos F hF hStk site hM.1) _ Ecal
      image model P (Y := X.X) (hY := hX.1) e.inv (r := r₁) (module := M₁) V₁) ⟨hOver, hchart⟩
  exact ⟨P, cone, hp, bfConeQuotientChartOnSlice_ofRealizesConeEmbedding site hX.1 hB hM e.inv
    overBase _ a A _ φ P cone V₁ _ (hR _ hcone)⟩

end HodgeAtoms.Stack
