module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.class_points
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class.factor
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.slice_base_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points_charts.atlas.class_criterion.point_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data.atlas_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv

/-!
# Point criterion for a realized cone embedding model from a chart class criterion
-/

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

section

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E

set_option quotPrecheck false in
local notation "dual(" h ", " E ")" => (SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
  ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op E))

variable {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B) (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B)
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (a : SmoothAtlas B.toSchPseudofunctor) (A : RelativeDmCotangentPresentation p)

set_option backward.isDefEq.respectTransparency false in
/-- Given a realized obstruction theory cone embedding, a global two-term presentation with a
termwise dual presentation, a flat section comparison, and a chart-level class criterion matching
Picard point classes with local solutions of the cone equation, there is a realized target model
and closed subcone whose membership criterion at points with dual section classes is given by the
cone point sieve being fppf covering. -/
theorem exists_model_pointCriterion_of_chart
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (φ : K ⟶ A.cotangentObject hX hB)
    (Rz : RealizesObstructionTheoryConeEmbedding.{0, 0} hB F hF hStk site p hX a A K φ)
    (hP : IsPicardStackOf dual(hX, K) Pic(hX, K))
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
    (b₀ : et(N₀) ≅ P.zero.dual) (b₁ : et(N₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map (stackFiniteLocallyFree_toEtaleMap δ) ≫
        b₁.hom = b₀.hom ≫ (MonoidalClosed.pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ)))
    (hchart : ∀
      (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
      (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
      (representativeMap : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, (A.cotangentObject hX hB)))
      (_ : IsChosenRepresentativeMap F hF hStk site hX _ Krep representativeMap)
      (normalComparison : chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
        (Pic(hX, (A.cotangentObject hX hB))).CoGrothendieck)
      (chart : RelativeConeEmbeddingChart p)
      (_ : RealizesConeChartPicardComparison hB F hF hStk site p hX a A chartModel chart Krep representativeMap normalComparison)
      (picardMap : Pic(hX, (A.cotangentObject hX hB)) ⟶ Pic(hX, K))
      (_ : IsDerivedDualPicardMap F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) K _ φ picardMap)
      (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
          N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
            (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
                ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
      (_ : IsFlatSectionComparison F hF hStk site hX c)
      {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
      (b₀ : et(N₀) ≅ P.zero.dual) (b₁ : et(N₁) ≅ P.neg.dual)
      (_ : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map (stackFiniteLocallyFree_toEtaleMap δ) ≫
          b₁.hom = b₀.hom ≫ (MonoidalClosed.pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ)))
      {n : ℕ} (w : letI := chart.isClosedImmersion; Fin n → Γ(chart.i.conormal.obj, ⊤))
      (s : Fin n → N₁.carrier.val.obj (op chart.point))
      (_ : IsConormalFrame hX hB A P.differential (P.iso.hom ≫ φ) N₁ b₁ chart w s)
      (iCone : letI := chart.isClosedImmersion
        Over.mk chart.i.normalConeToBase ⟶ ((relativeSpecSymmetricAlgebraAddGrp chart.U).obj
          (op (⟨(Scheme.Hom.conormal chart.i).obj, chartModel.conormalQC chart⟩ : QuasicoherentSheaf chart.U))).X)
      (_ : letI := chart.isClosedImmersion
        ∀ (T : Over chart.U) (z : T ⟶ Over.mk chart.i.normalConeToBase),
          let z' : T ⟶ (MorphismProperty.Over.forget _ _ chart.U).obj chart.i.normalConeOver := z
          relativeSpecSymmetricAlgebraPullbackHomEquiv _ T (z ≫ iCone) =
            ((Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv
              (Scheme.Hom.conormal chart.i).obj (𝟙_ T.left.Modules)).symm
                (relativeSpecSymmetricAlgebraHomAddEquiv chart.i.conormal T
                  (z' ≫ (MorphismProperty.Over.forget _ _ chart.U).map chart.i.normalConeToNormalSheafOver)))
      {T' : Scheme.{0}} (u : T' ⟶ chart.U)
      (ν : letI := chart.isClosedImmersion; Over.mk u ⟶ Over.mk chart.i.normalConeToBase)
      (hP : IsPicardStackOf dual(hX, K) Pic(hX, K))
      (O : (Pic(hX, K)).CoGrothendieck)
      (_ : letI := chart.isClosedImmersion
        O = (Pseudofunctor.CoGrothendieck.map picardMap).obj (normalComparison.obj ⟨T',
          ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection chart.toSource).app ⟨op T'⟩).toFunctor.obj
            (((chartModel.equivariant chart).φ.app ⟨op T'⟩).toFunctor.obj
              (((chartModel.atlas chart).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (ν.left ≫ iCone.left)))))⟩)),
      letI := chart.isClosedImmersion
      ∃ κ : O.base ≅ (bC).obj (chart.pointAt u), ∀ (m : N₁.carrier.val.obj (op (chart.pointAt u)))
        (cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, K)).obj.obj (op O.base))
        (_ : IsDualSectionClass F hF hStk site hX P O.base cl (flatDualSection F hF hStk site hX c b₁ m κ.hom))
        (v : N₁.carrier.val.obj (op (chart.pointAt u)))
        (_ : v = -(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
                    (Xₛ).isGroupoid)).obj.obj (op (chart.pointAt u)) from normalConeSectionValue chart.i (Over.mk u) ν (w k)) •
                  (show N₁.carrier.val.obj (op (chart.pointAt u)) from N₁.carrier.val.map (chart.pointAtHom u).op (s k))) - m),
        picardPointClass dual(hX, K) hP O = cl ↔
          ∃ R ∈ Scheme.fppfTopology T', ∀ ⦃T'' : Scheme.{0}⦄ (f : T'' ⟶ T'), R f →
            ∃ a : N₀.carrier.val.obj (op (restrictPoint (chart.pointAt u) f)),
              δ.val.app (op (restrictPoint (chart.pointAt u) f)) a =
                N₁.carrier.val.map (restrictPointMap (chart.pointAt u) f).op v) :
    ∃ (Ecal : StackInGroupoids.{0}) (image : PresentationCompatibleClosedSubconeStack (StackOver.ofSlice F hF hStk) Ecal)
      (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ (Pic(hX, K)).CoGrothendieck),
      Nonempty (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget (Pic(hX, K)) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map image.p ⋙ sliceExtensionTotalComparison F) ∧
      (∀ extra' : (Ecal : StackInGroupoids.{0}) →
          PresentationCompatibleClosedSubconeStack (StackOver.ofSlice F hF hStk) Ecal →
          (Ecal.toSchPseudofunctor.CoGrothendieck ≌ (Pic(hX, K)).CoGrothendieck) → Prop,
        extra' Ecal image model → RealizesObstructionTheoryConeEmbedding.{0, 0} hB F hF hStk site p hX a A K φ extra') ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX hB A P.differential (P.iso.hom ≫ φ) N₁ b₁ c w s)
        (_ : ∀ x : (Xₛ).toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (hModel : model.functor ⋙ Pseudofunctor.CoGrothendieck.forget (Pic(hX, K)) ≅
          Pseudofunctor.CoGrothendieck.map image.p ⋙ bC)
        (z : Ecal.toSchPseudofunctor.CoGrothendieck) (x : (Xₛ).toSchPseudofunctor.CoGrothendieck)
        (θ : (Pseudofunctor.CoGrothendieck.map image.p).obj z ≅ x) (m : N₁.carrier.val.obj (op x))
        (_ : IsDualSectionClass F hF hStk site hX P (model.functor.obj z).base
          (picardPointClass dual(hX, K) hP (model.functor.obj z))
            (flatDualSection F hF hStk site hX c b₁ m (hModel.hom.app z ≫ (bC).map θ.hom))),
        image.subcone.objects.prop ⟨op z.base⟩ z.fiber ↔ conePointSieve δ Good x m ∈ Scheme.fppfTopology x.base := by
  let : ∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have : (bC).IsEquivalence := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  obtain ⟨chartModel, incl, Krep, repMap, C, πC, ι, actC, nC, Ecal, image, model, picardMap, d, e, hrepr, hdesc, hcharts,
    ⟨hm⟩, hpic, ⟨sq⟩, hover, hcomm, hR⟩ := exists_realizedConeEmbedding_points_data F hF hStk site hB p hX a A φ Rz
  refine ⟨Ecal, image, model, ⟨hm⟩, hR, ?_⟩
  intro Good hG hcof hModel z x θ m hcl
  have : IsIso θ.hom.base := inferInstanceAs (IsIso ((Pseudofunctor.CoGrothendieck.forget _).map θ.hom))
  rw [flatDualSection_comp_map] at hcl
  refine Iff.trans ?_ ((Scheme.fppfTopology.pullback_mem_iff_of_isIso (i := θ.hom.base)).trans Iff.rfl)
  rw [← conePointSieve_pullback]
  generalize N₁.carrier.val.map θ.hom.op m = m₀ at hcl ⊢
  clear m
  choose iCone _ hiCone hcone using fun c : RelativeConeEmbeddingChart p => incl.exists_atlas_mem_iff c
  obtain ⟨hbM⟩ := exists_slice_base_iso F image.p model.functor hm
  have hcrit := hdesc.prop_iff_exists_conePoint_pointClass ⟨Ecal, image.p.vcomp (StackOver.ofSlice F hF hStk).toBase⟩ image.subcone d e
    hcomm image.p hover iCone hcone (fun c => ∃ n w s, Good c n w s) site rfl dual(hX, K) hP model.functor hbM
    (fun c T t => (Pseudofunctor.CoGrothendieck.map picardMap).obj (nC.obj ⟨T,
      ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection c.toSource).app ⟨op T⟩).toFunctor.obj
        (((chartModel.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
          (((chartModel.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t))))⟩))
    (fun c T t => ⟨sq.symm.app ⟨T,
      ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection c.toSource).app ⟨op T⟩).toFunctor.obj
        (((chartModel.equivariant c).φ.app ⟨op T⟩).toFunctor.obj
          (((chartModel.atlas c).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t))))⟩⟩) z.fiber ?_
  · refine hcrit.trans ⟨fun ⟨R, hR, H⟩ => ?_, fun h => ⟨_, h, fun T' f hf => ?_⟩⟩
    · refine Scheme.fppfTopology.transitive hR _ fun T' f hf => ?_
      obtain ⟨c', ⟨n, w, s, hgood⟩, ν, ρ, hρ⟩ := H f hf
      let := c'.isClosedImmersion
      obtain ⟨κ, hκ⟩ := hchart chartModel Krep repMap hrepr nC c' (hcharts c')
        picardMap hpic c hc δ b₀ b₁ hb w s (hG _ _ _ _ hgood) (iCone c') (hiCone c') (ν ≫ c'.i.normalConeToBase)
        (Over.homMk ν rfl) hP _ rfl
      refine conePointSieve_pullback_mem_of_class _ image.p (bC) (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget _)
        hModel z (picardPointClass dual(hX, K) hP (model.functor.obj z)) m₀ f
        hgood _ (Over.homMk ν rfl) _ κ (fun ξ ζ hξ => hκ _ _ (hcl.of_factor F hF hStk site hX ξ κ.hom ζ hξ) _ rfl) ρ
        (hρ.trans (congrArg _ (picardPointClass_of_hom dual(hX, K) hP
          (model.functor.map (restrictPointMap z f)))))
    · obtain ⟨c', n, w, s, hgood, u, ν, H⟩ := exists_class_of_conePointSieve
        ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, K)).obj image.p (bC)
        (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget _) hModel z
        (picardPointClass dual(hX, K) hP (model.functor.obj z)) m₀ f hf
      let := c'.isClosedImmersion
      obtain ⟨κ, hκ⟩ := hchart chartModel Krep repMap hrepr nC c' (hcharts c')
        picardMap hpic c hc δ b₀ b₁ hb w s (hG _ _ _ _ hgood) (iCone c') (hiCone c') u ν hP _ rfl
      obtain ⟨ρ, hρ⟩ := H _ κ (fun ξ ζ hξ => hκ _ _ (hcl.of_factor F hF hStk site hX ξ κ.hom ζ hξ) _ rfl)
      exact ⟨c', ⟨n, w, s, hgood⟩, ν.left, ρ, hρ.trans (congrArg _ (picardPointClass_of_hom dual(hX, K) hP
          (model.functor.map (restrictPointMap z f))).symm)⟩
  · obtain ⟨R, hR, H⟩ := hcof ((Pseudofunctor.CoGrothendieck.map image.p).obj z)
    refine ⟨R, hR, fun T' f hf => ?_⟩
    obtain ⟨c', n, w, s, hgood, ⟨φ'⟩⟩ := H f hf
    obtain ⟨σ, -, hσ⟩ := c'.exists_pointAt_iso φ'
    obtain ⟨j, -, hj⟩ := exists_restrictPoint_iso ((Pseudofunctor.CoGrothendieck.map image.p).map (restrictPointMap z f))
    refine ⟨c', ⟨n, w, s, hgood⟩, c'.pointBase φ', ?_⟩
    obtain ⟨i⟩ := nonempty_fiber_iso_of_base_eq_id (σ ≪≫ j).hom
      ((congrArg₂ (· ≫ ·) hσ hj).trans (Category.comp_id _))
    exact ⟨i.symm⟩

end

end HodgeAtoms.Stack
