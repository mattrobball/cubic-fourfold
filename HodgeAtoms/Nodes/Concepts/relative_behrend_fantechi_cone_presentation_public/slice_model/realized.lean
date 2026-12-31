module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childB_realizedCone
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.obstruction
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.gradingHypotheses
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.bigFlatSite
import HodgeAtoms.Nodes.def.stack_layer.stack_over.slice_property.of_slice_equivalence
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.def.chow.represented_slice_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.realizes_obstruction_theory_cone_embedding_of_perfect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeQuasicoherentSubobjects
import StacksFrontier.Homology.Injectives.DerivedCategory.Existence

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- The realized cone, computed on a given slice model of `X`: apply the cone embedding
theorem to the pulled-back obstruction arrow and transport it to the ambient quotient
stack of the quotient part. -/
theorem realizedCone_of_sliceModel {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (h : E.ConeHypotheses hX hB p r₁ r₀)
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
    (g : StackOver.Hom (StackOver.ofSlice F hF hStk) X)
    (hg : g.left.IsFiberwiseEquiv) :
    ∃ (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
      (_hp : cone.p = Q.ambientProj),
      BfConeRealizesObstructionArrow.{0, 0} hX.1 hB.1 p E cone V₁
        (Q.bundleEq ▸ Q.quotient).left := by
  have : ∀ a, (g.left.app a).toFunctor.IsEquivalence :=
    fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff g.left).mp hg a.as.unop
  let e : Bicategory.Equivalence (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
      X.X.toSchPseudofunctor := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence g.left
  have he : e.hom = g.left := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom g.left
  have heFib : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := (StackOver.ofSlice F hF hStk).X) (Y := X.X) e.hom := by
    rw [he]
    exact hg
  have hgw : (Pseudofunctor.StrongTrans.vcomp g.left X.toBase) =
      (StackOver.ofSlice F hF hStk).toBase := Over.w g
  have overBase : e.inv ≫ (StackOver.ofSlice F hF hStk).toBase ≅ X.toBase :=
    eqToIso (show e.inv ≫ (StackOver.ofSlice F hF hStk).toBase = e.inv ≫ (e.hom ≫ X.toBase) by
        rw [he]
        exact congrArg (fun k => e.inv ≫ k) hgw.symm) ≪≫
      (α_ e.inv e.hom X.toBase).symm ≪≫
      Bicategory.whiskerRightIso e.counit X.toBase ≪≫
      Bicategory.leftUnitor (a := X.X.toSchPseudofunctor)
        (b := (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor) X.toBase
  have hM : DM (StackOver.ofSlice F hF hStk) := by
    have hinv : ∀ b : Scheme.{0}ᵒᵖ, (e.inv.app ⟨b⟩).toFunctor.IsEquivalence := fun b => by
      rw [show e.inv = (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence g.left).inv from rfl,
        Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      exact Functor.isEquivalence_inv _
    let g' : StackOver.Hom X (StackOver.ofSlice F hF hStk) :=
      StackOver.Hom.mk' e.inv (fun T x =>
        Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S)
          ((CategoryTheory.Cat.Hom.toNatIso
            (CategoryTheory.Pseudofunctor.StrongTrans.isoApp overBase
              (LocallyDiscrete.mk (op T)))).hom.app x))
    have h := isSeparatedDMFiniteType_of_isFiberwiseEquiv g'
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff g'.left).mpr (fun T => hinv (op T))) hX
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hw : (Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.StrongTrans.vcomp e.hom p.left)
      B.toBase) = (StackOver.ofSlice F hF hStk).toBase := by
    rw [he]
    exact Over.w (g ≫ p)
  obtain ⟨⟨site, hAb⟩⟩ := exists_stackBigFlatSite_and_hasDerivedCategory hF
  obtain ⟨⟨hC, hSh, hW⟩⟩ := stackBigFlatSite_instances hF site
  have := hC
  have := hSh
  have := hW
  letI := hAb
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))) := by
    have : IsGrothendieckAbelian.{1} (SheafOfModules.{1} (ringCatSheaf
        (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))) :=
      Stacks.SheafOfModules.isGrothendieckAbelian_of_essentiallySmall _
    exact Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{1} _
  obtain ⟨a⟩ := hB.1.nonempty_smoothAtlas
  let A : RelativeDmCotangentPresentation
      (show StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B.X from e.hom ≫ p.left) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hM.1 hB.1 a
  obtain ⟨hbase, finiteX⟩ := sliceModel_baseChange (M := StackOver.ofSlice F hF hStk)
    (e.hom ≫ p.left) hw hM.1 hM.2.2 hB.1
  have joint := dmToArtin_relativeConeEmbeddingCharts (X := (StackOver.ofSlice F hF hStk).X)
    hM.1 hB.1 (e.hom ≫ p.left) (fun T t => (hbase T t).2)
  obtain ⟨h0, hm1, hperf⟩ :=
    sliceModel_pulledObstructionArrow hX hB p E h.ranks hM e heFib hw A
  have R := realizesObstructionTheoryConeEmbedding_of_perfect.{0, 0} (Base := S) B hB.1
    hB.2.1 (smoothAlgebraicStackOfDimension_isLocallyOfFiniteTypeStack hB) F hF hStk site
    (e.hom ≫ p.left) (eqToIso hw) hbase finiteX joint hM.1 a A
    _ hperf _ h0 hm1
  obtain ⟨P, cone, hp, hchart⟩ := realizedCone_of_quotientPart hX hB.1 p E M₁ M₀ δ
    dualIso₀ dualIso₁ dualIsoEq V₁ Q hQeq site e overBase hM a A _ R
  exact ⟨cone, hp, bfConeRealizesObstructionArrow_of_sliceModel hX.1 hB.1 p E cone V₁
    (Q.bundleEq ▸ Q.quotient).left site e overBase hM a A P hchart⟩

/-- A realized cone exists over the ambient quotient stack of a quotient part: a
presentation-compatible closed subcone over the ambient projection realizing the dual of
the full obstruction arrow along the quotient map of the bundle. -/
theorem realizedCone_of_slicePresentation {X B : StackOver S} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (h : E.ConeHypotheses hX hB p r₁ r₀)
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
    (hQeq : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase) :
    ∃ (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
      (_hp : cone.p = Q.ambientProj),
      BfConeRealizesObstructionArrow.{0, 0} hX.1 hB.1 p E cone V₁
        (Q.bundleEq ▸ Q.quotient).left := by
  obtain ⟨g, hg⟩ := StackOver.ofSlice_sliceProperty_equiv X
  exact realizedCone_of_sliceModel hX hB p E h M₁ M₀ δ dualIso₀ dualIso₁ dualIsoEq V₁ Q hQeq
    g hg

end HodgeAtoms.Stack
