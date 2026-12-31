module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map

import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_transport
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_flat_assembly
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.common_refinement
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.closed_substack_eq_of_pointwise
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.flat_chart
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.pullback_bundle
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_section_epi
import HodgeAtoms.Nodes.def.chow.virtual_localization.localized_top_chern_cap_biprod
import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.split_modules
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory CategoryTheory.uliftCategory
  MarkedConeSlice.hFl MarkedConeSlice.hAb

set_option quotPrecheck false
local notation "sl(" Z ")" => StackOver.ofSlice (MarkedConeSlice.F Z) (MarkedConeSlice.hF Z)
  (MarkedConeSlice.hStk Z)
local notation "ringF(" Z ")" => @StackBigFlatSite.structureSheafAsSmall.{0,1,1} _ (MarkedConeSlice.F Z) (fun T => (MarkedConeSlice.hF Z) (op T)) (MarkedConeSlice.site Z)
local notation "mods(" Z ")" => SheafOfModules.{1} (ringCatSheaf ringF(Z))
local notation "pt(" Z ")" => Pseudofunctor.CoGrothendieck.map (MarkedConeSlice.e Z).inv ⋙
  sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck)
local notation "topos(" Z ")" => bigFlatToSmallEtaleRingedTopos (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
local notation "ob(" Z "," h "," E ")" => (dmStackDerivedPullback (MarkedConeSlice.e Z).hom
  (h).1 (MarkedConeSlice.hM Z).1).obj
  (DerivedCategory.Q.obj (RelativePerfectObstructionTheory.resolution E))
local notation "dualF(" Z "," h "," E ")" => (DmStackDualComplex (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z) (MarkedConeSlice.site Z) (MarkedConeSlice.hM Z).1
  topos(Z) (HodgeAtoms.derivedSheafMonoidalClosedData ringF(Z))).obj (op ob(Z,h,E))
local notation "hOne(" Z ")" => DerivedCategory.homologyFunctor (mods(Z)) 1

set_option quotPrecheck false in
local notation "Cell(" A ", " B "; " f ", " g ")" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) f g

set_option backward.isDefEq.respectTransparency false in
theorem behrendFantechiVirtualClass_of_markedTransport {k : Type} [Field k]
    {X B S : StackOver (Spec (CommRingCat.of k))} {b d : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hS : SmoothAlgebraicStackOfDimension S d) (q : StackOver.Hom X S)
    (F : RelativePerfectObstructionTheory q.left hX.1 hS.1)
    {r₁ r₀ s₁ s₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (H : BehrendFantechiConeWitness hX hS q F s₁ s₀)
    (v : ℤ) (hv : b + (r₀ : ℤ) - r₁ = v) (hw : d + (s₀ : ℤ) - s₁ = v)
    (transport : ∀ (Z W : MarkedConeSlice X) (P Q),
      IsMarkedImage hX hB p E Z P → IsMarkedImage hX hS q F W Q →
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      ∃ (i : L.mapDerivedCategory.obj dualF(Z,hX,E) ≅ dualF(W,hX,E))
        (q : dualF(W,hX,E) ⟶ dualF(W,hX,F)),
        Epi ((hOne(W)).map q) ∧
        ∃ R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
            ((hOne(W)).obj dualF(W,hX,F)).val.obj (op ((pt(W)).obj x)) → Prop,
          (∀ (d : MarkedDoubleChart Z G.M₁ r₀ dualF(Z,hX,E)) x s,
            let m := markedClassOfSection d x s
            P x m ↔ R x (((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app dualF(Z,hX,E) ≫
              (hOne(W)).map i.hom ≫ (hOne(W)).map q).val.app (op ((pt(W)).obj x))
              ((t ((hOne(Z)).obj dualF(Z,hX,E))).hom.app (op x) m))) ∧
          ∀ (d : MarkedDoubleChart W H.M₁ s₀ dualF(W,hX,F)) x s,
            Q x (markedClassOfSection d x s) ↔ R x (markedClassOfSection d x s)) :
    rationalChowReindex (X := X.X) hv (behrendFantechiVirtualClass hX hB p E G) =
      rationalChowReindex (X := X.X) hw (behrendFantechiVirtualClass hX hS q F H) := by
  obtain ⟨N, π, ρ, hn, hπ, hρ, test⟩ :=
    exists_markedConeSectionEpiExtension hX hB p E hS q F G H transport
  -- Stabilize both projections by the second target bundle. Its rank
  -- gives room for the second kernel even when the base dimension drops.
  let A := stackFiniteLocallyFree_biprod N H.M₁
  let a : A.carrier ⟶ N.carrier := stackFiniteLocallyFree_biprod_fst N H.M₁
  obtain ⟨_, l, _, hl, _⟩ := stackFiniteLocallyFree_biprod_splitting (M := N) (N := H.M₁)
  have ha : Epi (stackFiniteLocallyFree_toEtaleMap a) := by
    have eq : stackFiniteLocallyFree_toEtaleMap l ≫ stackFiniteLocallyFree_toEtaleMap a = 𝟙 _ := by
      rw [← stackFiniteLocallyFree_toEtaleMap_comp]
      exact (congrArg (fun f : N.carrier ⟶ N.carrier => stackFiniteLocallyFree_toEtaleMap f) hl).trans
        (stackFiniteLocallyFree_toEtaleMap_id N)
    exact epi_of_epi_fac eq
  have : Epi (stackFiniteLocallyFree_toEtaleMap (a ≫ π)) := by
    rw [stackFiniteLocallyFree_toEtaleMap_comp]
    infer_instance
  have : Epi (stackFiniteLocallyFree_toEtaleMap (a ≫ ρ)) := by
    rw [stackFiniteLocallyFree_toEtaleMap_comp]
    infer_instance
  have rank := stackFiniteLocallyFree_biprod_rank N H.M₁ (r₁ + s₀) s₁ hn H.V₁.rank_eq
  obtain ⟨V, -⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec X.X hX.1 (r₁ + s₀ + s₁) A rank
  obtain ⟨g₀, g, hg, pg, sg, fg, dg, cg⟩ := bfCommonFlatChartOf hX hB p G V (a ≫ π)
    (s₀ + s₁) (fun x t => (rank x t).trans (by omega))
  obtain ⟨h₀, h, hh, ph, sh, fh, dh, ch⟩ := bfCommonFlatChartOf hX hS q H V (a ≫ ρ)
    (r₁ + s₀) (fun x t => (rank x t).trans (by omega))
  obtain ⟨fv, dv⟩ := bundleProjection_flatPureRelativeDimension_overBase X hX (r₁ + s₀ + s₁) A V
  have hU := bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX (r₁ + s₀ + s₁) A V
  obtain ⟨cg⟩ := cg
  obtain ⟨ch⟩ := ch
  have heq : (G.presentation.cone.subcone.inverseImage G.presentation.quotient.left).inverseImage g.left =
      (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left).inverseImage h.left := by
    apply closedSubstack_eq_of_pointwise
    intro T z
    let y : V.total.toSchPseudofunctor.CoGrothendieck := ⟨Opposite.unop T.as, z⟩
    exact test _ g₀ h₀ g h hg hh y _ (a.val.app _ (V.universal.1 (Opposite.op y))) (sg y) (sh y)
  let U : StackOver (Spec (CommRingCat.of k)) := ⟨V.total, V.proj.vcomp X.toBase⟩
  have move {Y Y' : StackOver (Spec (CommRingCat.of k))} (e : Y = Y')
      (a : StackOver.Hom U Y) (r : StackOver.Hom Y X) (r' : StackOver.Hom Y' X)
      (er : e ▸ r = r') (C : ClosedSubstack Y.X) (m : ℕ)
      (fa : IsFlatMorphismDMStacks a.left) (da : IsPureRelativeDimensionDMStacks a.left m)
      (ca : Cell(U.X, X.X; a.left.vcomp r.left, V.proj)) :
      ∃ a' : StackOver.Hom U Y', IsFlatMorphismDMStacks a'.left ∧
        IsPureRelativeDimensionDMStacks a'.left m ∧
        Nonempty Cell(U.X, X.X; a'.left.vcomp r'.left, V.proj) ∧
        (cast (congrArg (fun T : StackOver (Spec (CommRingCat.of k)) =>
          ClosedSubstack T.X) e) C).inverseImage a'.left = C.inverseImage a.left := by
    subst e
    subst r'
    exact ⟨a, fa, da, ⟨ca⟩, rfl⟩
  obtain ⟨a, fa, da, ⟨ca⟩, ea⟩ := move G.bundleEq g G.presentation.projection _ G.projectionEq
    (G.presentation.cone.subcone.inverseImage G.presentation.quotient.left) _ fg dg cg
  obtain ⟨a', fa', da', ⟨ca'⟩, ea'⟩ := move H.bundleEq h H.presentation.projection _ H.projectionEq
    (H.presentation.cone.subcone.inverseImage H.presentation.quotient.left) _ fh dh ch
  obtain ⟨flat, pure, hid⟩ := rationalChowFlatPullback_id X hX
  have hclass := behrendFantechiVirtualClass_common_refinement hX hX hX hB hS p q E F G H
    (𝟙 (StackOver.toOver X)) (𝟙 (StackOver.toOver X)) flat pure flat pure A V
    hU fv dv a a' (ca ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := V.total.toSchPseudofunctor) (b := X.X.toSchPseudofunctor) V.proj).symm)
    (ca' ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := V.total.toSchPseudofunctor) (b := X.X.toSchPseudofunctor) V.proj).symm) fa da fa' da' (by omega) (by omega)
    (ea.trans (heq.trans ea'.symm)) v (by omega) (by omega)
  rw [← hid _ (behrendFantechiVirtualClass hX hB p E G),
    ← hid _ (behrendFantechiVirtualClass hX hS q F H), rationalChowReindex_trans,
    rationalChowReindex_trans]
  exact hclass

set_option backward.isDefEq.respectTransparency false in
theorem behrendFantechiVirtualClass_of_markedClassTransport {k : Type} [Field k]
    {X B S : StackOver (Spec (CommRingCat.of k))} {b d : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hS : SmoothAlgebraicStackOfDimension S d) (q : StackOver.Hom X S)
    (F : RelativePerfectObstructionTheory q.left hX.1 hS.1)
    {r₁ r₀ s₁ s₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (H : BehrendFantechiConeWitness hX hS q F s₁ s₀)
    (hd : d ≤ b) (v : ℤ) (hv : b + (r₀ : ℤ) - r₁ = v) (hw : d + (s₀ : ℤ) - s₁ = v)
    (transport : ∀ (Z W : MarkedConeSlice X) (P Q),
      IsMarkedImage hX hB p E Z P → IsMarkedImage hX hS q F W Q →
    ∃ (L : mods(Z) ⥤ mods(W)) (_ : L.IsEquivalence) (_ : L.Additive)
      (t : ∀ M : mods(Z), (pt(Z)).op ⋙ M.val.presheaf ≅ (pt(W)).op ⋙ (L.obj M).val.presheaf),
      (∀ (M N : mods(Z)) (f : M ⟶ N) (x : X.X.toSchPseudofunctor.CoGrothendieck)
          (m : M.val.obj (op ((pt(Z)).obj x))),
        (L.map f).val.app (op ((pt(W)).obj x)) ((t M).hom.app (op x) m) =
          (t N).hom.app (op x) (f.val.app (op ((pt(Z)).obj x)) m)) ∧
      (∀ (N : StackFiniteLocallyFreeModule X.X) (M : mods(Z)) s,
        IsLinearFlatMarking Z.F Z.hF Z.hStk Z.site Z.e N M s →
          IsLinearFlatMarking W.F W.hF W.hStk W.site W.e N (L.obj M) (s ≪≫ t M)) ∧
      ∃ (i : L.mapDerivedCategory.obj dualF(Z,hX,E) ≅ dualF(W,hX,E))
        (q : dualF(W,hX,E) ⟶ dualF(W,hX,F)),
        Epi ((hOne(W)).map q) ∧
        ∃ R : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
            ((hOne(W)).obj dualF(W,hX,F)).val.obj (op ((pt(W)).obj x)) → Prop,
          (∀ (d : MarkedDoubleChart Z G.M₁ r₀ dualF(Z,hX,E)) x s,
            let m := markedClassOfSection d x s
            P x m ↔ R x (((L.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app dualF(Z,hX,E) ≫
              (hOne(W)).map i.hom ≫ (hOne(W)).map q).val.app (op ((pt(W)).obj x))
              ((t ((hOne(Z)).obj dualF(Z,hX,E))).hom.app (op x) m))) ∧
          ∀ (d : MarkedDoubleChart W H.M₁ s₀ dualF(W,hX,F)) x s,
            Q x (markedClassOfSection d x s) ↔ R x (markedClassOfSection d x s)) :
    rationalChowReindex (X := X.X) hv (behrendFantechiVirtualClass hX hB p E G) =
      rationalChowReindex (X := X.X) hw (behrendFantechiVirtualClass hX hS q F H) := by
  clear hd
  exact behrendFantechiVirtualClass_of_markedTransport hX hB p E hS q F G H v hv hw transport

end HodgeAtoms.Stack
