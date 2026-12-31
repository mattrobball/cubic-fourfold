module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image


import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_chart
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.presentation_bundle
import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice.api
import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.slice_base_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding.model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api.dmStackDualPicard_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.closed_substack_class.mem_of_class.derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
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

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
attribute [local instance] etaleSite_hasPullbacks
variable {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
  (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
  (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)

theorem markedCone_classCriterion {r₁ r₀ : ℕ} (G : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (Z : MarkedConeSlice X) (I : MarkedConeInput G Z) :
    ∃ (d : MarkedDoubleChart Z G.M₁ r₀ dualF(Z,hX,E))
      (P : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck,
        ((hOne(Z)).obj dualF(Z,hX,E)).val.obj (op ((pt(Z)).obj x)) → Prop),
      IsMarkedImage hX hB p E Z P ∧
      ∀ z : G.V₁.total.toSchPseudofunctor.CoGrothendieck,
        let x := (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj z
        (G.presentation.cone.subcone.inverseImage (G.bundleEq ▸ G.presentation.quotient).left).objects.prop
          ⟨op z.base⟩ z.fiber ↔ P x (markedClassOfSection d x (G.V₁.universal.1 (op z))) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
  let U : (mods(Z)) ⥤ Sheaf ((AsSmall.down : AsSmall.{1} Z.F.CoGrothendieck ⥤ _).inducedTopology Z.site.siteTopology) AddCommGrpCat.{1} := SheafOfModules.toSheaf (ringCatSheaf ringF(Z))
  let D := U.mapDerivedCategory.obj dualF(Z,hX,E)
  have hP : IsPicardStackOf D (dmStackDualPicard Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) ob(Z,hX,E)) :=
    isPicardStackOf_of_eq D (dmStackDualPicard_eq Z.F Z.hF Z.hStk Z.site Z.hM.1 topos(Z) ob(Z,hX,E))
  have r := bfConeQuotientChartOnSlice_toRealizesConeEmbedding (X := X) (B := B)
    (F := Z.F) (hF := Z.hF) (hStk := Z.hStk) Z.site hX.1 hB.1 Z.hM Z.e.inv Z.overBase
    (Z.e.hom ≫ p.left) I.a I.A _ _ I.P G.presentation.cone G.V₁ (G.bundleEq ▸ G.presentation.quotient).left I.chart
  obtain ⟨Ecal, image, model, -, ⟨hm⟩, extra, realize⟩ := r.exists_model
  obtain ⟨w, -, cell, inv, -, chart⟩ := HasGradedConeChartIdentification.unpack extra
  let q := (G.bundleEq ▸ G.presentation.quotient).left
  obtain ⟨i, s, hs, cls⟩ := markedChartClass hX hB p E G Z I image model (q ≫ w.hom) cell chart hP
  obtain ⟨N, rank, t, ht⟩ := markedPresentationBundle Z.F Z.hF Z.hStk Z.site hX hB p E G
    Z.hM.1 topos(Z)
    (isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos Z.F Z.hF Z.hStk Z.site Z.hM.1)
    Z.e I.P s hs
  let R := structureSheafCommRing (sl(Z)).X.toSchPseudofunctor
  let L := Sheaf.modulePullback R ringF(Z) topos(Z)
  let a := Arrow.mk (L.map ((MonoidalClosed.pre I.P.differential).app (SheafOfModules.unit (ringCatSheaf R))))
  obtain ⟨d, hd⟩ := markedDoubleChartOfArrow Z a i N G.M₁ rank t ht s hs
  let H := ((DerivedCategory.homologyFunctor _ 1).obj D).obj
  let P := fun (x : X.X.toSchPseudofunctor.CoGrothendieck)
      (m : ((hOne(Z)).obj dualF(Z,hX,E)).val.obj (op ((pt(Z)).obj x))) =>
    ∃ y : Ecal.toSchPseudofunctor.CoGrothendieck,
      image.subcone.objects.prop ⟨op y.base⟩ y.fiber ∧
      ∃ ρ : (model.functor.obj y).base ≅ (pt(Z)).obj x,
        picardPointClass D hP (model.functor.obj y) =
          H.map ρ.hom.op (((U.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app dualF(Z,hX,E)).hom.app
            (op ((pt(Z)).obj x)) m)
  refine ⟨d, P, ⟨I.a, I.A, ?_⟩, ?_⟩
  · apply realize
    exact ⟨hP, fun _ _ => Iff.rfl⟩
  intro z
  let x := (Pseudofunctor.CoGrothendieck.map G.V₁.proj).obj z
  let y := (Pseudofunctor.CoGrothendieck.map (q ≫ w.hom)).obj z
  obtain ⟨ρ, hr⟩ := cls z
  have mem : (G.presentation.cone.subcone.inverseImage q).objects.prop ⟨op z.base⟩ z.fiber ↔
      image.subcone.objects.prop ⟨op y.base⟩ y.fiber := by
    rw [← inv]
    exact (ClosedSubstack.mem_inverseImage_iff _ _ _ _).trans
      (ClosedSubstack.mem_inverseImage_iff _ _ _ _)
  refine mem.trans ?_
  refine (Iff.trans ?_ (iff_of_eq (congrArg (P x) (hd x (G.V₁.universal.1 (op z)))).symm))
  refine ⟨fun h => ⟨y, h, ρ, hr⟩, ?_⟩
  rintro ⟨b, hb, σ, hσ⟩
  obtain ⟨hbM⟩ := exists_slice_base_iso Z.F image.p model.functor hm
  refine ClosedSubstack.prop_of_derivedPicardStackClass_eq Z.site rfl image.subcone D
    ((isPicardStackOf_iff _ _).mp hP) model.functor hbM y b (ρ.hom ≫ σ.inv) ?_ hb
  refine ((picardPointClass_eq D hP (model.functor.obj y)).symm.trans hr).trans ?_
  refine Eq.trans ?_ (congrArg (fun u => H.map (ρ.hom ≫ σ.inv).op u)
    (hσ.symm.trans (picardPointClass_eq D hP (model.functor.obj b))))
  exact ConcreteCategory.congr_hom (show H.map ρ.hom.op =
    H.map σ.hom.op ≫ H.map (ρ.hom ≫ σ.inv).op by
      rw [← H.map_comp, ← op_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]) _

end HodgeAtoms.Stack
