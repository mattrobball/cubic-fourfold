module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_chart_equivalence_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_bundle_translation_quotient_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_coherence
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.quotient_slice_comparison

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

/-- A slice abelian quotient stack whose arrow is realized from finite locally free
sheaves over a scheme chart is algebraic, when the chart functor maps to the chart
point over the chart morphism and the fibre equivalences with the pullback of the
abelian quotient are the components of one strong transformation: pulled back along
the chart-point functor and slice-extended, it has the translation-quotient model
of the realized arrow. -/
@[blueprint "chart_slice_abelian_quotient_algebraic"]
theorem chartSliceAbelianQuotient_isAlgebraicStack
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    {W : Scheme.{0}} (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
    (hθbase : ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F) = Over.map cW)
    (hθfiber : ∀ t : Over W, ∃ e : (AsSmall.down.obj (θ.obj t).left).base =
        Over.mk (t.hom ≫ cW),
      Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
        (F.map (Quiver.Hom.op (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW))
    (arrU : Arrow (Sheaf (FlatTopology(F, site).over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
      AddCommGrpCat.{1}))
    (G₀ G₁ : QuasicoherentSheaf W)
    (hG₀ : Scheme.Modules.isFiniteLocallyFree W G₀.obj)
    (hG₁ : Scheme.Modules.isFiniteLocallyFree W G₁.obj)
    (d : G₀ ⟶ G₁)
    (iso : arrU ≅ Arrow.mk ((SheafOfModules.toSheaf
        (ringCatSheaf (site.structureSheafAsSmall.{0, 1, 1}.over
          (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))))).map
      ((flatSlice_vectorModuleRealizationBundle F site
        (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).functor.map d)))
    (QW : Pseudofunctor (LocallyDiscrete (Over W)ᵒᵖ) Cat.{0, 1})
    (hQWgrp : ∀ U : (Over W)ᵒᵖ, IsGroupoid (QW.obj ⟨U⟩))
    (hQWstk : QW.IsStack (Scheme.fppfTopology.over W))
    (hθmu : ∀ (t : Over W)
        (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW))
    (hcoh : ∃ η : (QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
        θ.op.toPseudofunctor.comp (abelianQuotientStack
          (FlatTopology(F, site).over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
          arrU.left arrU.right arrU.hom),
      ∀ t : Over W, (η.app ⟨op t⟩).toFunctor.IsEquivalence) :
    IsAlgebraicStack (StackOver.ofSlice QW hQWgrp hQWstk).X := by
  let δ : (⟨G₀.obj, hG₀⟩ : FiniteLocallyFreeSheaf W) ⟶ ⟨G₁.obj, hG₁⟩ :=
    ObjectProperty.homMk d.hom
  let act := vectorBundleTranslationAction δ
  letI : GrpObj act.1.X := act.1.grp
  letI : ModObj act.1.X act.2.X := act.2.mod
  letI : IsAffineHom act.1.X.hom := ((totalSpaceScheme W).obj ⟨G₀.obj, hG₀⟩).prop
  have hQSgrp : ∀ U : (Over W)ᵒᵖ, IsGroupoid ((quotientSlice act.1.X act.2.X).obj ⟨U⟩) :=
    fun U => inferInstanceAs (IsGroupoid (QuotientStackObj act.1.X act.2.X U.unop))
  have hQSstk : (quotientSlice act.1.X act.2.X).IsStack (Scheme.fppfTopology.over W) :=
    quotientSlice_isStack act.1.X act.2.X
  obtain ⟨η0, hη0⟩ : ∃ η : QW ⟶ quotientSlice act.1.X act.2.X,
      ∀ t : Over W, (η.app ⟨op t⟩).toFunctor.IsEquivalence :=
    chartSliceAbelianQuotient_exists_quotientSlice F hF site cW yW θ hθbase hθfiber arrU G₀ G₁
      hG₀ hG₁ d iso QW hθmu hcoh
  have sliceEquiv : Bicategory.Equivalence
      (StackOver.ofSlice QW hQWgrp hQWstk).X.toSchPseudofunctor
      (StackOver.ofSlice (quotientSlice act.1.X act.2.X) hQSgrp hQSstk).X.toSchPseudofunctor := by
    have hEquiv : ∀ a, (((StackOver.ofSliceMap hQWgrp hQSgrp hQWstk hQSstk η0).left).app
        a).toFunctor.IsEquivalence := by
      have hfib := StackOver.ofSliceMap_isFiberwiseEquiv hQWgrp hQSgrp hQWstk hQSstk η0 hη0
      exact fun a => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hfib a.as.unop
    exact @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _
      (StackOver.ofSliceMap hQWgrp hQSgrp hQWstk hQSstk η0).left hEquiv
  have hmodel : IsAlgebraicStack
      (StackOver.ofSlice (quotientSlice act.1.X act.2.X) hQSgrp hQSstk).X :=
    vectorBundleTranslationQuotient_isAlgebraicStack δ
  exact (isArtinStack_equivalence_invariant sliceEquiv).2 hmodel

end HodgeAtoms
