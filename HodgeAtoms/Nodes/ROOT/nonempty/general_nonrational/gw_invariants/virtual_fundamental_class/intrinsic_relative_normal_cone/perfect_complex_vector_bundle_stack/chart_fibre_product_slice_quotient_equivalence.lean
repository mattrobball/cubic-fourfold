module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.smooth_atlas_from_family
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_fibre_essentially_small
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor
import Mathlib.CategoryTheory.EssentiallySmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_data
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import Mathlib.CategoryTheory.Whiskering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.lift_strong_trans_precompose_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_chart_equivalence_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_picard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.dual_picard_abelian_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.eta_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property.of_slice_equivalence
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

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

/-- The fibre product of the small dual Picard model with an etale chart is equivalent,
as a stack, to the slice extension of the abelian quotient stack of the restricted
dual arrow, pulled back along the chart-point functor over the chart scheme, where
the chart functor maps to the chart point over the chart morphism and the fibre
equivalences are the components of one strong transformation from the
universe-lifted chart quotient stack. -/
@[blueprint "chart_fibre_product_slice_quotient_equivalence"]
theorem chartFibreProduct_sliceQuotient_equivalence
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (P' : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hP'grp : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P'.obj ⟨U⟩))
    (hP'stk : P'.IsStack (Scheme.fppfTopology.over S))
    (πP' : P' ⟶ F)
    (e' : P'.CoGrothendieck ≌ (dmStackDualPicard F hF hStk site hDM v E).CoGrothendieck)
    (he' : e'.functor ⋙ ((Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down) ⋙
        Pseudofunctor.CoGrothendieck.forget F) =
      Pseudofunctor.CoGrothendieck.forget P')
    (eπ : Pseudofunctor.CoGrothendieck.map πP' ≅ e'.functor ⋙
      (Pseudofunctor.CoGrothendieck.forget (dmStackDualPicard F hF hStk site hDM v E) ⋙
        AsSmall.down))
    (hπcond : ∀ x : P'.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget F).map (eπ.hom.app x) ≫
        (eqToIso (show (e'.functor ⋙
            (Pseudofunctor.CoGrothendieck.forget
              (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down)) ⋙
            Pseudofunctor.CoGrothendieck.forget F =
          Pseudofunctor.CoGrothendieck.forget P' from he')).hom.app x = 𝟙 x.base)
    {W : Scheme.{0}}
    (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X)
    (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((wW.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW))
    (Krep : CochainComplex (Sheaf FlatTopology(F, site) AddCommGrpCat.{1}) ℤ)
    (hKrep : Krep = cast (by congr 1 <;> exact Subsingleton.elim _ _)
      ((DerivedCategory.Q (C := Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).objPreimage
        ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
          ((DmStackDualComplex F hF hStk site hDM v
            (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E))))) :
    ∃ (θ : Over W ⥤ Over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))),
      ((θ ⋙ Over.forget (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))) ⋙
          AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F) = Over.map cW ∧
        (∀ t : Over W, ∃ e : (AsSmall.down.obj (θ.obj t).left).base =
          Over.mk (t.hom ≫ cW),
          Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
            (F.map (Quiver.Hom.op (Over.homMk t.hom rfl :
              Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW)) ∧
        (∀ (t : Over W)
          (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
          ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
              Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
            eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)) ∧
        ∃ (QW : Pseudofunctor (LocallyDiscrete (Over W)ᵒᵖ) Cat.{0, 1})
          (hQWgrp : ∀ U : (Over W)ᵒᵖ, IsGroupoid (QW.obj ⟨U⟩))
          (hQWstk : QW.IsStack (Scheme.fppfTopology.over W)),
          (∃ η : (QW.comp catObjectULift.{2, 0, 1}).comp catULift.{1, 0, 2} ⟶
              θ.op.toPseudofunctor.comp (abelianQuotientStack
                (FlatTopology(F, site).over (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)))
                (Arrow.mk ((FlatTopology(F, site).overPullback AddCommGrpCat.{1}
                      (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).map
                    (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj
                      Krep).hom))).left
                (Arrow.mk ((FlatTopology(F, site).overPullback AddCommGrpCat.{1}
                      (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).map
                    (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj
                      Krep).hom))).right
                (Arrow.mk ((FlatTopology(F, site).overPullback AddCommGrpCat.{1}
                      (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).map
                    (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj
                      Krep).hom))).hom),
          ∀ t : Over W, (η.app ⟨op t⟩).toFunctor.IsEquivalence) ∧
          Nonempty (Bicategory.Equivalence
            (twoFibreProductStack (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left
              wW).toSchPseudofunctor
            (StackOver.ofSlice QW hQWgrp hQWstk).X.toSchPseudofunctor) := by
  let Y₀ : F.CoGrothendieck := ⟨Over.mk cW, yW⟩
  let YW : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj Y₀
  let θ : Over W ⥤ Over YW := chartPointFunctor F cW yW
  have hA : ((θ ⋙ Over.forget YW) ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F) = Over.map cW := by
    refine CategoryTheory.Functor.hext (fun t => ?_) ?_
    · change (Pseudofunctor.CoGrothendieck.forget F).obj
        ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ F.CoGrothendieck).obj
          ((Over.forget YW).obj (θ.obj t))) = (Over.map cW).obj t
      dsimp only [θ, YW, Y₀]
      rw [chartPointFunctor_forget_down_obj.{1}]
      rfl
    · intro t t' s
      apply heq_of_eq
      apply CategoryTheory.Comma.hom_ext
      · change ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ F.CoGrothendieck).map
            ((Over.forget YW).map (θ.map s))).base.left =
          ((Over.map cW).map s).left
        dsimp only [θ, YW, Y₀]
        rw [chartPointFunctor_forget_down_map, chartPointHomLift_base]
        rfl
      · exact Subsingleton.elim _ _
  have hB : ∀ t : Over W,
      ∃ e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW),
        Nonempty ((e ▸ (AsSmall.down.obj (θ.obj t).left).fiber) ≅
          (F.map (Quiver.Hom.op (Over.homMk t.hom rfl :
            Over.mk (t.hom ≫ cW) ⟶ Over.mk cW)).toLoc).toFunctor.obj yW) := by
    intro t
    exact ⟨rfl, ⟨Iso.refl _⟩⟩
  have hC : ∀ (t : Over W)
      (e : (AsSmall.down.obj (θ.obj t).left).base = Over.mk (t.hom ≫ cW)),
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙
          Pseudofunctor.CoGrothendieck.forget F).map (θ.obj t).hom =
        eqToHom e ≫ (Over.homMk t.hom rfl : Over.mk (t.hom ≫ cW) ⟶ Over.mk cW) := by
    intro t e
    cases e
    rfl
  let q : StackInGroupoids.Hom
      (StackOver.ofSlice P' hP'grp hP'stk).X
      (StackOver.ofSlice F hF hStk).X :=
    (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left
  let X : StackOver W := ⟨twoFibreProductStack q wW,
    TauCeti.Stack.twoFiberProduct.snd.{1, 0} q wW⟩
  let QW : Pseudofunctor (LocallyDiscrete (Over W)ᵒᵖ) Cat.{0, 1} :=
    X.sliceProperty.fullsubcategory
  have hQWgrp : ∀ U : (Over W)ᵒᵖ, IsGroupoid (QW.obj ⟨U⟩) :=
    fun U => StackOver.sliceProperty_isGroupoid X U
  have hQWstk : QW.IsStack (Scheme.fppfTopology.over W) :=
    StackOver.sliceProperty_isStack X
  have hAeq : dmStackDualPicard F hF hStk site hDM v E =
      abelianQuotientStack (FlatTopology(F, site))
        (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).left)
        (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).right)
        (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).hom) :=
    dmStackDualPicard_eq_abelianQuotientStack (S := S) (F := F) (hF := hF) (hStk := hStk)
      (site := site) (hDM := hDM) (v := v) (E := E) (Krep := Krep) (hKrep := hKrep)
  obtain ⟨hz⟩ := nonempty_isTerminal_schemeStack_id W
  obtain ⟨α, hα⟩ := HodgeAtoms.Stack.chartFibreProduct_eta0
    (F := F) (hF := hF) (hStk := hStk)
    (P' := P') (hP'grp := hP'grp) (hP'stk := hP'stk) (πP' := πP')
    (A := dmStackDualPicard F hF hStk site hDM v E)
    (e' := e') (he' := he') (eπ := eπ) (hπcond := hπcond)
    (W := W) (wW := wW) (cW := cW) (yW := yW) (hyW := hyW) (hz := hz)
    (hA := fun U => dmStackDualPicard_isGroupoid F hF hStk site hDM v E U.unop)
  obtain ⟨η, hη⟩ := HodgeAtoms.Stack.chartFibreProduct_eta_of_eq
    (F := F) (QW := QW) (YW := YW) (θ := θ)
    (J := FlatTopology(F, site))
    (L := (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).left))
    (R := (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).right))
    (d := (((goodTruncationArrow (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})).obj Krep).hom))
    (A := dmStackDualPicard F hF hStk site hDM v E)
    hAeq α hα
  have hEquiv : Nonempty (Bicategory.Equivalence
      (twoFibreProductStack (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left
        wW).toSchPseudofunctor
      (StackOver.ofSlice QW hQWgrp hQWstk).X.toSchPseudofunctor) := by
    obtain ⟨b, hb⟩ := StackOver.ofSlice_sliceProperty_equiv X
    have hEqv : ∀ a, (b.left.app a).toFunctor.IsEquivalence := by
      intro a
      exact (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff b.left).mp hb
        a.as.unop
    have := hEqv
    exact ⟨(CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence b.left).symm⟩
  exact ⟨θ, hA, hB, hC, QW, hQWgrp, hQWstk, ⟨η, hη⟩, hEquiv⟩

end HodgeAtoms
