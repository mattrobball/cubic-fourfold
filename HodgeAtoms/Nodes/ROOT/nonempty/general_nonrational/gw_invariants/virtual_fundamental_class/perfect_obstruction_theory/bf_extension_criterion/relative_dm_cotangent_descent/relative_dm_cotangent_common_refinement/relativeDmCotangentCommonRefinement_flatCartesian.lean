module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement_public.relativeDmCotangentCommonRefinement.relativeDmCotangentCommonRefinement_with_chart_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.representable_flat_of_flat_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift_app_squareComparison
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonTransfer
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cartesian_square_pullback_representable_etale
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option profiler true
/-- Projection comparisons for a pair of maps into a 2-fibre product can be
assembled before exposing the concrete 2-fibre-product pseudofunctor. -/
private lemma etaleChartProjectionComparison
    {K Z Y W P Q V : SchPseudofunctor.{u}}
    {rB : K ⟶ Z} {J : Z ⟶ P} {lS : K ⟶ Q} {t : Q ⟶ P}
    {projY : P ⟶ Y} {projW : P ⟶ W}
    {φ1 : Z ⟶ Y} {πW : Z ⟶ W} {rA : V ⟶ Y}
    {k1Map : K ⟶ V} {mMap : K ⟶ W}
    {fstMap : Q ⟶ V} {sndMap : Q ⟶ W}
    (hJfst : J ≫ projY ≅ φ1)
    (hJsnd : J ≫ projW ≅ πW)
    (htFst : t ≫ projY ≅ fstMap ≫ rA)
    (htSnd : t ≫ projW ≅ sndMap)
    (γ : k1Map ≫ rA ≅ rB ≫ φ1)
    (esB : rB ≫ πW ≅ mMap)
    (hMapFst : lS ≫ fstMap = k1Map)
    (hMapSnd : lS ≫ sndMap = mMap) :
    Nonempty
      (((rB ≫ J) ≫ projY ≅ (lS ≫ t) ≫ projY) ×
        ((rB ≫ J) ≫ projW ≅ (lS ≫ t) ≫ projW)) := by
  have hFstLeft : (rB ≫ J) ≫ projY ≅ k1Map ≫ rA := by
    calc
      (rB ≫ J) ≫ projY ≅ rB ≫ (J ≫ projY) := α_ rB J projY
      _ ≅ rB ≫ φ1 := Bicategory.whiskerLeftIso rB hJfst
      _ ≅ k1Map ≫ rA := γ.symm
  have hFstRight : (lS ≫ t) ≫ projY ≅ k1Map ≫ rA := by
    calc
      (lS ≫ t) ≫ projY ≅ lS ≫ (t ≫ projY) := α_ lS t projY
      _ ≅ lS ≫ (fstMap ≫ rA) := Bicategory.whiskerLeftIso lS htFst
      _ ≅ (lS ≫ fstMap) ≫ rA := (α_ lS fstMap rA).symm
      _ ≅ k1Map ≫ rA := Bicategory.whiskerRightIso (eqToIso hMapFst) rA
  have hSndLeft : (rB ≫ J) ≫ projW ≅ mMap := by
    calc
      (rB ≫ J) ≫ projW ≅ rB ≫ (J ≫ projW) := α_ rB J projW
      _ ≅ rB ≫ πW := Bicategory.whiskerLeftIso rB hJsnd
      _ ≅ mMap := esB
  have hSndRight : (lS ≫ t) ≫ projW ≅ mMap := by
    calc
      (lS ≫ t) ≫ projW ≅ lS ≫ (t ≫ projW) := α_ lS t projW
      _ ≅ lS ≫ sndMap := Bicategory.whiskerLeftIso lS htSnd
      _ ≅ mMap := eqToIso hMapSnd
  exact ⟨(hFstLeft.trans hFstRight.symm, hSndLeft.trans hSndRight.symm)⟩

set_option backward.isDefEq.respectTransparency false in
/-- Flatness of the source projection of a representation of `a.map ×_S (a'.map ≫ h)`,
read on the given étale presentation: the composite `a'.map ≫ h` is representably flat
(smooth atlases compose with the representably flat `h`), so its base change along
`a.map` has flat source projection after commuting the two factors of the fibre product. -/
private lemma flat_preimage_toSource_comp
    {S S' : StackInGroupoids.{u}}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (hflat : IsFlatMorphismDMStacks h ∨ IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    (R : SpaceRep a.map (a'.map.vcomp h))
    (π : EtalePresentation R.space) :
    AlgebraicGeometry.Flat (yoneda.preimage (π.a ≫ R.toSource)) := by
  classical
  have hh : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h := by
    cases hflat with
    | inl hd => exact representableFlat_of_isFlatMorphismDMStacks hrep hd
    | inr hd => exact hd
  have ha' : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) a'.map := by
    refine ⟨a'.isSmooth.1, a'.isSmooth.2.1, fun T t => ?_⟩
    obtain ⟨R', hR'⟩ := a'.isSmooth.2.2 T t
    obtain ⟨π', hπ'⟩ := hR'
    refine ⟨R', π', ?_⟩
    haveI : AlgebraicGeometry.Smooth (yoneda.preimage (π'.a ≫ R'.toBase)) := hπ'
    infer_instance
  have ht : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) (a'.map.vcomp h) :=
    compositionRepresentable_of_comp
      (fun k l hk hl => by
        haveI := hk
        haveI := hl
        infer_instance)
      a'.map h ha' hh
  obtain ⟨R₁, hR₁⟩ := ht.2.2 a.U a.map
  let Rswap : SpaceRep (a'.map.vcomp h) a.map :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙
        ((TauCeti.Stack.twoFiberProduct.swap a.map (a'.map.vcomp h)).app ⟨b⟩).toFunctor
      isEquivalence := fun b => by
        have h1 := R.isEquivalence b
        have h2 := TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u}
          (α := a.map) (β := a'.map.vcomp h) ⟨b⟩
        exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
      naturality := fun {b b'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) _ ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b)
            (Cat.Hom.toNatIso
              ((TauCeti.Stack.twoFiberProduct.swap a.map (a'.map.vcomp h)).naturality u.toLoc)) ≪≫
          (Functor.associator _ _ _).symm }
  have hswapBase : Rswap.toBase = R.toSource := by
    ext b x
    change Rswap.toBase.app b x = R.toSource.app b x
    rw [SpaceRep.toBase_app, SpaceRep.toSource_app R b x, SpaceRep.objOf_eq]
    congr 1
  have hsome : HoldsViaSome @AlgebraicGeometry.Flat R.toSource := by
    rw [← hswapBase]
    exact (representation_invariance (P := HoldsViaSome @AlgebraicGeometry.Flat)
      (Or.inr (Or.inr (Or.inl rfl))) R₁ Rswap).1 hR₁
  exact (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl)))
    R.isAlgebraicSpace R.toSource).1 hsome π

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a 2-cartesian square: for `t : W → S'` from a scheme, the
canonical map `X' ×_{S'} W → X ×_S W` (the `W` leg composed with `h`) is a
fibrewise equivalence, with the projection cells of the 2-fibre-product lift
for the pasted cell. -/
private lemma twoFibreProductLift_cartesianBaseChange_isEquivalence
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (comm : g ≫ f ≅ f' ≫ h)
    (hcart : ∀ T : AlgebraicGeometry.Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
        (X'.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (g.app ⟨op T⟩).toFunctor
           snd := (f'.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := comm.hom.as.app ⟨op T⟩
               inv := comm.inv.as.app ⟨op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
            (X'.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence)
    (W : AlgebraicGeometry.Scheme.{u})
    (t : (schemeStack W).toSchPseudofunctor ⟶ S'.toSchPseudofunctor) :
    ∃ L : TauCeti.Stack.twoFiberProduct.{u + 1, u} f' t ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ h),
      L = twoFibreProductLift.{u, u + 1, u, u + 1} f (t ≫ h)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' t ≫ g)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' t)
        ((Bicategory.associator
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' t) g f) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' t) comm ≪≫
          (Bicategory.associator
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' t) f' h).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1, u, u + 1} f' t) h ≪≫
          (Bicategory.associator
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' t) t h)) ∧
      (∀ T : AlgebraicGeometry.Scheme.{u},
        ((L.app ⟨op T⟩).toFunctor).IsEquivalence) ∧
      Nonempty (L ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f (t ≫ h) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' t ≫ g) ∧
      Nonempty (L ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (t ≫ h) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' t) := by
  classical
  let π₁' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' t
  let π₂' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' t
  set θ : (π₁' ≫ g) ≫ f ≅ π₂' ≫ (t ≫ h) :=
    (Bicategory.associator π₁' g f) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) π₁' comm ≪≫
      (Bicategory.associator π₁' f' h).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1, u, u + 1} f' t) h ≪≫
      (Bicategory.associator π₂' t h) with hθ
  let L : TauCeti.Stack.twoFiberProduct.{u + 1, u} f' t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f (t ≫ h) :=
    twoFibreProductLift.{u, u + 1, u, u + 1} f (t ≫ h) (π₁' ≫ g) π₂' θ
  refine ⟨L, rfl, fun T => ?_, ⟨?_⟩, ⟨?_⟩⟩
  · let b : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ := ⟨op T⟩
    have hcell : Pseudofunctor.StrongTrans.isoApp comm b =
        { hom := comm.hom.as.app b
          inv := comm.inv.as.app b
          hom_inv_id := congrArg (fun m => m.as.app b) comm.hom_inv_id
          inv_hom_id := congrArg (fun m => m.as.app b) comm.inv_hom_id } :=
      Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom comm b)
    have hright : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (g.app b).toFunctor
        (f'.app b).toFunctor (f.app b).toFunctor (h.app b).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm b))).IsEquivalence := by
      rw [hcell]
      exact hcart T
    haveI := hright
    have hleft : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (π₁'.app b).toFunctor
        (π₂'.app b).toFunctor (f'.app b).toFunctor (t.app b).toFunctor
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm.{u, u + 1, u, u + 1} f' t) b))).IsEquivalence :=
      (stackTwoFibreProductCartesianSquare f' t).isEquivalence (op T)
    have heq : Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ b) =
        Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller (π₁'.app b).toFunctor (π₂'.app b).toFunctor
          (f'.app b).toFunctor (t.app b).toFunctor
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm.{u, u + 1, u, u + 1} f' t) b))
          (g.app b).toFunctor (f.app b).toFunctor (h.app b).toFunctor
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm b)) := by
      ext x
      rw [hθ]
      simp only [Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller, NatIso.ofComponents_hom_app,
        Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
      change ((Pseudofunctor.StrongTrans.associator π₁' g f).hom.as.app b ≫
        π₁'.app b ◁ comm.hom.as.app b ≫
        (Pseudofunctor.StrongTrans.associator π₁' f' h).inv.as.app b ≫
        (twoFibreProductComm.{u, u + 1, u, u + 1} f' t).hom.as.app b ▷ h.app b ≫
        (Pseudofunctor.StrongTrans.associator π₂' t h).hom.as.app b).toNatTrans.app x = _
      repeat' erw [Cat.Hom₂.comp_app]
      have h1 : ((Pseudofunctor.StrongTrans.associator π₁' g f).hom.as.app b).toNatTrans.app x =
          𝟙 ((f.app b).toFunctor.obj ((g.app b).toFunctor.obj ((π₁'.app b).toFunctor.obj x))) := by
        change (Bicategory.associator (π₁'.app b) (g.app b) (f.app b)).hom.toNatTrans.app x = _
        exact Cat.associator_hom_app _ _ _ x
      have h2 : ((Pseudofunctor.StrongTrans.associator π₁' f' h).inv.as.app b).toNatTrans.app x =
          𝟙 ((h.app b).toFunctor.obj ((f'.app b).toFunctor.obj ((π₁'.app b).toFunctor.obj x))) := by
        change (Bicategory.associator (π₁'.app b) (f'.app b) (h.app b)).inv.toNatTrans.app x = _
        exact Cat.associator_inv_app _ _ _ x
      have h3 : ((Pseudofunctor.StrongTrans.associator π₂' t h).hom.as.app b).toNatTrans.app x =
          𝟙 ((h.app b).toFunctor.obj ((t.app b).toFunctor.obj ((π₂'.app b).toFunctor.obj x))) := by
        change (Bicategory.associator (π₂'.app b) (t.app b) (h.app b)).hom.toNatTrans.app x = _
        exact Cat.associator_hom_app _ _ _ x
      erw [h1, Cat.whiskerLeft_app, Cat.whiskerRight_app, h2, h3]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    show ((twoFibreProductLift.{u, u + 1, u, u + 1} f (t ≫ h) (π₁' ≫ g) π₂' θ).app b).toFunctor.IsEquivalence
    rw [twoFibreProductLift_app_eq_squareComparison, heq]
    exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
      (π₁'.app b).toFunctor (π₂'.app b).toFunctor (f'.app b).toFunctor (t.app b).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm.{u, u + 1, u, u + 1} f' t) b))
      (g.app b).toFunctor (f.app b).toFunctor (h.app b).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm b))).2 hleft
  · exact twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} f (t ≫ h) (π₁' ≫ g) π₂' θ
  · exact twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} f (t ≫ h) (π₁' ≫ g) π₂' θ

set_option backward.isDefEq.respectTransparency false in
/-- The coherent comparison `φ1` from the common-refinement construction is
2-Cartesian over `[p]`: with `Z = X' ×_{S'} W`, `Y = X ×_S U`, `s` the second
projection of `Y` and `πW` the second projection of `Z`, the square of `φ1`,
`πW`, `s` and the scheme-stack map of `p : W → U` is 2-Cartesian, for the cell
`ep : [p] ≫ a ≅ w ≫ h` and the coherence `hφ1_coh` of `φ1` with `θ1`. -/
private lemma twoFibreProductLift_phi1_isTwoCartesian
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (comm : g ≫ f ≅ f' ≫ h)
    (hcart : ∀ T : AlgebraicGeometry.Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
        (X'.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (g.app ⟨op T⟩).toFunctor
           snd := (f'.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := comm.hom.as.app ⟨op T⟩
               inv := comm.inv.as.app ⟨op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
            (X'.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence)
    {W U : AlgebraicGeometry.Scheme.{u}}
    (w : (schemeStack W).toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (a : (schemeStack U).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p : W ⟶ U)
    (ep : (ofPresheafHom (yoneda.map p) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor) ≫ a ≅ w ≫ h)
    (φ1 : (twoFibreProductStack f' w).toSchPseudofunctor ⟶
      (twoFibreProductStack f a).toSchPseudofunctor)
    (e1 : φ1 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' w ≫ g)
    (e2 : φ1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' w ≫
        (ofPresheafHom (yoneda.map p) :
          (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor))
    (hφ1_coh : e1.hom ▷ f ≫
        ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' w) g f).hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' w ◁ comm.hom ≫
          (α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' w) f' h).inv ≫
          (twoFibreProductComm.{u, u + 1} f' w).hom ▷ h ≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' w) w h).hom ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' w ◁ ep.inv ≫
          (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' w)
            (ofPresheafHom (yoneda.map p) :
              (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor) a).inv) =
      (α_ φ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a) f).hom ≫
        φ1 ◁ (twoFibreProductComm.{u, u + 1} f a).hom ≫
        (α_ φ1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a) a).inv ≫
        e2.hom ▷ a) :
    @IsTwoCartesian (twoFibreProductStack f' w) (twoFibreProductStack f a)
      (schemeStack W) (schemeStack U) φ1
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' w)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a)
      (ofPresheafHom (yoneda.map p) :
        (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor) := by
  classical
  obtain ⟨L, hLeq, hLequiv, -, -⟩ :=
    twoFibreProductLift_cartesianBaseChange_isEquivalence g h comm hcart W w
  let π₁' := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' w
  let π₂' := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' w
  let fstY := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a
  let sY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a
  let pS : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    ofPresheafHom (yoneda.map p)
  set θ1 : (π₁' ≫ g) ≫ f ≅ (π₂' ≫ pS) ≫ a :=
    (α_ π₁' g f) ≪≫ Bicategory.whiskerLeftIso π₁' comm ≪≫ (α_ π₁' f' h).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} f' w) h ≪≫ (α_ π₂' w h) ≪≫
      Bicategory.whiskerLeftIso π₂' ep.symm ≪≫ (α_ π₂' pS a).symm with hθ1def
  have hθ1 : e1.hom ▷ f ≫ θ1.hom =
      (α_ φ1 fstY f).hom ≫ φ1 ◁ (twoFibreProductComm.{u, u + 1} f a).hom ≫
        (α_ φ1 sY a).inv ≫ e2.hom ▷ a := by
    rw [hθ1def]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom]
    exact hφ1_coh
  refine ⟨{
    isGroupoidValued_source := fun T => (twoFibreProductStack f a).isGroupoid T
    isGroupoidValued_target := fun T => (schemeStack U).isGroupoid T
    isGroupoidValued_base := fun T => (schemeStack W).isGroupoid T
    apex := (twoFibreProductStack f' w).toSchPseudofunctor
    fst := φ1
    snd := π₂'
    comm := e2
    isEquivalence := ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  intro t0
  set t : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ := ⟨t0⟩ with ht
  set φ1b := (φ1.app t).toFunctor with hφ1b
  set π₁b := (π₁'.app t).toFunctor with hπ₁b
  set π₂b := (π₂'.app t).toFunctor with hπ₂b
  set fstb := (fstY.app t).toFunctor with hfstb
  set sb := (sY.app t).toFunctor with hsb
  set Fb := (f.app t).toFunctor with hFb
  set F'b := (f'.app t).toFunctor with hF'b
  set Gb := (g.app t).toFunctor with hGb
  set Hb := (h.app t).toFunctor with hHb
  set wb := (w.app t).toFunctor with hwb
  set ab := (a.app t).toFunctor with hab
  set pb := (pS.app t).toFunctor with hpb
  set ι1 : φ1b ⋙ fstb ≅ π₁b ⋙ Gb :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e1 t) with hι1
  set ι2 : φ1b ⋙ sb ≅ π₂b ⋙ pb :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e2 t) with hι2
  set ε : pb ⋙ ab ≅ wb ⋙ Hb :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ep t) with hε
  set θYb : fstb ⋙ Fb ≅ sb ⋙ ab :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm.{u, u + 1} f a) t) with hθYb
  set θZb : π₁b ⋙ F'b ≅ π₂b ⋙ wb :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm.{u, u + 1} f' w) t) with hθZb
  set γb : Gb ⋙ Fb ≅ F'b ⋙ Hb :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp comm t) with hγb
  have heqL : Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        ((Bicategory.associator π₁' g f) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) π₁' comm ≪≫
          (Bicategory.associator π₁' f' h).symm ≪≫
          Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1, u, u + 1} f' w) h ≪≫
          (Bicategory.associator π₂' w h)) t) =
      Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller π₁b π₂b F'b wb θZb Gb Fb Hb γb := by
    ext x
    simp only [hθZb, hγb, Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller, NatIso.ofComponents_hom_app,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
    change ((Pseudofunctor.StrongTrans.associator π₁' g f).hom.as.app t ≫
      π₁'.app t ◁ comm.hom.as.app t ≫
      (Pseudofunctor.StrongTrans.associator π₁' f' h).inv.as.app t ≫
      (twoFibreProductComm.{u, u + 1, u, u + 1} f' w).hom.as.app t ▷ h.app t ≫
      (Pseudofunctor.StrongTrans.associator π₂' w h).hom.as.app t).toNatTrans.app x = _
    repeat' erw [Cat.Hom₂.comp_app]
    have h1 : ((Pseudofunctor.StrongTrans.associator π₁' g f).hom.as.app t).toNatTrans.app x =
        𝟙 ((f.app t).toFunctor.obj ((g.app t).toFunctor.obj ((π₁'.app t).toFunctor.obj x))) := by
      change (Bicategory.associator (π₁'.app t) (g.app t) (f.app t)).hom.toNatTrans.app x = _
      exact Cat.associator_hom_app _ _ _ x
    have h2 : ((Pseudofunctor.StrongTrans.associator π₁' f' h).inv.as.app t).toNatTrans.app x =
        𝟙 ((h.app t).toFunctor.obj ((f'.app t).toFunctor.obj ((π₁'.app t).toFunctor.obj x))) := by
      change (Bicategory.associator (π₁'.app t) (f'.app t) (h.app t)).inv.toNatTrans.app x = _
      exact Cat.associator_inv_app _ _ _ x
    have h3 : ((Pseudofunctor.StrongTrans.associator π₂' w h).hom.as.app t).toNatTrans.app x =
        𝟙 ((h.app t).toFunctor.obj ((w.app t).toFunctor.obj ((π₂'.app t).toFunctor.obj x))) := by
      change (Bicategory.associator (π₂'.app t) (w.app t) (h.app t)).hom.toNatTrans.app x = _
      exact Cat.associator_hom_app _ _ _ x
    erw [h1, Cat.whiskerLeft_app, Cat.whiskerRight_app, h2, h3]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
  have hcanonY : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison fstb sb Fb ab θYb).IsEquivalence :=
    (stackTwoFibreProductCartesianSquare f a).isEquivalence t0
  haveI := hcanonY
  have hL : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (π₁b ⋙ Gb) π₂b Fb (wb ⋙ Hb)
      (Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller π₁b π₂b F'b wb θZb Gb Fb Hb γb)).IsEquivalence := by
    have hLT := hLequiv t0.unop
    rw [hLeq, twoFibreProductLift_app_eq_squareComparison,
      show (⟨op t0.unop⟩ : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) = t from rfl,
      heqL] at hLT
    exact hLT
  set pasteφ : (φ1b ⋙ fstb) ⋙ Fb ≅ π₂b ⋙ (pb ⋙ ab) :=
    Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller φ1b π₂b sb pb ι2 fstb Fb ab θYb with hpasteφ
  set α₁ : (φ1b ⋙ fstb) ⋙ Fb ≅ π₂b ⋙ (wb ⋙ Hb) :=
    pasteφ ≪≫ Functor.isoWhiskerLeft π₂b ε with hα₁
  have heqTop : Stacks.CategoryTheory.Limits.CategoricalPullback.topIsoFiller (φ1b ⋙ fstb) π₂b Fb (wb ⋙ Hb) α₁
        (π₁b ⋙ Gb) ι1 =
      Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller π₁b π₂b F'b wb θZb Gb Fb Hb γb := by
    ext x
    have hU := twoFibreProduct_universal_comm_app (f := f) (g := a)
      (K := (twoFibreProductStack f' w).toSchPseudofunctor) θ1 φ1 e1 e2 hθ1 t x
    have hι1hom : ι1.hom.app x = (e1.hom.as.app t).toNatTrans.app x := by
      simp only [hι1, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    have hι2hom : ι2.hom.app x = (e2.hom.as.app t).toNatTrans.app x := by
      simp only [hι2, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rw [← hι1hom, ← hι2hom] at hU
    have hM : θYb.hom.app (φ1b.obj x) = ((φ1.app t).toFunctor.obj x).iso.hom := by
      simp only [hθYb, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    have hθ1app : (θ1.hom.as.app t).toNatTrans.app x =
        γb.hom.app (π₁b.obj x) ≫ Hb.map (θZb.hom.app x) ≫ ε.inv.app (π₂b.obj x) := by
      rw [hθ1def]
      simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
        Bicategory.whiskerRightIso_hom]
      change ((Pseudofunctor.StrongTrans.associator π₁' g f).hom.as.app t ≫
        π₁'.app t ◁ comm.hom.as.app t ≫
        (Pseudofunctor.StrongTrans.associator π₁' f' h).inv.as.app t ≫
        (twoFibreProductComm.{u, u + 1} f' w).hom.as.app t ▷ h.app t ≫
        (Pseudofunctor.StrongTrans.associator π₂' w h).hom.as.app t ≫
        π₂'.app t ◁ ep.inv.as.app t ≫
        (Pseudofunctor.StrongTrans.associator π₂' pS a).inv.as.app t).toNatTrans.app x = _
      repeat' erw [Cat.Hom₂.comp_app]
      have h1 : ((Pseudofunctor.StrongTrans.associator π₁' g f).hom.as.app t).toNatTrans.app x =
          𝟙 ((f.app t).toFunctor.obj ((g.app t).toFunctor.obj ((π₁'.app t).toFunctor.obj x))) := by
        change (Bicategory.associator (π₁'.app t) (g.app t) (f.app t)).hom.toNatTrans.app x = _
        exact Cat.associator_hom_app _ _ _ x
      have h2 : ((Pseudofunctor.StrongTrans.associator π₁' f' h).inv.as.app t).toNatTrans.app x =
          𝟙 ((h.app t).toFunctor.obj ((f'.app t).toFunctor.obj ((π₁'.app t).toFunctor.obj x))) := by
        change (Bicategory.associator (π₁'.app t) (f'.app t) (h.app t)).inv.toNatTrans.app x = _
        exact Cat.associator_inv_app _ _ _ x
      have h3 : ((Pseudofunctor.StrongTrans.associator π₂' w h).hom.as.app t).toNatTrans.app x =
          𝟙 ((h.app t).toFunctor.obj ((w.app t).toFunctor.obj ((π₂'.app t).toFunctor.obj x))) := by
        change (Bicategory.associator (π₂'.app t) (w.app t) (h.app t)).hom.toNatTrans.app x = _
        exact Cat.associator_hom_app _ _ _ x
      have h4 : ((Pseudofunctor.StrongTrans.associator π₂' pS a).inv.as.app t).toNatTrans.app x =
          𝟙 ((a.app t).toFunctor.obj ((pS.app t).toFunctor.obj ((π₂'.app t).toFunctor.obj x))) := by
        change (Bicategory.associator (π₂'.app t) (pS.app t) (a.app t)).inv.toNatTrans.app x = _
        exact Cat.associator_inv_app _ _ _ x
      erw [h1, Cat.whiskerLeft_app, h2, Cat.whiskerRight_app, h3, Cat.whiskerLeft_app, h4]
      erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
      erw [Cat.whiskerLeft_app]
      simp only [hγb, hθZb, hε, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv]
      rfl
    simp only [hα₁, hpasteφ,
      Stacks.CategoryTheory.Limits.CategoricalPullback.topIsoFiller_hom_app, Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller_hom_app,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, CategoryTheory.NatTrans.comp_app]
    rw [show (π₂b.isoWhiskerLeft ε).hom.app x = ε.hom.app (π₂b.obj x) from rfl, hM, ← hU, hθ1app]
    rw [← Category.assoc, ← Category.assoc,
      show Fb.map (ι1.inv.app x) = (f.app t).toFunctor.map (ι1.inv.app x) from rfl,
      ← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
      ← Category.assoc (γb.hom.app (π₁b.obj x)) (Hb.map (θZb.hom.app x)) (ε.inv.app (π₂b.obj x)),
      Category.assoc ((γb.hom.app (π₁b.obj x)) ≫ Hb.map (θZb.hom.app x))
        (ε.inv.app (π₂b.obj x)) (ε.hom.app (π₂b.obj x)), Iso.inv_hom_id_app]
    erw [Category.comp_id]
  have htop : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (π₁b ⋙ Gb) π₂b Fb (wb ⋙ Hb)
      (Stacks.CategoryTheory.Limits.CategoricalPullback.topIsoFiller (φ1b ⋙ fstb) π₂b Fb (wb ⋙ Hb) α₁
        (π₁b ⋙ Gb) ι1)).IsEquivalence := by
    rw [heqTop]
    exact hL
  have houter1 : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (φ1b ⋙ fstb) π₂b Fb
      (wb ⋙ Hb) α₁).IsEquivalence :=
    (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_congr_top
      (φ1b ⋙ fstb) π₂b Fb (wb ⋙ Hb) α₁ (π₁b ⋙ Gb) ι1).2 htop
  have houter2 : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (φ1b ⋙ fstb) π₂b Fb
      (pb ⋙ ab) pasteφ).IsEquivalence := by
    refine (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_iff_of_transfer
      (φ1b ⋙ fstb) π₂b Fb (wb ⋙ Hb) α₁ π₂b Fb (pb ⋙ ab) pasteφ
      (Functor.id _) (Functor.id _) (Iso.refl _) (Iso.refl _) ε ?_).1 houter1
    intro x
    have hx : α₁.hom.app x = pasteφ.hom.app x ≫ ε.hom.app (π₂b.obj x) := rfl
    rw [hx]
    simp only [Iso.refl_inv, Iso.refl_hom, CategoryTheory.NatTrans.id_app, Functor.id_map]
    erw [Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id,
      Category.assoc (pasteφ.hom.app x) (ε.hom.app (π₂b.obj x)) (ε.inv.app (π₂b.obj x)),
      Iso.hom_inv_id_app, Category.comp_id]
  exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
    φ1b π₂b sb pb ι2 fstb Fb ab θYb).1 houter2

set_option backward.isDefEq.respectTransparency false in
/-- Base change of a representably etale chart along a scheme map: for
`rA : h_V -> Y` representably etale over `s : Y -> h_U` with `rA >> s` the scheme
stack map of `d : V -> U`, and `p : W -> U`, the lift `t : h_(pullback d p) ->
Y x_U W` from the 2-fibre product lift is representably etale, with first
projection `[pullback.fst] >> rA` and second projection `[pullback.snd]`. -/
private lemma twoFibreProductLift_etaleChart_isRepresentableWith
    {Y : StackInGroupoids.{u}} {U V W : AlgebraicGeometry.Scheme.{u}}
    {s : Y.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    (d : V ⟶ U) (p : W ⟶ U)
    (rA : (schemeStack V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hrA : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) rA)
    (esA : rA ≫ s ≅ schemeStackMap d) :
    ∃ t : (schemeStack (Limits.pullback d p)).toSchPseudofunctor ⟶
        (twoFibreProductStack s (schemeStackMap p)).toSchPseudofunctor,
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) t ∧
      Nonempty (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} s (schemeStackMap p) ≅
        schemeStackMap (Limits.pullback.fst d p) ≫ rA) ∧
      Nonempty (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} s (schemeStackMap p) ≅
        schemeStackMap (Limits.pullback.snd d p)) := by
  classical
  let fstS : (schemeStack (Limits.pullback d p)).toSchPseudofunctor ⟶
      (schemeStack V).toSchPseudofunctor := schemeStackMap (Limits.pullback.fst d p)
  let sndS : (schemeStack (Limits.pullback d p)).toSchPseudofunctor ⟶
      (schemeStack W).toSchPseudofunctor := schemeStackMap (Limits.pullback.snd d p)
  let dS : (schemeStack V).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor := schemeStackMap d
  let pS : (schemeStack W).toSchPseudofunctor ⟶
      (schemeStack U).toSchPseudofunctor := schemeStackMap p
  have hcomp : (schemeStackMap (Limits.pullback.fst d p)).vcomp (schemeStackMap d) =
      (schemeStackMap (Limits.pullback.snd d p)).vcomp (schemeStackMap p) := by
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
    congr 1
    exact Limits.pullback.condition
  have hcompS : fstS.vcomp dS = sndS.vcomp pS := hcomp
  have esA' : rA ≫ s ≅ dS := esA
  have θ1 : (fstS ≫ rA) ≫ s ≅ fstS ≫ (rA ≫ s) := α_ fstS rA s
  have θ2 : fstS ≫ (rA ≫ s) ≅ fstS ≫ dS := Bicategory.whiskerLeftIso fstS esA'
  have θ3 : fstS ≫ dS ≅ sndS ≫ pS := eqToIso hcompS
  set θ : (fstS ≫ rA) ≫ s ≅ sndS ≫ pS := θ1 ≪≫ θ2 ≪≫ θ3 with hθdef
  set t : (schemeStack (Limits.pullback d p)).toSchPseudofunctor ⟶
      (twoFibreProductStack s pS).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1, u, u + 1} s pS (fstS ≫ rA) sndS θ with htdef
  have hfstIso := twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} s pS (fstS ≫ rA) sndS θ
  have hsndIso := twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} s pS (fstS ≫ rA) sndS θ
  haveI : ∀ T, CategoryTheory.IsDiscrete ((schemeStack W).toSchPseudofunctor.obj T) := fun T => by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  haveI : ∀ T, CategoryTheory.IsDiscrete ((schemeStack U).toSchPseudofunctor.obj T) := fun T => by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have htop : sndS =
      t.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} s pS) :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete hsndIso.symm
  have hbot : dS = rA.vcomp s :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete esA'.symm
  have hRight := isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian s pS)
  have hOuter := isTwoCartesian_swap
    (schemePullbackIsTwoCartesian (IsPullback.of_hasPullback d p))
  have hcart := isTwoCartesian_paste_cancel_scheme U htop hbot hRight hOuter hfstIso
  refine ⟨t, ?_, ⟨hfstIso⟩, ⟨hsndIso⟩⟩
  exact cartesianSquare_pullback_representableEtale t fstS
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} s pS) rA hcart hrA

set_option backward.isDefEq.respectTransparency false in
/-- Etale descent of a chart lift through a two-cartesian square: compatible
representably etale charts of the two corners induce an etale scheme map into
the ordinary pullback of their chart schemes. -/
lemma etaleChartLift_of_twoCartesian
    {Y Z : StackInGroupoids.{u}}
    {U W V N : AlgebraicGeometry.Scheme.{u}}
    {s : Y.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {πW : Z.toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor}
    {φ1 : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {p : W ⟶ U}
    (H : @IsTwoCartesian Z Y (schemeStack W) (schemeStack U) φ1 πW s
      (schemeStackMap p))
    (d : V ⟶ U)
    (rA : (schemeStack V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (hrA : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) rA)
    (esA : rA ≫ s ≅ schemeStackMap d)
    (rB : (schemeStack N).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hrB : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) rB)
    (m : N ⟶ W)
    (esB : rB ≫ πW ≅ schemeStackMap m)
    (k1 : N ⟶ V)
    (γ : schemeStackMap k1 ≫ rA ≅ rB ≫ φ1)
    (hkm : k1 ≫ d = m ≫ p) :
    AlgebraicGeometry.Etale (Limits.pullback.lift k1 m hkm) := by
  classical
  obtain ⟨t, ht, htFst, htSnd⟩ :=
    twoFibreProductLift_etaleChart_isRepresentableWith d p rA hrA esA
  obtain ⟨htFst⟩ := htFst
  obtain ⟨htSnd⟩ := htSnd
  obtain ⟨Q, hApex, hFst, hSnd⟩ := H
  let θ := (TwoCartesianSquareAt.mk Q hApex hFst hSnd).comm
  let J : Z.toSchPseudofunctor ⟶
      (twoFibreProductStack s (schemeStackMap p)).toSchPseudofunctor :=
    twoFibreProductLift.{u, u + 1, u, u + 1} s (schemeStackMap p) φ1 πW θ
  have hJapp : ∀ T : AlgebraicGeometry.Scheme.{u},
      (J.app ⟨op T⟩).toFunctor.IsEquivalence := by
    intro T
    exact twoCartesianSquareAt_lift_app_isEquivalence Q φ1 πW hApex hFst hSnd ⟨op T⟩
  have hJfiber : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv J :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff J).2 hJapp
  have hidEt : ∀ S : AlgebraicGeometry.Scheme.{u},
      HoldsViaSome @AlgebraicGeometry.Etale (𝟙 (yoneda.obj S)) := fun S =>
    ⟨{ U := S, a := 𝟙 (yoneda.obj S),
        isEtaleAtlas := TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso
          (𝟙 (yoneda.obj S)) }, by
      have hId : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by
        rw [Category.comp_id]
        exact yoneda.preimage_id
      rw [hId]
      infer_instance⟩
  have hJrep : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) J :=
    IsRepresentableWith.of_fiberwiseEquiv J hJfiber
      (HoldsViaSome @AlgebraicGeometry.Etale) hidEt
  have hRJ : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Etale) (rB ≫ J) :=
    HodgeAtoms.Stack.compositionRepresentableEtale rB J hrB hJrep
  let projY : (twoFibreProductStack s (schemeStackMap p)).toSchPseudofunctor ⟶
      Y.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} s (schemeStackMap p)
  let projW : (twoFibreProductStack s (schemeStackMap p)).toSchPseudofunctor ⟶
      (schemeStack W).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} s (schemeStackMap p)
  have hJfst : J ≫ projY ≅ φ1 :=
    twoFibreProductLift_fstIso.{u, u + 1, u, u + 1}
    s (schemeStackMap p) φ1 πW θ
  have hJsnd : J ≫ projW ≅ πW :=
    twoFibreProductLift_sndIso.{u, u + 1, u, u + 1}
    s (schemeStackMap p) φ1 πW θ
  let l : N ⟶ Limits.pullback d p := Limits.pullback.lift k1 m hkm
  let lS := schemeStackMap l
  let F := rB ≫ J
  let G := lS ≫ t
  have hlFst : l ≫ Limits.pullback.fst d p = k1 :=
    Limits.pullback.lift_fst k1 m hkm
  have hlSnd : l ≫ Limits.pullback.snd d p = m :=
    Limits.pullback.lift_snd k1 m hkm
  have hMapFst : lS.vcomp (schemeStackMap (Limits.pullback.fst d p)) =
      schemeStackMap k1 := by
    calc
      lS.vcomp (schemeStackMap (Limits.pullback.fst d p)) =
          schemeStackMap (l ≫ Limits.pullback.fst d p) :=
        (schemeStackMap_comp_eq l (Limits.pullback.fst d p)).symm
      _ = schemeStackMap k1 := congrArg schemeStackMap hlFst
  have hMapSnd : lS.vcomp (schemeStackMap (Limits.pullback.snd d p)) =
      schemeStackMap m := by
    calc
      lS.vcomp (schemeStackMap (Limits.pullback.snd d p)) =
          schemeStackMap (l ≫ Limits.pullback.snd d p) :=
        (schemeStackMap_comp_eq l (Limits.pullback.snd d p)).symm
      _ = schemeStackMap m := congrArg schemeStackMap hlSnd
  haveI : ∀ T,
      CategoryTheory.IsDiscrete ((schemeStack U).toSchPseudofunctor.obj T) := fun T => by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  obtain ⟨eY, eW⟩ := etaleChartProjectionComparison
    (rB := rB) (J := J) (lS := lS) (t := t)
    (projY := projY) (projW := projW) (φ1 := φ1) (πW := πW) (rA := rA)
    (k1Map := schemeStackMap k1) (mMap := schemeStackMap m)
    (fstMap := schemeStackMap (Limits.pullback.fst d p))
    (sndMap := schemeStackMap (Limits.pullback.snd d p))
    hJfst hJsnd htFst htSnd γ esB hMapFst hMapSnd
  let hFG : F ≅ G :=
    TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} s (schemeStackMap p) eY eW (by
      ext b x
      apply Subsingleton.elim)
  let chartN : AlgebraicSpaceEtaleObject
      (twoFibreProductStack s (schemeStackMap p)).toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj N
      v := F
      isEtale := hRJ }
  let chartPullback : AlgebraicSpaceEtaleObject
      (twoFibreProductStack s (schemeStackMap p)).toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
        (Limits.pullback d p)
      v := t
      isEtale := ht }
  let siteArrow : EtaleSiteHom chartN chartPullback :=
    { φ := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map l
      iso := by
        rw [TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom,
          ← schemeStackMap_def]
        exact hFG }
  have hEtale := affineEtaleObject_hom_etale
    (twoFibreProductStack s (schemeStackMap p)).toSchPseudofunctor
    (Iso.refl (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj N))
    (Iso.refl
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj (Limits.pullback d p)))
    siteArrow
  have hIdN : yoneda.preimage
      (𝟙 (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj N).obj) = 𝟙 N :=
    yoneda.preimage_id
  have hIdPullback : yoneda.preimage
      (𝟙 (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj
        (Limits.pullback d p)).obj) = 𝟙 (Limits.pullback d p) :=
    yoneda.preimage_id
  simpa [siteArrow, TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_map_hom,
    hIdN, hIdPullback] using hEtale

set_option backward.isDefEq.respectTransparency false in
/-- Over a flat representable 2-cartesian square, the two presentations admit a
common refinement for which both comparison legs have flat base map and étale
chart lift. -/
@[blueprint "relative_dm_cotangent_common_refinement_flat_cartesian"]
theorem relativeDmCotangentCommonRefinement_flatCartesian
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (comm : g ≫ f ≅ f' ≫ h)
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (hflat : IsFlatMorphismDMStacks h ∨ IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
    (hcart : ∀ T : AlgebraicGeometry.Scheme.{u},
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
        (X'.toSchPseudofunctor.obj ⟨op T⟩)).obj
        ({ fst := (g.app ⟨op T⟩).toFunctor
           snd := (f'.app ⟨op T⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := comm.hom.as.app ⟨op T⟩
               inv := comm.inv.as.app ⟨op T⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩) comm.inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (f.app ⟨op T⟩).toFunctor (h.app ⟨op T⟩).toFunctor
            (X'.toSchPseudofunctor.obj ⟨op T⟩))).IsEquivalence) :
    ∃ (B : RelativeDmCotangentPresentation f')
      (P : RelativeDmCotangentPresentationMap
        (X := X) (S := S) (X' := X') (S' := S') A B g h comm)
      (F : RelativeDmCotangentPresentationMap
        (X := X') (S := S') (X' := X') (S' := S') A' B
        (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor)
        ((Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor)
            f').symm)),
      AlgebraicGeometry.Flat P.baseMap ∧
        AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.lift P.sourceMap B.chartMap P.chartsComm) ∧
        AlgebraicGeometry.Flat F.baseMap ∧
        AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.lift F.sourceMap B.chartMap F.chartsComm) := by
  obtain ⟨c, p, q, ⟨ep⟩, ⟨eq⟩, hq, hp⟩ :=
    relativeCotangentAtlasRefinement_forall h A.base A'.base
  haveI : AlgebraicGeometry.Flat p :=
    hp @AlgebraicGeometry.Flat
      (flat_preimage_toSource_comp hrep hflat A.base A'.base)
  obtain ⟨B, P, F, ⟨eBase, heBase⟩, hFlatF, hEtaleF, hTest⟩ :=
    relativeDmCotangentCommonRefinement_with_chart_lifts A A' g h comm c p q ep eq hq
  have hFlatP : AlgebraicGeometry.Flat P.baseMap := by
    rw [← heBase]
    infer_instance
  have hEtaleP : AlgebraicGeometry.Etale
      (CategoryTheory.Limits.pullback.lift P.sourceMap B.chartMap P.chartsComm) := by
    apply hTest
    intro φ1 e1 e2 hφ1_coh D N d rA hrA esA rB hrB m esB k1 γ hkm
    exact etaleChartLift_of_twoCartesian
      (twoFibreProductLift_phi1_isTwoCartesian g h comm hcart c.map A.base.map p ep
        φ1 e1 e2 hφ1_coh)
      d rA hrA esA rB hrB m esB k1 γ hkm
  exact ⟨B, P, F, hFlatP, hEtaleP, hFlatF, hEtaleF⟩

end HodgeAtoms.Stack
