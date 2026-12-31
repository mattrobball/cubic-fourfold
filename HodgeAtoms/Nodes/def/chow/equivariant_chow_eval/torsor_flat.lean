module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.scheme_flat_pure_dim_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.two_fibre_product_pullback_etale_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.torsor_compat
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».chow.eg_mixed_comparison_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_hom_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.classifyingSmooth
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.atlas_lft
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.cartesian_helpers
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false

-- As in flat_and_pure_rel_dim_comp, using étale descent in place of a DM target.
private theorem flat_pure_comp_atlas
    {K : Type u} [Field K] {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z)
    (hf : IsFlatMorphismDMStacks f.left) (hg : IsFlatMorphismDMStacks g.left)
    (r s : ℕ) (hfd : IsPureRelativeDimensionDMStacks f.left r)
    (hgd : IsPureRelativeDimensionDMStacks g.left s)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) g.left) :
    IsFlatMorphismDMStacks (f.left ≫ g.left) ∧
      IsPureRelativeDimensionDMStacks (f.left ≫ g.left) (s + r) := by
  have main_per_T : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans Z.X.toSchPseudofunctor),
      (∃ (W : Scheme.{u})
          (pW : (schemeStack W).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.left ≫ g.left) t)),
          IsRepresentableWith (HoldsViaSome @Etale) pW ∧
          IsRepresentableWith (HoldsViaSome @Surjective) pW) ∧
      (∀ (U : Scheme.{u})
          (p : (schemeStack U).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} (f.left ≫ g.left) t)),
          IsRepresentableWith (HoldsViaSome @Etale) p →
          IsRepresentableWith (HoldsViaSome @Surjective) p →
          Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)))) ∧
          PureRelativeDimension (s + r)
            (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
              (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t))))) := by
    intro T t
    obtain ⟨R, π, hπ⟩ := hs.2.2 T t
    let V := π.U
    let A : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    let p₀ : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace A) := HodgeAtoms.Stack.ofPresheafHom π.a
    have hp₀ := atlas_isRepresentable_public A π.a π.isEtaleAtlas
    let e := R.bicategoricalEquivalence
    let q := p₀.vcomp e.hom
    have hqE := (isRepresentableWith_vcomp_equivalence_hom_iff _ e p₀).1 hp₀.1
    have hqS := (isRepresentableWith_vcomp_equivalence_hom_iff _ e p₀).1 hp₀.2
    let v : V ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj T)
      (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)))
    have hvFlat : Flat v := hg T t V q hqE hqS
    have hvPure : PureRelativeDimension s v := (hgd T t).2 V q hqE hqS
    have hvSm : Smooth v := by
      refine (congrArg (fun b : yoneda.obj V ⟶ yoneda.obj T => Smooth (yoneda.preimage b)) ?_).mp hπ
      ext d x
      exact R.toBase_app d (π.a.app d x)
    have hvLFT : LocallyOfFiniteType v := inferInstance
    let qY : (schemeStack V).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor :=
      q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left t)
    obtain ⟨W, a, haE, haS⟩ := (hfd V qY).1
    let w : W ⟶ V := yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj V)
      (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)))
    have hwFlat : Flat w := hf V qY W a haE haS
    have hwPure : PureRelativeDimension r w := (hfd V qY).2 W a haE haS
    have hwLFT : LocallyOfFiniteType w := atlas_locallyOfFiniteType hX hY f V qY W a haE haS
    obtain ⟨pW, hpWE, hpWS, _, ⟨eSnd⟩⟩ :=
      twoFibreProduct_iterated_etale_atlas (W := schemeStack T) f.left g.left t q hqE hqS a haE haS
    refine ⟨⟨W, pW, hpWE, hpWS⟩, fun U p hpE hpS => ?_⟩
    let u : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)))
    let P_stack : StackInGroupoids.{u} := twoFibreProductStack (f.left ≫ g.left) t
    obtain ⟨C, c₁, c₂, hc₁E, hc₁S, hc₂E, hc₂S, hcomm0⟩ :=
      delta_flat_common_cover_over_base_public (G := P_stack) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)
        p pW hpE hpS hpWE hpWS
    have hpW_snd : yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T)
        (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t))) = w ≫ v := by
      let uW := yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T)
        (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)))
      have huW_eq : pt (yoneda.obj T)
          (((pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t)).app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) = uW := by
        have h := congrArg (fun τ : yoneda.obj W ⟶ yoneda.obj T => τ.app (op W) (𝟙 W))
          (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj T)
            (pW.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (f.left ≫ g.left) t))))
        change 𝟙 W ≫ uW = _ at h
        rw [Category.id_comp] at h
        exact h.symm
      have hwv_eq : pt (yoneda.obj T)
          ((((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).vcomp
            (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))).app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) = w ≫ v := by
        have hw_app : pt (yoneda.obj V)
            (((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).app ⟨op W⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) = w := by
          have h := congrArg (fun τ : yoneda.obj W ⟶ yoneda.obj V => τ.app (op W) (𝟙 W))
            (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj V)
              (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY))))
          change 𝟙 W ≫ w = _ at h
          rw [Category.id_comp] at h
          exact h.symm
        have ha_obj : ((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
            (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨w⟩⟩) := by
          rcases hm : ((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).app ⟨op W⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) with ⟨⟨m⟩⟩
          rw [hm] at hw_app
          exact ULift.ext (Discrete.ext hw_app)
        have hv_app := congrArg (fun τ : yoneda.obj V ⟶ yoneda.obj T => τ.app (op W) w)
          (yoneda.map_preimage (homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj T)
            (q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t))))
        change w ≫ v = pt (yoneda.obj T)
          (((q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)).app ⟨op W⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W ⟶ V)) from ⟨⟨w⟩⟩)) at hv_app
        change pt (yoneda.obj T)
          (((q.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g.left t)).app ⟨op W⟩).toFunctor.obj
            (((a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left qY)).app ⟨op W⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))) = w ≫ v
        rw [ha_obj]
        exact hv_app.symm
      have hiso := hom_eq (yoneda.obj T)
        ((eSnd.hom.as.app ⟨op W⟩).toNatTrans.app
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
      exact huW_eq.symm.trans (hiso.trans hwv_eq)
    have hcomm : c₁ ≫ u = c₂ ≫ w ≫ v := by
      rw [← hpW_snd]
      exact hcomm0
    have huLFT := Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_surjective_etale
      c₁ u hc₁S hc₁E (by rw [hcomm]; infer_instance)
    have hres := scheme_flat_and_pure_rel_dim_of_etale_cover c₁ c₂ u w v hcomm hwFlat hvFlat
    exact ⟨hres.1, hres.2 r s huLFT hwLFT hvLFT hwPure hvPure⟩
  refine ⟨fun T t U p hpE hpS => ((main_per_T T t).2 U p hpE hpS).1,
    fun T t => ⟨(main_per_T T t).1, fun U p hpE hpS => ((main_per_T T t).2 U p hpE hpS).2⟩⟩

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "Q" W:max => stackActionQuotient Tgrp (W).stack (W).action
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget Tgrp (W).stack (W).action

/-- The flat map of quotient tests induces a flat underlying map, adding the dimension
of the representation used for the mixed space. -/
theorem torsorComp_flat_pure (X : AffineEquivariantDMStack k r) (i : ℤ)
    (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension)
    (W : AffineEquivariantDMStack k r)
    (π : W.action.action ⟶ X.action.action)
    {Z : StackOver S} (hZ : IsSeparatedDMFiniteType Z)
    (e : StackOver.Hom (Q W) Z)
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (f : StackOver.Hom Z (a.mixed (qMap X))) (hf : IsFlatMorphismDMStacks f.left)
    (s : ℕ) (df : IsPureRelativeDimensionDMStacks f.left s)
    (tri : Nonempty ((e.left ≫ f.left ≫ (a.toQuotient (qMap X)).left :
        (Q W).X.toSchPseudofunctor ⟶ (Q X).X.toSchPseudofunctor) ≅ equivariantQuotientMap W X π)) :
    IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp W.stack W.action X.stack X.action π).left ∧
    IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp W.stack W.action X.stack X.action π).left
      (a.pair.dimension + s) := by
  have hc : IsPureRelativeDimensionDMStacks a.classifying.left a.pair.dimension := by
    intro T t
    refine ⟨?_, fun U p hpE hpS => (classifying_atlas_flat_and_pureDim a t p hpE hpS).2.1⟩
    obtain ⟨R, b, -⟩ := a.classifying_isRepresentableWith_smooth.2.2 T t
    let A : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    let p₀ : StackInGroupoids.Hom (schemeStack b.U) (ofAlgSpace A) := HodgeAtoms.Stack.ofPresheafHom b.a
    have hp₀ := atlas_isRepresentable_public A b.a b.isEtaleAtlas
    let e' := R.bicategoricalEquivalence
    exact ⟨_, _, (isRepresentableWith_vcomp_equivalence_hom_iff _ e' p₀).1 hp₀.1,
      (isRepresentableWith_vcomp_equivalence_hom_iff _ e' p₀).1 hp₀.2⟩
  have hq := stackTwoFibreProductCartesianCell_isTwoCartesian (qMap X).left a.classifying.left
  obtain ⟨hfq, hdq⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hq)
    (fun _ t _ p hpE hpS => (classifying_atlas_flat_and_pureDim a t p hpE hpS).1) hc
  obtain ⟨hflat, hdim⟩ := flat_pure_comp_atlas hZ ((X.comparisons i).mixedDM a)
    f (a.toQuotient (qMap X)) hf hfq s a.pair.dimension df hdq
    (isRepresentableWith_fst_of_isTwoCartesian hq a.classifying_isRepresentableWith_smooth)
  obtain ⟨m, t, hs, -⟩ := stackActionQuotientMap_unit_isTwoCartesian Tgrp W.stack X.stack
    W.action X.action π
  obtain ⟨j⟩ := tri
  have h₁ := isTwoCartesian_of_iso_bottom j.symm (isTwoCartesian_swap hs)
  have h₂ := isTwoCartesian_postcomp_left_of_equiv (e := e.left)
    (bot' := f.left.vcomp (a.toQuotient (qMap X)).left) h₁ (fun V => he V.as) rfl
  exact isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap h₂) hflat hdim

end HodgeAtoms.Stack
