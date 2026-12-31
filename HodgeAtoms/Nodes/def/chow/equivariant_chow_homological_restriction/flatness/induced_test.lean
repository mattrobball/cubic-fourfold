module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.atlas_lft
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.quotient_torsor
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.torsor_cancellation
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homological_restriction.flatness.torsor_of_equivalence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.presentation.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas_natural.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.underlying_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Quot" n:max A:max => stackActionQuotient (Torus n) (A).stack (A).action
set_option quotPrecheck false in
local notation "Atlas" n:max A:max => stackActionQuotientAtlasMap (Torus n) (A).stack (A).action
set_option quotPrecheck false in
local notation "Underlying" n:max A:max B:max f:max =>
  (coherentActionUnderlyingMap (Torus n) (A).stack (A).action (B).stack (B).action f).left

/-- The 2-cells of the square from the presentation of an induced test to its target. -/
private theorem presentation_chase {B : Type*} [Bicategory B] {E W Y M N : B} (i : E ⟶ W)
    (aW : W ⟶ M) (w : W ⟶ Y) (g : M ⟶ N) (y : Y ⟶ N) (p p' : E ⟶ Y)
    (h₁ : aW ≫ g ≅ w ≫ y) (h₂ : i ≫ w ≅ p') (h₃ : p ≅ p') :
    Nonempty ((i ≫ aW) ≫ g ≅ p ≫ y) :=
  ⟨α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso i h₁ ≪≫ (α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (h₂ ≪≫ h₃.symm) y⟩

/-- Every étale atlas of a base change to a scheme of the map of an induced test of the restricted
identity test is flat over that scheme of pure relative dimension `dim a + r - s`. -/
theorem inducedTest_atlas_flat_pure (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r)
    {j : ℤ}
    (a : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension)
    (w : EquivariantChowTest Y)
    (e : StackOver.Hom (Quot r w.source) (a.mixed (stackActionQuotientForget (Torus s)
      (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action)))
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (h : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (Y.restrictGroup ρ) (𝟙 (Y.restrictGroup ρ).action.action)) a w e)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toStackOver.X.toSchPseudofunctor)
    (U : Scheme.{u})
    (c : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (Underlying r w.source Y w.hom) t))
    (ce : IsRepresentableWith (HoldsViaSome @Etale) c)
    (cs : IsRepresentableWith (HoldsViaSome @Surjective) c) :
    Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (c.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (Underlying r w.source Y w.hom) t)))) ∧
      PureRelativeDimension (a.pair.dimension + r - s)
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (c.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (Underlying r w.source Y w.hom) t)))) ∧
      (Nonempty U → s ≤ a.pair.dimension + r) := by
  obtain ⟨E, p, i, q, fp, dp, -, ⟨hw⟩, hq, -, ⟨hd⟩⟩ := h.exists_presentation
  let Yρ := Y.restrictGroup ρ
  let Wρ := AffineEquivariantDMStack.restrictGroup ρ w.source
  let w' : Wρ.action.action ⟶ Yρ.action.action :=
    CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := w.source.action)
      (A' := Y.action) w.hom
  let qE : StackInGroupoids.Hom E.toStackOver.X (Quot r w.source).X :=
    (Underlying s E Wρ i).vcomp (Atlas r w.source).left
  obtain ⟨n⟩ := stackActionQuotientAtlasMap_natural (Torus r) w.source.stack Y.stack
    w.source.action Y.action w.hom
  have hw' : coherentActionUnderlyingMap (Torus s) Wρ.stack Wρ.action Yρ.stack Yρ.action w' =
      coherentActionUnderlyingMap (Torus r) w.source.stack w.source.action Y.stack Y.action
        w.hom :=
    coherentActionUnderlyingMap_restrictGroupHom ρ w.source.stack Y.stack w.source.action
      Y.action w.hom
  obtain ⟨c₁⟩ := coherentActionUnderlyingMap_comp_iso (Torus s) E.stack Wρ.stack Yρ.stack
    E.action Wρ.action Yρ.action i w' p (hw ≪≫ Bicategory.rightUnitor p)
  rw [hw'] at c₁
  obtain ⟨ic⟩ := presentation_chase (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (Underlying s E Wρ i) (Atlas r w.source).left (Underlying r w.source Y w.hom)
    (stackActionQuotientMap (Torus r) w.source.stack Y.stack w.source.action Y.action w.hom).left
    (Atlas r Y).left (Underlying s E Yρ p) _ n c₁ (Iso.refl _)
  have hE : ∀ {B : Scheme.{u}} (b : StackInGroupoids.Hom (schemeStack B) (Quot r w.source).X),
      ∃ (P : Scheme.{u}) (π : P ⟶ B) (x : StackInGroupoids.Hom (schemeStack P) E.toStackOver.X),
        Surjective π ∧ SmoothOfRelativeDimension s π ∧
          IsTwoCartesian x (schemeStackMap π) qE b := fun b =>
    exists_torsor_of_equivalence (Atlas s E).left q
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun X => hq (op X)) qE e
      ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun X => he (op X))
      (hd ≪≫ (Bicategory.associator (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
        (Underlying s E Wρ i) (Atlas r w.source).left e.left).symm)
      (fun b' => exists_quotientAtlas_torsor E.stack E.action b') b
  obtain ⟨m, t', hsq, -⟩ := stackActionQuotientMap_unit_isTwoCartesian (Torus r) w.source.stack
    Y.stack w.source.action Y.action w.hom
  have hF := isTwoCartesian_paste_left hsq
    (stackTwoFibreProductCartesianCell_isTwoCartesian (Underlying r w.source Y w.hom) t) rfl rfl
  exact flat_pure_of_torsor_square qE (Underlying s E Yρ p) (Atlas r Y).left _ ic hE
    (fun b => exists_quotientAtlas_torsor Y.stack Y.action b) fp dp
    (fun T' t₁ U' a' h₁ h₂ => atlas_locallyOfFiniteType E.isDM Yρ.isDM
      (coherentActionUnderlyingMap (Torus s) E.stack E.action Yρ.stack Yρ.action p) T' t₁ U' a'
      h₁ h₂)
    (t.vcomp t') _ _ hF c ce cs
    (atlas_locallyOfFiniteType w.source.isDM Y.isDM
      (coherentActionUnderlyingMap (Torus r) w.source.stack w.source.action Y.stack Y.action
        w.hom) T t U c ce cs)

/-- The map of an induced test of the restricted identity test is flat of pure relative dimension
`dim a + r - s`. -/
theorem inducedTest_flat_pure (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r)
    {j : ℤ}
    (a : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension)
    (w : EquivariantChowTest Y)
    (e : StackOver.Hom (Quot r w.source) (a.mixed (stackActionQuotientForget (Torus s)
      (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action)))
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (h : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (Y.restrictGroup ρ) (𝟙 (Y.restrictGroup ρ).action.action)) a w e) :
    IsFlatMorphismDMStacks (Underlying r w.source Y w.hom) ∧
      IsPureRelativeDimensionDMStacks (Underlying r w.source Y w.hom)
        (a.pair.dimension + r - s) :=
  ⟨fun T t U c ce cs => (inducedTest_atlas_flat_pure ρ Y a w e he h T t U c ce cs).1,
    fun T t => ⟨exists_etale_surjective_atlas_of_dm_base_change w.source.isDM Y.isDM
      (coherentActionUnderlyingMap (Torus r) w.source.stack w.source.action Y.stack Y.action
        w.hom) T t,
      fun U c ce cs => (inducedTest_atlas_flat_pure ρ Y a w e he h T t U c ce cs).2.1⟩⟩

/-- For an induced test of the restricted identity test with a geometric point, the relative
dimension `dim a + r - s` is not negative. -/
theorem inducedTest_le_dimension (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r)
    {j : ℤ}
    (a : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension)
    (w : EquivariantChowTest Y) (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
    (e : StackOver.Hom (Quot r w.source) (a.mixed (stackActionQuotientForget (Torus s)
      (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action)))
    (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence)
    (h : IsEquivariantChowInducedTest ρ
      (EquivariantChowTest.mk (Y.restrictGroup ρ) (𝟙 (Y.restrictGroup ρ).action.action)) a w e) :
    s ≤ a.pair.dimension + r := by
  obtain ⟨z⟩ := hW
  let := z.instField
  let T := Spec (CommRingCat.of z.K)
  let f := Underlying r w.source Y w.hom
  let x := (z.point.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
  let y := (f.app ⟨op T⟩).toFunctor.obj x
  let t := pointTrans Y.toStackOver.X.toSchPseudofunctor T y
  obtain ⟨U, c, ce, cs⟩ := exists_etale_surjective_atlas_of_dm_base_change w.source.isDM Y.isDM
    (coherentActionUnderlyingMap (Torus r) w.source.stack w.source.action Y.stack Y.action
      w.hom) T t
  have j : (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ y :=
    (Cat.Hom.toNatIso (Y.toStackOver.X.toSchPseudofunctor.mapId ⟨op T⟩)).app y
  have hU : Nonempty U := nonempty_of_surjective_atlas c cs
    (pointTrans (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) T ⟨x, ⟨⟨𝟙 T⟩⟩, j.symm⟩)
  exact (inducedTest_atlas_flat_pure ρ Y a w e he h T t U c ce cs).2.2 hU

end HodgeAtoms.Stack
