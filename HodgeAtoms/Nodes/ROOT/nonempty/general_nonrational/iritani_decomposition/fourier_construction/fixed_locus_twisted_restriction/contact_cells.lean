module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cell_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.contact_power

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.witness_label
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms
local notation "M" => Pseudofunctor.CoGrothendieck.map
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

attribute [local irreducible] stackActionQuotientSlicePresentation stackActionQuotientAtlasMap
set_option backward.isDefEq.respectTransparency false in
/-- A common period for each presentation gives one on the labelled atlas. -/
theorem bigJFixed_period_cells (F : FppfSliceStack S) :
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    let P := stackActionQuotient T F A
    ∀ (K : StackFiniteLocallyFreeModule P.X),
    let U := Over.mk (𝟙 S)
    ∀ (x : F.val.obj ⟨op U⟩),
    let R := stackActionQuotientSlicePresentation T F A
    let π := (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj T))).toPseudofunctor
    let D := (Over.forget S).op.toPseudofunctor
    (∀ (r : A.action ⟶ π.comp R.1),
    IsTorsorQuotientCoconeEvaluationId T F
      ⟨R.1,stackActionQuotient_isStack T F A _ _ R.2.property⟩ A r (𝟙 _) →
    ∀ {j : R.1 ⟶ D.comp P.X.toSchPseudofunctor},
    IsSliceInclusion.{1,0,0,1} R.1 j →
    ∃ m : ℕ, m ≠ 0 ∧ ∀ (g : U ⟶ (T).X) s, (fun t => K.carrier.val.map
      (bigJFixed_label_loop U x g (Y := P.X.toSchPseudofunctor) (r ≫ π.whiskerLeft j)).op t)^[m] s = s) →
    ∀ w : StackActionQuotientLabelledCellWitness T F T (Iso.refl T)
      (groupSchemeActionProjectionPseudofunctor (T).X (StackOver.ofSlice F.val F.property.1 F.property.2))
      (trivialDmStackGroupAction T F).smul rfl rfl,
    let b := (inclFibre (F := F.val) S (𝟙 S)).obj x
    ∃ m : ℕ, m ≠ 0 ∧ ∀ a l s, (fun t => K.carrier.val.map
      ((Pseudofunctor.CoGrothendieck.ι P.X.toSchPseudofunctor S).map
        (labelledCellArrow F T (Iso.refl T) w S b a l)).op t)^[m] s = s := by
  intro A P K U x R π D hpow w b
  have hr := witness_evaluationId T F T (Iso.refl T) _ _ rfl rfl
    (stackActionQuotient_isStack T F A _ _ R.2.property) w
  obtain ⟨j,hj⟩ := exists_isSliceInclusion R.1
  obtain ⟨m,hm,h⟩ := hpow w.quotient hr hj
  exact ⟨m,hm,bigJFixed_cell_power T F w hj K U x m h⟩

set_option backward.isDefEq.respectTransparency false in
/-- A common period on all labelled cells at an infinite-contact marking. -/
theorem bigJFixed_contact_cells (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i : Fin n) :
    let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    ∀ (F : FppfSliceStack S),
    let A := trivialCoherentAction (yonedaGrp.obj T) F.val
    ∀ (α : A.action ⟶ X.action.action),
    let P := stackActionQuotient T F A
    let Q := stackActionQuotient T X.stack X.action
    let q := (stackActionQuotientMap T F X.stack A X.action α).left
    ∀ (L : StackFiniteLocallyFreeModule Q.X), IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) i L →
    let K := stackFiniteLocallyFree_pullback (Z := P.X) (Y := Q.X) q L
    let U := Over.mk (𝟙 S)
    ∀ (x : F.val.obj ⟨op U⟩),
    let v := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let ξ : MarkedMapObject Y.over.hom (𝟙 S) n := ((α.app ⟨v⟩).toFunctor.obj x).obj
    ∀ (I : Y.over.left.IdealSheafData),
    Over.homMk I.subschemeι rfl ∈
      (fixedPointFunctor (T).X Y.over).obj (op (Over.mk (I.subschemeι ≫ Y.over.hom))) →
    ((I.comap (ξ.of.obj.map ≫ Limits.pullback.fst Y.over.hom (𝟙 S))).stalkIdeal
      (ξ.of.obj.curve.marking i (IsLocalRing.closedPoint ℂ)) = ⊥) →
    ∀ w : StackActionQuotientLabelledCellWitness T F T (Iso.refl T)
      (groupSchemeActionProjectionPseudofunctor (T).X (StackOver.ofSlice F.val F.property.1 F.property.2))
      (trivialDmStackGroupAction T F).smul rfl rfl,
    let b := (inclFibre (F := F.val) S (𝟙 S)).obj x
    ∃ m : ℕ, m ≠ 0 ∧ ∀ a l s, (fun t => K.carrier.val.map
      ((Pseudofunctor.CoGrothendieck.ι P.X.toSchPseudofunctor S).map
        (labelledCellArrow F T (Iso.refl T) w S b a l)).op t)^[m] s = s := by
  intro X F A α P Q q L hL K U x v ξ I hI hi
  refine bigJFixed_period_cells F K x ?_
  intro r hr j hj
  exact bigJFixed_contact_power Y hT n β i F α r hr hj L hL x I hI hi
end HodgeAtoms
