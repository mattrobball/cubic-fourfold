module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.two_fibre_product_space_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.rep_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.rep_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_curve_map.restriction

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

local notation "Modules" X => DifferentialStackModules X

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The map between thickened curve models induced by the pushed-out square-zero lifting
test: from the `γ`-coherence squares for the original and pushed-out tests, there is a
pullback map `c'` of thickened curves compatible with the closed-fibre immersions and with
the 2-fibre-product base-change pasting condition. -/
theorem exists_pushoutCurveMap
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (t₂ : SquareZeroLiftingTest p b)
    {T₁' : Scheme.{u}} [IsAffine T₁']
    (i₁ : t₂.T.left ⟶ T₁') (hi₁ : Thickening i₁)
    (b₁' : T₁' ⟶ S) (hb₁ : i₁ ≫ b₁' = t₂.T.hom)
    (a' : T₁' ⟶ t₂.T') (ha' : i₁ ≫ a' = t₂.i)
    (hb₀ : Cell(schemeStack T₁', schemeStack S;
      ((schemeStackMap a').vcomp t₂.h').vcomp b, schemeStackMap b₁'))
    (γ₀ : Cell(schemeStack t₂.T.left, B;
      t₂.g.left.vcomp p, (schemeStackMap i₁).vcomp ((schemeStackMap a').vcomp t₂.h'))) :
    let t₁ : SquareZeroLiftingTest p b :=
    { t₂ with
        T' := T₁'
        affineT' := ‹IsAffine T₁'›
        i := i₁
        hi := hi₁
        b' := b₁'
        hbT := hb₁
        h' := (schemeStackMap a').vcomp t₂.h'
        hb' := hb₀
        γ := γ₀ }
    (hGamma : ∀ t : SquareZeroLiftingTest p b,
      isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ
        (witnesses t).j (models t.T t.g).π (witnesses t).π' (witnesses t).sq
        (models t.T t.g).r (witnesses t).r' (models t.T t.g).eπ
        (witnesses t).eπ' (witnesses t).eC) →
    let α := @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack t₁.T').toSchPseudofunctor) (G := B.toSchPseudofunctor)) t₁.h'
    let αg : Cell(schemeStack t₁.T.left, moduli.X;
      (schemeStackMap (𝟙 t₂.T.left)).vcomp t₂.g.left, t₁.g.left) :=
      eqToIso (congrArg (fun s => s.vcomp t₂.g.left) schemeStackMap_id_eq) ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) t₂.g.left
    let ha : (𝟙 t₂.T.left) ≫ t₂.i = t₁.i ≫ a' :=
      (Category.id_comp t₂.i).trans ha'.symm
    (Bicategory.whiskerRight (B := SchPseudofunctor.{u}) αg.hom p ≫ t₁.γ.hom =
      (squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ).hom ≫
        Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap t₁.i) α.hom) →
    ∃ (c' : (witnesses t₁).X' ⟶ (witnesses t₂).X')
      (sq' : IsPullback c' (witnesses t₁).π' (witnesses t₂).π' (AlgSpace.ofScheme.map a')),
      (witnesses t₁).j ≫ c' = (witnesses t₂).j ∧
      isTwoFibreProductBaseChangeMap q t₁.h' t₂.h' a'
        (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack t₁.T').toSchPseudofunctor) (G := B.toSchPseudofunctor)) t₁.h')
        (witnesses t₁).π' (witnesses t₂).π' (witnesses t₁).r' (witnesses t₂).r'
        (witnesses t₁).eπ' (witnesses t₂).eπ' c' sq'.w := by
  intro t₁ hGamma α αg ha hγ
  let m : StableMapCurveModel y p q F t₂.T t₂.g := models t₂.T t₂.g
  let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let w₁ := witnesses t₁
  let w₂ := witnesses t₂
  exact pullbackMap_of_identityRestriction w₁.j w₂.j m.π w₁.π' w₂.π'
    (AlgSpace.ofScheme.map (𝟙 t₂.T.left)) (AlgSpace.ofScheme.map a') m.f
    (spaceRepBaseChange_id πU t₂.g.left m.π m.r m.R m.hX m.hr m.eπ)
    (spaceRepBaseChange_isPullback q a' t₂.h' w₁.π' w₂.π' w₁.r' w₂.r'
      w₁.R' w₁.hX' w₁.hr' w₂.R' w₂.hX' w₂.hr' w₁.eπ' w₂.eπ')
    (stableMapCotangentComparisonCurveModelMap y p q b F hM hU TY models witnesses hGamma
      t₁ t₂ (𝟙 t₂.T.left) a' ha αg α hγ)

end HodgeAtoms.Stack
