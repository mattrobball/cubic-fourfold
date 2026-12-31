module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartEquiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.fibre_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.equivariant_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.exists_equivariant_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.isEquivalence_of_restriction_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.equivariantIso_of_underlying
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

/- The composition cell of represented stacks, written as in the normal-sheaf local model. -/
set_option quotPrecheck false in
local notation "mapComp" =>
  (fun {V W Y : Scheme.{0}} (f : V ⟶ W) (g : W ⟶ Y) =>
    (eqToIso (congrArg (HodgeAtoms.Stack.ofPresheafHom) (yoneda.map_comp f g)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp (yoneda.map f) (yoneda.map g) :
      (show (schemeStack V).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor
        from HodgeAtoms.schemeStackMap (f ≫ g)) ≅
        HodgeAtoms.schemeStackMap f ≫ HodgeAtoms.schemeStackMap g))

/- The map of relative spectra over `h` given by a module map `h^* E ⟶ E'`. -/
set_option quotPrecheck false in
local notation "specMap" h:arg E:arg E':arg f:arg =>
  (((relativeSpecSymmetricAlgebraAddGrp _).map
      (Quiver.Hom.op (show (QuasicoherentSheaf.pullback h).obj E ⟶ E' from
        ⟨(QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f⟩))).hom.hom.left ≫
    (relativeSpecSymmetricAlgebraPullbackFst h E).left)

open HodgeAtoms.Cones
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false in
theorem equivariantChartFactorization
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX)
    {c' c : RelativeConeEmbeddingChart p} (k : NormalSheafChartChange p mapComp c' c)
    (g : (model.quotient c').X.toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor)
    (e : (model.equivariant c').φ ≫ normalFibreRestriction model.projection
          c.toSource c'.toSource k.ambient.chartMap k.sourceCell.symm ≅
          g ≫ (model.equivariant c).φ) :
    ∃ route : EquivariantMorphism (model.quotientAction c')
          (model.action.pullback c'.toSource (schemeStackMap (model.ground c'))
            (model.baseOver c')),
        Nonempty (NormalChartEquivariantTransitionFactorization model.action
          c.toSource c'.toSource (schemeStackMap k.ambient.chartMap)
          (schemeStackMap (model.ground c)) (schemeStackMap (model.ground c'))
          (model.baseOver c) (model.baseOver c') k.sourceCell
          (model.quotientAction c) (model.quotientAction c') (model.equivariant c) g route) ∧
        Nonempty (EquivariantIso route (model.equivariant c'))  := by
  let a := model.equivariant c
  let b := model.equivariant c'
  let R := normalFibreRestriction model.projection c.toSource c'.toSource
    k.ambient.chartMap k.sourceCell.symm
  obtain ⟨L, ⟨sq⟩⟩ := exists_equivariant_restriction (X := X) (N := model.normal) (Z := (model.quotient c).X) k.ambient.chartMap k.sourceCell
    (model.baseOver c) (model.baseOver c') model.action (model.quotientAction c) a
  have ha : a.φ = (model.equivalence c).hom := model.equivariantEquivalence c
  have hA : ∀ T, (a.φ.app T).toFunctor.IsEquivalence := by
    rw [ha]
    exact fun T => Bicategory.Equivalence.isEquivalence_hom_app (model.equivalence c) T
  have hL : ∀ T : Scheme.{0}, (L.φ.app ⟨op T⟩).toFunctor.IsEquivalence :=
    isEquivalence_of_restriction_square (X := X) (N := model.normal) (Z := (model.quotient c).X) k.ambient.chartMap k.sourceCell a.φ a.overX
      hA L.φ L.overX sq
  obtain ⟨I, _, counit, _⟩ := L.exists_inverse
  let lift := b.comp I
  have t : lift.φ ≫ L.φ ≅ b.φ :=
    whiskerRightIso (eqToIso (b.comp_φ I)) L.φ ≪≫ Bicategory.associator b.φ I.φ L.φ ≪≫
      whiskerLeftIso b.φ counit ≪≫ Bicategory.rightUnitor b.φ
  obtain ⟨route, hr, hi⟩ := equivariantIso_of_underlying b _ t
  refine ⟨route, ⟨⟨lift, L, ?_, ?_, hr⟩⟩, hi⟩
  · let F := TauCeti.Stack.twoFiberProduct.fst.{1,0} (model.quotient c).toBase
      (schemeStackMap k.ambient.chartMap)
    have w : (lift.φ ≫ F) ≫ a.φ ≅ g ≫ a.φ :=
      Bicategory.associator lift.φ F a.φ ≪≫ whiskerLeftIso lift.φ sq.symm ≪≫ (Bicategory.associator lift.φ L.φ R).symm ≪≫
        whiskerRightIso t R ≪≫ e
    rw [ha] at w
    let E := model.equivalence c
    exact (Bicategory.rightUnitor _).symm ≪≫ whiskerLeftIso _ E.unit ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      whiskerRightIso w E.inv ≪≫ Bicategory.associator _ _ _ ≪≫ whiskerLeftIso g E.unit.symm ≪≫ Bicategory.rightUnitor g
  · let P := TauCeti.Stack.twoFiberProduct.fst.{1,0} model.projection c.toSource
    let Q := TauCeti.Stack.twoFiberProduct.fst.{1,0} model.projection c'.toSource
    have fst : R ≫ P ≅ Q := TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _
    exact whiskerLeftIso L.φ fst.symm ≪≫ (Bicategory.associator L.φ R P).symm ≪≫
      whiskerRightIso sq P ≪≫ Bicategory.associator _ _ _

end CotangentLocal
end HodgeAtoms.Stack
