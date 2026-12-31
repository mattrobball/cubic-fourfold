module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import StacksFrontier.AlgebraicGeometry.Spaces.AffineBaseChangeLocal
public import Mathlib.CategoryTheory.WithTerminal.Basic
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.chart_fibre_presheaf_is_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

/-- The chart category has products of pairs, as represented by fibre products over `X`. -/
private theorem schemeObjectSite_hasBinaryProducts_child (X : AlgSpace.{u}) :
    HasBinaryProducts (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) := by
  have hDM : IsDeligneMumford (ofAlgSpace X) := algebraicSpace_isDeligneMumford X
  have : ∀ {A B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun C : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => C.object)},
      HasLimit (pair A B) := by
    intro A B
    have hW := chartFibrePresheaf_isAlgebraicSpace (ofAlgSpace X) hDM A.object B.object
    have hv := compositionRepresentableEtale _ _
      ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale A.object B.object hW)) A.object.isEtale
    -- Two scheme charts meet in a scheme: `X` has representable diagonal, so the
    -- fibre product of the charts is the pullback of two maps out of schemes.
    have : (chartFibrePresheaf A.object B.object).IsRepresentable := by
      let α : A.object.V.obj ⟶ X.obj := homOfStrongTrans A.object.v
      let β : B.object.V.obj ⟶ X.obj := homOfStrongTrans B.object.v
      let fA : yoneda.obj A.U ⟶ X.obj := A.chart.inv.hom ≫ α
      let fB : yoneda.obj B.U ⟶ X.obj := B.chart.inv.hom ≫ β
      have hfA : yoneda.relativelyRepresentable fA :=
        X.property.representableDiagonal.relativelyRepresentable fA
      obtain ⟨W, _, _, hpb⟩ := hfA fB
      exact isRepresentable_of_natIso (yoneda.obj W)
        ((HodgeAtoms.Stack.chartFibrePresheaf_isPullback A B).isoIsPullback
          (yoneda.obj A.U) (yoneda.obj B.U) hpb).symm
    let F := chartFibrePresheaf A.object B.object
    let S : Scheme.{u} := F.reprX
    let P : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun C : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => C.object) := {
      object := chartFibreObject hW hv
      U := S
      chart := {
        hom := ObjectProperty.homMk F.reprW.inv
        inv := ObjectProperty.homMk F.reprW.hom
        hom_inv_id := InducedCategory.hom_ext F.reprW.inv_hom_id
        inv_hom_id := InducedCategory.hom_ext F.reprW.hom_inv_id } }
    let p₁ : P ⟶ A := InducedCategory.homMk (chartFibreProj₁ hW hv)
    let p₂ : P ⟶ B := InducedCategory.homMk (chartFibreProj₂ hW hv)
    let incl := inducedFunctor
      (fun C : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => C.object)
    exact HasLimit.mk ⟨BinaryFan.mk p₁ p₂,
      isLimitOfReflectsOfMapIsLimit incl p₁ p₂ (by
        dsimp only [incl, p₁, p₂]
        exact chartFibreIsLimit hW hv)⟩
  exact hasBinaryProducts_of_hasLimit_pair _

/-- Adjoining a terminal object turns binary products into finite products. -/
private theorem withTerminal_hasFiniteProducts_of_hasBinaryProducts_child
    (C : Type u) [Category.{v} C] [HasBinaryProducts C] :
    HasFiniteProducts (WithTerminal C) := by
  have hbin : HasBinaryProducts (WithTerminal C) := by
    have hlim : ∀ {X Y : WithTerminal C}, HasLimit (pair X Y) := by
      intro X Y
      cases X with
      | of x =>
        cases Y with
        | of y =>
          let fan : BinaryFan (WithTerminal.of x) (WithTerminal.of y) :=
            BinaryFan.mk (WithTerminal.incl.map (prod.fst : x ⨯ y ⟶ x))
              (WithTerminal.incl.map (prod.snd : x ⨯ y ⟶ y))
          refine HasLimit.mk ⟨fan, BinaryFan.IsLimit.mk fan ?_ ?_ ?_ ?_⟩
          · intro T f g
            cases T with
            | of _ => exact prod.lift f g
            | star => exact False.elim (WithTerminal.false_of_from_star f)
          · intro T f g
            cases T with
            | of _ =>
              exact prod.lift_fst (X := x) (Y := y) (WithTerminal.down f) (WithTerminal.down g)
            | star => exact False.elim (WithTerminal.false_of_from_star f)
          · intro T f g
            cases T with
            | of _ =>
              exact prod.lift_snd (X := x) (Y := y) (WithTerminal.down f) (WithTerminal.down g)
            | star => exact False.elim (WithTerminal.false_of_from_star f)
          · intro T f g m hfst hsnd
            cases T with
            | of t =>
              apply prod.hom_ext (X := x) (Y := y) (W := t)
              · exact hfst.trans
                  (prod.lift_fst (X := x) (Y := y) (WithTerminal.down f) (WithTerminal.down g)).symm
              · exact hsnd.trans
                  (prod.lift_snd (X := x) (Y := y) (WithTerminal.down f) (WithTerminal.down g)).symm
            | star => exact False.elim (WithTerminal.false_of_from_star f)
        | star =>
          let fan : BinaryFan (WithTerminal.of x) WithTerminal.star :=
            BinaryFan.mk (𝟙 (WithTerminal.of x)) (default : WithTerminal.of x ⟶ WithTerminal.star)
          refine HasLimit.mk ⟨fan, BinaryFan.IsLimit.mk fan ?_ ?_ ?_ ?_⟩
          · exact fun {_T} f _g => f
          · exact fun f _g => Category.comp_id f
          · exact fun {T} (f : T ⟶ WithTerminal.of x) (g : T ⟶ WithTerminal.star) =>
              WithTerminal.starTerminal.hom_ext (f ≫ fan.snd) g
          · intro _T f _g m hfst _hsnd
            exact (Category.comp_id m).symm.trans hfst
      | star =>
        cases Y with
        | of y =>
          let fan : BinaryFan WithTerminal.star (WithTerminal.of y) :=
            BinaryFan.mk (default : WithTerminal.of y ⟶ WithTerminal.star) (𝟙 (WithTerminal.of y))
          refine HasLimit.mk ⟨fan, BinaryFan.IsLimit.mk fan ?_ ?_ ?_ ?_⟩
          · exact fun {_T} _f g => g
          · exact fun {T} (f : T ⟶ WithTerminal.star) (g : T ⟶ WithTerminal.of y) =>
              WithTerminal.starTerminal.hom_ext (g ≫ fan.fst) f
          · exact fun _f g => Category.comp_id g
          · intro _T _f g m _hfst hsnd
            exact (Category.comp_id m).symm.trans hsnd
        | star =>
          let s : WithTerminal C := WithTerminal.star
          let fan : BinaryFan s s := BinaryFan.mk (𝟙 s) (𝟙 s)
          refine HasLimit.mk ⟨fan, BinaryFan.IsLimit.mk fan ?_ ?_ ?_ ?_⟩
          · exact fun {T : WithTerminal C} _f _g => (default : T ⟶ s)
          · exact fun {T : WithTerminal C} (f g : T ⟶ s) =>
              WithTerminal.starTerminal.hom_ext ((default : T ⟶ s) ≫ fan.fst) f
          · exact fun {T : WithTerminal C} (f g : T ⟶ s) =>
              WithTerminal.starTerminal.hom_ext ((default : T ⟶ s) ≫ fan.snd) g
          · exact fun {T : WithTerminal C} (_f _g : T ⟶ s) (m : T ⟶ s) _hfst _hsnd =>
              WithTerminal.starTerminal.hom_ext m (default : T ⟶ s)
    exact @hasBinaryProducts_of_hasLimit_pair (WithTerminal C) _ hlim
  exact @hasFiniteProducts_of_has_binary_and_terminal (WithTerminal C) _ hbin _

/-- The étale scheme charts of an algebraic space have finite products after adjoining
a terminal object. Nonempty products are represented by the fibre products over the space. -/
@[blueprint "algebraic_space_etale_charts_finite_products_with_terminal"]
theorem schemeObjectSite_withTerminal_hasFiniteProducts (X : AlgSpace.{u}) :
    HasFiniteProducts (WithTerminal
      (InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))) := by
  let C := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
  letI : HasBinaryProducts C := schemeObjectSite_hasBinaryProducts_child X
  exact withTerminal_hasFiniteProducts_of_hasBinaryProducts_child C

end HodgeAtoms.Stack
