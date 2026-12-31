module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalChartRefinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Abstract bicategorical coherence for a lift of a base 2-cell through an equivalence
with a 2-fibre product. -/
theorem refinement_bicat_coheres {B : Type*} [Bicategory B]
    {VC UC X' S' VB UB P : B}
    {f' : X' ⟶ S'} {uBase : UB ⟶ S'} {vBase : VB ⟶ S'}
    {uCurve : UC ⟶ X'} {vCurve : VC ⟶ X'}
    {uFam : UC ⟶ UB} {vFam : VC ⟶ VB}
    {k : VC ⟶ UC} {m' : VB ⟶ UB}
    {eU : UC ⟶ P} {L : VC ⟶ P} {π₁ : P ⟶ X'} {π₂ : P ⟶ UB}
    (κ : π₁ ≫ f' ≅ π₂ ≫ uBase)
    (cU : uCurve ≫ f' ≅ uFam ≫ uBase)
    (cV : vCurve ≫ f' ≅ vFam ≫ vBase)
    (bCell : m' ≫ uBase ≅ vBase)
    (eU_fst : eU ≫ π₁ ≅ uCurve) (eU_snd : eU ≫ π₂ ≅ uFam)
    (L_fst : L ≫ π₁ ≅ vCurve) (L_snd : L ≫ π₂ ≅ vFam ≫ m')
    (e_k : k ≫ eU ≅ L)
    (heU : eU_fst.hom ▷ f' ≫ cU.hom =
      (α_ eU π₁ f').hom ≫ eU ◁ κ.hom ≫ (α_ eU π₂ uBase).inv ≫ eU_snd.hom ▷ uBase)
    (hL : L_fst.hom ▷ f' ≫ cV.hom ≫ vFam ◁ bCell.inv ≫ (α_ vFam m' uBase).inv =
      (α_ L π₁ f').hom ≫ L ◁ κ.hom ≫ (α_ L π₂ uBase).inv ≫ L_snd.hom ▷ uBase)
    {cCell : k ≫ uCurve ≅ vCurve}
    {fCell : k ≫ uFam ≅ vFam ≫ m'}
    (hcurve : cCell.hom =
      k ◁ eU_fst.inv ≫ (α_ k eU π₁).inv ≫ e_k.hom ▷ π₁ ≫ L_fst.hom)
    (hfam : fCell.hom =
      k ◁ eU_snd.inv ≫ (α_ k eU π₂).inv ≫ e_k.hom ▷ π₂ ≫ L_snd.hom) :
    cCell.hom ▷ f' ≫ cV.hom =
      Bicategory.rightAdjointSquare.hcomp cU.hom fCell.hom ≫ vFam ◁ bCell.hom := by
  have hcU : cU.hom = eU_fst.inv ▷ f' ≫ (α_ eU π₁ f').hom ≫ eU ◁ κ.hom ≫
      (α_ eU π₂ uBase).inv ≫ eU_snd.hom ▷ uBase := by
    rw [← heU, ← Bicategory.comp_whiskerRight_assoc, Iso.inv_hom_id,
      Bicategory.id_whiskerRight, Category.id_comp]
  apply (cancel_mono (vFam ◁ bCell.inv)).mp
  apply (cancel_mono ((α_ vFam m' uBase).inv)).mp
  simp only [Category.assoc]
  rw [← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, Bicategory.whiskerLeft_id,
    Category.id_comp]
  unfold Bicategory.rightAdjointSquare.hcomp
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hcurve, hfam, hcU]
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
  rw [hL]
  have hslide : (e_k.hom ▷ π₁) ▷ f' ≫ (α_ L π₁ f').hom ≫ L ◁ κ.hom ≫ (α_ L π₂ uBase).inv =
      (α_ (k ≫ eU) π₁ f').hom ≫ (k ≫ eU) ◁ κ.hom ≫ (α_ (k ≫ eU) π₂ uBase).inv ≫
        (e_k.hom ▷ π₂) ▷ uBase := by
    rw [Bicategory.associator_naturality_left_assoc,
      ← Bicategory.whisker_exchange_assoc,
      Bicategory.associator_inv_naturality_left]
  rw [reassoc_of% hslide]
  have hcancel_snd : k ◁ (eU_snd.hom ▷ uBase) ≫ (α_ k uFam uBase).inv ≫
      (k ◁ eU_snd.inv) ▷ uBase = (α_ k (eU ≫ π₂) uBase).inv := by
    rw [Bicategory.associator_inv_naturality_middle_assoc,
      ← Bicategory.comp_whiskerRight, ← Bicategory.whiskerLeft_comp,
      Iso.hom_inv_id, Bicategory.whiskerLeft_id, Bicategory.id_whiskerRight, Category.comp_id]
  have hleft_fst : (k ◁ eU_fst.inv) ▷ f' ≫ (α_ k eU π₁).inv ▷ f' ≫ (α_ (k ≫ eU) π₁ f').hom =
      (α_ k uCurve f').hom ≫ k ◁ (eU_fst.inv ▷ f') ≫ k ◁ (α_ eU π₁ f').hom ≫
        (α_ k eU (π₁ ≫ f')).inv := by
    rw [← Bicategory.associator_naturality_middle_assoc]
    congr 1
    have hp : (α_ k (eU ≫ π₁) f').hom ≫ k ◁ (α_ eU π₁ f').hom ≫ (α_ k eU (π₁ ≫ f')).inv =
        (α_ k eU π₁).inv ▷ f' ≫ (α_ (k ≫ eU) π₁ f').hom := by
      bicategory
    exact hp.symm
  have hκ_assoc : (α_ k eU (π₁ ≫ f')).inv ≫ (k ≫ eU) ◁ κ.hom ≫ (α_ (k ≫ eU) π₂ uBase).inv =
      k ◁ (eU ◁ κ.hom) ≫ k ◁ (α_ eU π₂ uBase).inv ≫ (α_ k (eU ≫ π₂) uBase).inv ≫
        (α_ k eU π₂).inv ▷ uBase := by
    rw [← Bicategory.associator_inv_naturality_right_assoc]
    have hp2 : (α_ k eU (π₂ ≫ uBase)).inv ≫ (α_ (k ≫ eU) π₂ uBase).inv =
        k ◁ (α_ eU π₂ uBase).inv ≫ (α_ k (eU ≫ π₂) uBase).inv ≫ (α_ k eU π₂).inv ▷ uBase := by
      bicategory
    rw [hp2]
  calc
    (k ◁ eU_fst.inv) ▷ f' ≫ (α_ k eU π₁).inv ▷ f' ≫ (α_ (k ≫ eU) π₁ f').hom ≫
        (k ≫ eU) ◁ κ.hom ≫ (α_ (k ≫ eU) π₂ uBase).inv ≫
        (e_k.hom ▷ π₂) ▷ uBase ≫ L_snd.hom ▷ uBase
      = ((k ◁ eU_fst.inv) ▷ f' ≫ (α_ k eU π₁).inv ▷ f' ≫ (α_ (k ≫ eU) π₁ f').hom) ≫
        ((k ≫ eU) ◁ κ.hom ≫ (α_ (k ≫ eU) π₂ uBase).inv) ≫
        ((e_k.hom ▷ π₂) ▷ uBase ≫ L_snd.hom ▷ uBase) := by simp only [Category.assoc]
    _ = ((α_ k uCurve f').hom ≫ k ◁ (eU_fst.inv ▷ f') ≫ k ◁ (α_ eU π₁ f').hom) ≫
        ((α_ k eU (π₁ ≫ f')).inv ≫ (k ≫ eU) ◁ κ.hom ≫ (α_ (k ≫ eU) π₂ uBase).inv) ≫
        ((e_k.hom ▷ π₂) ▷ uBase ≫ L_snd.hom ▷ uBase) := by
          rw [hleft_fst]; simp only [Category.assoc]
    _ = ((α_ k uCurve f').hom ≫ k ◁ (eU_fst.inv ▷ f') ≫ k ◁ (α_ eU π₁ f').hom) ≫
        (k ◁ (eU ◁ κ.hom) ≫ k ◁ (α_ eU π₂ uBase).inv ≫ (α_ k (eU ≫ π₂) uBase).inv ≫
          (α_ k eU π₂).inv ▷ uBase) ≫
        ((e_k.hom ▷ π₂) ▷ uBase ≫ L_snd.hom ▷ uBase) := by rw [hκ_assoc]
    _ = (α_ k uCurve f').hom ≫ k ◁ (eU_fst.inv ▷ f') ≫ k ◁ (α_ eU π₁ f').hom ≫
        k ◁ (eU ◁ κ.hom) ≫ k ◁ (α_ eU π₂ uBase).inv ≫
        (k ◁ (eU_snd.hom ▷ uBase) ≫ (α_ k uFam uBase).inv ≫ (k ◁ eU_snd.inv) ▷ uBase) ≫
        (α_ k eU π₂).inv ▷ uBase ≫ (e_k.hom ▷ π₂) ▷ uBase ≫ L_snd.hom ▷ uBase := by
          rw [hcancel_snd]; simp only [Category.assoc]
    _ = _ := by simp only [Category.assoc]

/-- For a scheme square presenting the base change of f and a nodal chart, the pasted coherence of maps to the chart evaluates on each scheme point to the corresponding equality of arrows in the base stack. -/
theorem refinement_coheres_pt_of_square {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U : NodalSchemeChart f)
    {B₀ C₀ : Scheme.{u}} {p₀ : C₀ ⟶ B₀}
    {a₀ : StackInGroupoids.Hom (schemeStack B₀) S}
    {k₀ : StackInGroupoids.Hom (schemeStack C₀) X}
    (sq₀ : @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _
      (schemeStack C₀).toSchPseudofunctor f a₀ k₀ (schemeStackMap p₀))
    (m : B₀ ⟶ U.base) (k : C₀ ⟶ U.curve) (hw : k ≫ U.family = p₀ ≫ m)
    (baseCell : Cell(schemeStack B₀, S; (schemeStackMap m).vcomp U.toBase, a₀))
    (curveCell : Cell(schemeStack C₀, X; (schemeStackMap k).vcomp U.toCurve, k₀))
    (famCell : Cell(schemeStack C₀, schemeStack U.base;
      (schemeStackMap k).vcomp (schemeStackMap U.family),
      (schemeStackMap p₀).vcomp (schemeStackMap m)))
    (hcoh : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f).hom ≫
        (cartesianSquareCell sq₀).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell U.cartesian).hom famCell.hom ≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap p₀) baseCell).hom)
    (T : Scheme.{u}) (c : T ⟶ C₀) :
    (f.app ⟨op T⟩).toFunctor.map
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp curveCell ⟨op T⟩)).app
          (ULift.up (Discrete.mk c))).hom ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell sq₀)
        ⟨op T⟩)).app (ULift.up (Discrete.mk c))).hom =
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell U.cartesian)
        ⟨op T⟩)).app (ULift.up (Discrete.mk (c ≫ k)))).hom ≫
      (U.toBase.app ⟨op T⟩).toFunctor.map
        (eqToHom (congrArg (fun g : T ⟶ U.base => ULift.up (Discrete.mk g))
          (show (c ≫ k) ≫ U.family = (c ≫ p₀) ≫ m by
            rw [Category.assoc, hw, Category.assoc]))) ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op T⟩)).app
        (ULift.up (Discrete.mk (c ≫ p₀)))).hom := by
  have hpt := congrArg
    (fun μ => (μ.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk c))) hcoh
  have hfam_pt :
      (famCell.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk c)) =
        eqToHom (congrArg (fun g : T ⟶ U.base => ULift.up (Discrete.mk g))
          (show (c ≫ k) ≫ U.family = (c ≫ p₀) ≫ m by
            rw [Category.assoc, hw, Category.assoc])) :=
    Discrete.hom_eq
  dsimp only [Bicategory.rightAdjointSquare.hcomp, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom] at hpt
  change (f.app ⟨op T⟩).toFunctor.map
        ((curveCell.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk c))) ≫
      ((cartesianSquareCell sq₀).hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk c)) =
    (𝟙 _ ≫ (((cartesianSquareCell U.cartesian).hom.as.app ⟨op T⟩).toNatTrans.app
        (ULift.up (Discrete.mk (c ≫ k))) ≫
      (𝟙 _ ≫ ((U.toBase.app ⟨op T⟩).toFunctor.map
          ((famCell.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk c))) ≫
        𝟙 _)))) ≫
      (baseCell.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (c ≫ p₀))) at hpt
  simp only [Category.id_comp, Category.comp_id, hfam_pt] at hpt
  simpa only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
    Category.assoc] using hpt

/-- Pointwise evaluation of the pasted-square coherence equation at a test scheme `T` and
morphism `c : T ⟶ V.curve`. -/
theorem refinement_coheres_pt {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U V : NodalSchemeChart f)
    (m : V.base ⟶ U.base) (k : V.curve ⟶ U.curve) (hw : k ≫ U.family = V.family ≫ m)
    (baseCell : Cell(schemeStack V.base, S; (schemeStackMap m).vcomp U.toBase, V.toBase))
    (curveCell : Cell(schemeStack V.curve, X; (schemeStackMap k).vcomp U.toCurve, V.toCurve))
    (famCell : Cell(schemeStack V.curve, schemeStack U.base;
      (schemeStackMap k).vcomp (schemeStackMap U.family),
      (schemeStackMap V.family).vcomp (schemeStackMap m)))
    (hcoh : (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f).hom ≫
        (cartesianSquareCell V.cartesian).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell U.cartesian).hom famCell.hom ≫
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap V.family) baseCell).hom)
    (T : Scheme.{u}) (c : T ⟶ V.curve) :
    (f.app ⟨op T⟩).toFunctor.map
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp curveCell ⟨op T⟩)).app
          (ULift.up (Discrete.mk c))).hom ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V.cartesian)
        ⟨op T⟩)).app (ULift.up (Discrete.mk c))).hom =
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell U.cartesian)
        ⟨op T⟩)).app (ULift.up (Discrete.mk (c ≫ k)))).hom ≫
      (U.toBase.app ⟨op T⟩).toFunctor.map
        (eqToHom (congrArg (fun g : T ⟶ U.base => ULift.up (Discrete.mk g))
          (show (c ≫ k) ≫ U.family = (c ≫ V.family) ≫ m by
            rw [Category.assoc, hw, Category.assoc]))) ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op T⟩)).app
        (ULift.up (Discrete.mk (c ≫ V.family)))).hom := by
  exact refinement_coheres_pt_of_square U V.cartesian m k hw baseCell curveCell famCell hcoh T c

/-- Given a scheme square presenting the base change of f and a nodal chart, compatible maps of bases and curves with the pointwise pasted coherence make the family square a pullback of schemes. -/
theorem nodalChart_isPullback_of_square {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U : NodalSchemeChart f)
    {B₀ C₀ : Scheme.{u}} {p₀ : C₀ ⟶ B₀}
    {a₀ : StackInGroupoids.Hom (schemeStack B₀) S}
    {k₀ : StackInGroupoids.Hom (schemeStack C₀) X}
    (sq₀ : @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _
      (schemeStack C₀).toSchPseudofunctor f a₀ k₀ (schemeStackMap p₀))
    (m : B₀ ⟶ U.base) (k : C₀ ⟶ U.curve) (hw : k ≫ U.family = p₀ ≫ m)
    (baseCell : Cell(schemeStack B₀, S; (schemeStackMap m).vcomp U.toBase, a₀))
    (curveCell : Cell(schemeStack C₀, X; (schemeStackMap k).vcomp U.toCurve, k₀))
    (hcoh_pt : ∀ (T : Scheme.{u}) (c : T ⟶ C₀),
      (f.app ⟨op T⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp curveCell ⟨op T⟩)).app
            (ULift.up (Discrete.mk c))).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell sq₀)
          ⟨op T⟩)).app (ULift.up (Discrete.mk c))).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell U.cartesian)
          ⟨op T⟩)).app (ULift.up (Discrete.mk (c ≫ k)))).hom ≫
        (U.toBase.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (fun g : T ⟶ U.base => ULift.up (Discrete.mk g))
            (show (c ≫ k) ≫ U.family = (c ≫ p₀) ≫ m by
              rw [Category.assoc, hw, Category.assoc]))) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op T⟩)).app
          (ULift.up (Discrete.mk (c ≫ p₀)))).hom) :
    IsPullback k p₀ U.family m := by
  let cU : U.toCurve ≫ f ≅ schemeStackMap U.family ≫ U.toBase := cartesianSquareCell U.cartesian
  let cV : k₀ ≫ f ≅ schemeStackMap p₀ ≫ a₀ := cartesianSquareCell sq₀
  have hcU_eq : U.cartesian.comm = cU := (cartesianSquareCell_eq_comm U.cartesian).symm
  have hcV_eq : sq₀.comm = cV := (cartesianSquareCell_eq_comm sq₀).symm
  let objVOf (s : PullbackCone U.family m) :
      CategoricalPullback (f.app ⟨op s.pt⟩).toFunctor (a₀.app ⟨op s.pt⟩).toFunctor :=
    let i₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).app
      (ULift.up (Discrete.mk s.fst))
    let i₂ := eqToIso (congrArg
      (fun g : s.pt ⟶ U.base => (U.toBase.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk g)))
      s.condition)
    let i₃ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).app
      (ULift.up (Discrete.mk s.snd))
    ⟨(U.toCurve.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk s.fst)),
      ULift.up (Discrete.mk s.snd), i₁ ≪≫ i₂ ≪≫ i₃⟩
  let ΦVOf (T : Scheme.{u}) :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (f.app ⟨op T⟩).toFunctor (a₀.app ⟨op T⟩).toFunctor
      ((schemeStack C₀).toSchPseudofunctor.obj ⟨op T⟩)).obj
      ⟨(k₀.app ⟨op T⟩).toFunctor,
        ((schemeStackMap p₀).app ⟨op T⟩).toFunctor,
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cV ⟨op T⟩)⟩
  have hEqVOf (T : Scheme.{u}) : (ΦVOf T).IsEquivalence :=
    isEquivalence_of_twoCartesianSquareAt cV sq₀ hcV_eq (op T)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => letI := hEqVOf s.pt; ((ΦVOf s.pt).objPreimage (objVOf s)).down.as) ?_ ?_ ?_)
  · intro s
    have := hEqVOf s.pt
    have hEqU := isEquivalence_of_twoCartesianSquareAt cU U.cartesian hcU_eq (op s.pt)
    let ΦU := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
      (f.app ⟨op s.pt⟩).toFunctor (U.toBase.app ⟨op s.pt⟩).toFunctor
      ((schemeStack U.curve).toSchPseudofunctor.obj ⟨op s.pt⟩)).obj
      ⟨(U.toCurve.app ⟨op s.pt⟩).toFunctor,
        ((schemeStackMap U.family).app ⟨op s.pt⟩).toFunctor,
        Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)⟩
    let c : s.pt ⟶ C₀ := ((ΦVOf s.pt).objPreimage (objVOf s)).down.as
    let eObjV : (ΦVOf s.pt).obj (ULift.up (Discrete.mk c)) ≅ objVOf s :=
      (ΦVOf s.pt).objObjPreimageIso (objVOf s)
    have hc_snd : c ≫ p₀ = s.snd := hom_eq (yoneda.obj B₀) eObjV.hom.snd
    have hck_fam : (c ≫ k) ≫ U.family = s.fst ≫ U.family := by
      rw [Category.assoc, hw, ← Category.assoc, hc_snd, s.condition]
    let eCurve := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp curveCell ⟨op s.pt⟩)).app
      (ULift.up (Discrete.mk c))
    let eL : (U.toCurve.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk (c ≫ k))) ≅
        (U.toCurve.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk s.fst)) :=
      eCurve ≪≫ (CategoricalPullback.π₁ _ _).mapIso eObjV
    let eR : (ULift.up (Discrete.mk ((c ≫ k) ≫ U.family)) :
          (schemeStack U.base).toSchPseudofunctor.obj ⟨op s.pt⟩) ≅
        ULift.up (Discrete.mk (s.fst ≫ U.family)) :=
      eqToIso (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g)) hck_fam)
    let i₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).app
      (ULift.up (Discrete.mk s.fst))
    let i₂ := eqToIso (congrArg
      (fun g : s.pt ⟶ U.base => (U.toBase.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk g)))
      s.condition)
    let i₃ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).app
      (ULift.up (Discrete.mk s.snd))
    have hcoh_pt' :
        (f.app ⟨op s.pt⟩).toFunctor.map eL.hom ≫ i₁.hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk (c ≫ k)))).hom ≫
          (U.toBase.app ⟨op s.pt⟩).toFunctor.map eR.hom := by
      apply (cancel_mono i₂.hom).mp
      apply (cancel_mono i₃.hom).mp
      simp only [eL, Iso.trans_hom, CategoryTheory.Functor.map_comp, Category.assoc]
      have hwV : (f.app ⟨op s.pt⟩).toFunctor.map eObjV.hom.fst ≫ (i₁.hom ≫ i₂.hom ≫ i₃.hom) =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cV ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk c))).hom ≫
            (a₀.app ⟨op s.pt⟩).toFunctor.map eObjV.hom.snd := eObjV.hom.w
      change (f.app ⟨op s.pt⟩).toFunctor.map eCurve.hom ≫
          (f.app ⟨op s.pt⟩).toFunctor.map eObjV.hom.fst ≫ i₁.hom ≫ i₂.hom ≫ i₃.hom = _
      have hcoh_c := hcoh_pt s.pt c
      change (f.app ⟨op s.pt⟩).toFunctor.map eCurve.hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cV ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk c))).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk (c ≫ k)))).hom ≫
          (U.toBase.app ⟨op s.pt⟩).toFunctor.map
            (eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g))
              (show (c ≫ k) ≫ U.family = (c ≫ p₀) ≫ m by
                rw [Category.assoc, hw, Category.assoc]))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk (c ≫ p₀)))).hom at hcoh_c
      rw [hwV, ← Category.assoc, hcoh_c]
      have hnat_b :=
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).hom.naturality
          eObjV.hom.snd).symm
      change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).app
          (ULift.up (Discrete.mk (c ≫ p₀)))).hom ≫
          (a₀.app ⟨op s.pt⟩).toFunctor.map eObjV.hom.snd =
        (U.toBase.app ⟨op s.pt⟩).toFunctor.map (((schemeStackMap m).app ⟨op s.pt⟩).toFunctor.map
          eObjV.hom.snd) ≫ i₃.hom at hnat_b
      simp only [Category.assoc]
      rw [hnat_b]
      have hcompU :
          (U.toBase.app ⟨op s.pt⟩).toFunctor.map
              (eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g))
                (show (c ≫ k) ≫ U.family = (c ≫ p₀) ≫ m by
                  rw [Category.assoc, hw, Category.assoc]))) ≫
            (U.toBase.app ⟨op s.pt⟩).toFunctor.map
              (((schemeStackMap m).app ⟨op s.pt⟩).toFunctor.map eObjV.hom.snd) =
            (U.toBase.app ⟨op s.pt⟩).toFunctor.map eR.hom ≫ i₂.hom := by
        have hi₂ : i₂.hom = (U.toBase.app ⟨op s.pt⟩).toFunctor.map
            (eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g)) s.condition)) :=
          (eqToHom_map (U.toBase.app ⟨op s.pt⟩).toFunctor
            (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g)) s.condition)).symm
        rw [hi₂, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg (U.toBase.app ⟨op s.pt⟩).toFunctor.map Discrete.hom_eq
      rw [← Category.assoc _ _ i₃.hom, hcompU, Category.assoc]
    let homU : ΦU.obj (ULift.up (Discrete.mk (c ≫ k))) ⟶ ΦU.obj (ULift.up (Discrete.mk s.fst)) :=
      ⟨eL.hom, eR.hom, hcoh_pt'⟩
    exact hom_eq (yoneda.obj U.curve) (ΦU.preimage homU)
  · intro s
    have := hEqVOf s.pt
    exact hom_eq (yoneda.obj B₀) ((ΦVOf s.pt).objObjPreimageIso (objVOf s)).hom.snd
  · intro s c' hc'1 hc'2
    have := hEqVOf s.pt
    let c : s.pt ⟶ C₀ := ((ΦVOf s.pt).objPreimage (objVOf s)).down.as
    let eObjV : (ΦVOf s.pt).obj (ULift.up (Discrete.mk c)) ≅ objVOf s :=
      (ΦVOf s.pt).objObjPreimageIso (objVOf s)
    let eCurve := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp curveCell ⟨op s.pt⟩)).app
      (ULift.up (Discrete.mk c'))
    let eFst : (k₀.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk c')) ≅
        (U.toCurve.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk s.fst)) :=
      eCurve.symm ≪≫ eqToIso (congrArg
        (fun g : s.pt ⟶ U.curve => (U.toCurve.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk g)))
        hc'1)
    let eSnd : (ULift.up (Discrete.mk (c' ≫ p₀)) :
          (schemeStack B₀).toSchPseudofunctor.obj ⟨op s.pt⟩) ≅
        ULift.up (Discrete.mk s.snd) :=
      eqToIso (congrArg (fun g : s.pt ⟶ B₀ => ULift.up (Discrete.mk g)) hc'2)
    let i₁ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).app
      (ULift.up (Discrete.mk s.fst))
    let i₂ := eqToIso (congrArg
      (fun g : s.pt ⟶ U.base => (U.toBase.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk g)))
      s.condition)
    let i₃ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).app
      (ULift.up (Discrete.mk s.snd))
    have hw' : (f.app ⟨op s.pt⟩).toFunctor.map eFst.hom ≫ (i₁.hom ≫ i₂.hom ≫ i₃.hom) =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cV ⟨op s.pt⟩)).app
          (ULift.up (Discrete.mk c'))).hom ≫
        (a₀.app ⟨op s.pt⟩).toFunctor.map eSnd.hom := by
      apply (cancel_epi ((f.app ⟨op s.pt⟩).toFunctor.map eCurve.hom)).mp
      simp only [eFst, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp, Category.assoc]
      rw [← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.id_comp]
      have hcoh_c' := hcoh_pt s.pt c'
      change (f.app ⟨op s.pt⟩).toFunctor.map eCurve.hom ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cV ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk c'))).hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk (c' ≫ k)))).hom ≫
          (U.toBase.app ⟨op s.pt⟩).toFunctor.map
            (eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g))
              (show (c' ≫ k) ≫ U.family = (c' ≫ p₀) ≫ m by
                rw [Category.assoc, hw, Category.assoc]))) ≫
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk (c' ≫ p₀)))).hom at hcoh_c'
      rw [← Category.assoc _ _ ((a₀.app ⟨op s.pt⟩).toFunctor.map eSnd.hom), hcoh_c']
      have hnat_b :=
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).hom.naturality
          eSnd.hom).symm
      change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op s.pt⟩)).app
          (ULift.up (Discrete.mk (c' ≫ p₀)))).hom ≫
          (a₀.app ⟨op s.pt⟩).toFunctor.map eSnd.hom =
        (U.toBase.app ⟨op s.pt⟩).toFunctor.map (((schemeStackMap m).app ⟨op s.pt⟩).toFunctor.map
          eSnd.hom) ≫ i₃.hom at hnat_b
      have hL_eq :
          (f.app ⟨op s.pt⟩).toFunctor.map (eqToIso (congrArg
            (fun g : s.pt ⟶ U.curve => (U.toCurve.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk g)))
            hc'1)).hom ≫ i₁.hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk (c' ≫ k)))).hom ≫
            (U.toBase.app ⟨op s.pt⟩).toFunctor.map
              (eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g))
                (congrArg (· ≫ U.family) hc'1))) := by
        have hn := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).hom.naturality
          (eqToHom (congrArg (fun g : s.pt ⟶ U.curve => ULift.up (Discrete.mk g)) hc'1))
        have hmap1 : (U.toCurve.app ⟨op s.pt⟩).toFunctor.map
            (eqToHom (congrArg (fun g : s.pt ⟶ U.curve => ULift.up (Discrete.mk g)) hc'1)) =
            (eqToIso (congrArg (fun g : s.pt ⟶ U.curve =>
              (U.toCurve.app ⟨op s.pt⟩).toFunctor.obj (ULift.up (Discrete.mk g))) hc'1)).hom :=
          eqToHom_map (U.toCurve.app ⟨op s.pt⟩).toFunctor _
        have hmap2 : ((schemeStackMap U.family).app ⟨op s.pt⟩).toFunctor.map
            (eqToHom (congrArg (fun g : s.pt ⟶ U.curve => ULift.up (Discrete.mk g)) hc'1)) =
            eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g))
              (congrArg (· ≫ U.family) hc'1)) := Discrete.hom_eq
        change (f.app ⟨op s.pt⟩).toFunctor.map ((U.toCurve.app ⟨op s.pt⟩).toFunctor.map
            (eqToHom (congrArg (fun g : s.pt ⟶ U.curve => ULift.up (Discrete.mk g)) hc'1))) ≫
            i₁.hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cU ⟨op s.pt⟩)).app
            (ULift.up (Discrete.mk (c' ≫ k)))).hom ≫
            (U.toBase.app ⟨op s.pt⟩).toFunctor.map
              (((schemeStackMap U.family).app ⟨op s.pt⟩).toFunctor.map
                (eqToHom (congrArg (fun g : s.pt ⟶ U.curve => ULift.up (Discrete.mk g)) hc'1))) at hn
        rw [hmap1, hmap2] at hn
        exact hn
      rw [← Category.assoc _ i₁.hom, hL_eq]
      simp only [Category.assoc]
      rw [hnat_b]
      have hcompU :
          (U.toBase.app ⟨op s.pt⟩).toFunctor.map
              (eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g))
                (congrArg (· ≫ U.family) hc'1))) ≫ i₂.hom =
            (U.toBase.app ⟨op s.pt⟩).toFunctor.map
              (eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g))
                (show (c' ≫ k) ≫ U.family = (c' ≫ p₀) ≫ m by
                  rw [Category.assoc, hw, Category.assoc]))) ≫
            (U.toBase.app ⟨op s.pt⟩).toFunctor.map
              (((schemeStackMap m).app ⟨op s.pt⟩).toFunctor.map eSnd.hom) := by
        have hi₂ : i₂.hom = (U.toBase.app ⟨op s.pt⟩).toFunctor.map
            (eqToHom (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g)) s.condition)) :=
          (eqToHom_map (U.toBase.app ⟨op s.pt⟩).toFunctor
            (congrArg (fun g : s.pt ⟶ U.base => ULift.up (Discrete.mk g)) s.condition)).symm
        rw [hi₂, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
        exact congrArg (U.toBase.app ⟨op s.pt⟩).toFunctor.map Discrete.hom_eq
      rw [← Category.assoc _ i₂.hom, hcompU, Category.assoc]
    let homV : (ΦVOf s.pt).obj (ULift.up (Discrete.mk c')) ⟶ objVOf s :=
      ⟨eFst.hom, eSnd.hom, hw'⟩
    exact hom_eq (yoneda.obj C₀) ((ΦVOf s.pt).preimage (homV ≫ eObjV.inv))

/-- Cancellation of 2-cartesian squares for two nodal scheme charts: if `k ≫ U.family = V.family ≫ m`
and the 2-cells `curveCell` and `baseCell` satisfy the pointwise pasted coherence, then the
scheme square `(k, V.family, U.family, m)` is Cartesian. -/
theorem refinement_isPullback {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U V : NodalSchemeChart f)
    (m : V.base ⟶ U.base) (k : V.curve ⟶ U.curve) (hw : k ≫ U.family = V.family ≫ m)
    (baseCell : Cell(schemeStack V.base, S; (schemeStackMap m).vcomp U.toBase, V.toBase))
    (curveCell : Cell(schemeStack V.curve, X; (schemeStackMap k).vcomp U.toCurve, V.toCurve))
    (hcoh_pt : ∀ (T : Scheme.{u}) (c : T ⟶ V.curve),
      (f.app ⟨op T⟩).toFunctor.map
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp curveCell ⟨op T⟩)).app
            (ULift.up (Discrete.mk c))).hom ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell V.cartesian)
          ⟨op T⟩)).app (ULift.up (Discrete.mk c))).hom =
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (cartesianSquareCell U.cartesian)
          ⟨op T⟩)).app (ULift.up (Discrete.mk (c ≫ k)))).hom ≫
        (U.toBase.app ⟨op T⟩).toFunctor.map
          (eqToHom (congrArg (fun g : T ⟶ U.base => ULift.up (Discrete.mk g))
            (show (c ≫ k) ≫ U.family = (c ≫ V.family) ≫ m by
              rw [Category.assoc, hw, Category.assoc]))) ≫
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp baseCell ⟨op T⟩)).app
          (ULift.up (Discrete.mk (c ≫ V.family)))).hom) :
    IsPullback k V.family U.family m := by
  exact nodalChart_isPullback_of_square U V.cartesian m k hw baseCell curveCell hcoh_pt

/-- Given a scheme square presenting the base change of f, a map of its base to a nodal chart base with a comparison over the target stack lifts to a map of curves with cartesian family square and compatible curve comparison. -/
theorem exists_nodalChartLift_of_square {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U : NodalSchemeChart f)
    {B₀ C₀ : Scheme.{u}} {p₀ : C₀ ⟶ B₀}
    {a₀ : StackInGroupoids.Hom (schemeStack B₀) S}
    {k₀ : StackInGroupoids.Hom (schemeStack C₀) X}
    (sq₀ : @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _
      (schemeStack C₀).toSchPseudofunctor f a₀ k₀ (schemeStackMap p₀))
    (m : B₀ ⟶ U.base)
    (baseCell : Cell(schemeStack B₀, S; (schemeStackMap m).vcomp U.toBase, a₀)) :
    ∃ (k : C₀ ⟶ U.curve) (sq : IsPullback k p₀ U.family m)
      (curveCell : Cell(schemeStack C₀, X; (schemeStackMap k).vcomp U.toCurve, k₀)),
      let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell U.cartesian).hom (schemeNodalSquareCell sq).hom
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
          cartesianSquareCell sq₀ =
        (@asIso _ _ _ _ pasted
          (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
            (cartesianSquareCell U.cartesian).hom (schemeNodalSquareCell sq).hom)) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap p₀) baseCell := by
  let f' : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor := f
  let uBase : (schemeStack U.base).toSchPseudofunctor ⟶ S.toSchPseudofunctor := U.toBase
  let vBase : (schemeStack B₀).toSchPseudofunctor ⟶ S.toSchPseudofunctor := a₀
  let uCurve : (schemeStack U.curve).toSchPseudofunctor ⟶ X.toSchPseudofunctor := U.toCurve
  let vCurve : (schemeStack C₀).toSchPseudofunctor ⟶ X.toSchPseudofunctor := k₀
  let uFam : (schemeStack U.curve).toSchPseudofunctor ⟶ (schemeStack U.base).toSchPseudofunctor :=
    schemeStackMap U.family
  let vFam : (schemeStack C₀).toSchPseudofunctor ⟶ (schemeStack B₀).toSchPseudofunctor :=
    schemeStackMap p₀
  let m' : (schemeStack B₀).toSchPseudofunctor ⟶ (schemeStack U.base).toSchPseudofunctor :=
    schemeStackMap m
  let cU : uCurve ≫ f' ≅ uFam ≫ uBase := cartesianSquareCell U.cartesian
  let cV : vCurve ≫ f' ≅ vFam ≫ vBase := cartesianSquareCell sq₀
  let baseCell' : m' ≫ uBase ≅ vBase := baseCell
  have hcU_eq : U.cartesian.comm = cU := (cartesianSquareCell_eq_comm U.cartesian).symm
  let eU : (schemeStack U.curve).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f' uBase :=
    twoFibreProductLift.{u, u + 1, u, u + 1} f' uBase uCurve uFam cU
  have heU_app : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (eU.app b).toFunctor.IsEquivalence := by
    intro b
    have h := twoCartesianSquareAt_lift_app_isEquivalence U.cartesian.square uCurve uFam
      U.cartesian.apex_eq U.cartesian.fst_heq U.cartesian.snd_heq b
    have hcomm : (TwoCartesianSquareAt.mk U.cartesian.square U.cartesian.apex_eq
        U.cartesian.fst_heq U.cartesian.snd_heq).comm = cU := by
      rw [TwoCartesianSquareAt.mk_eq]
      exact hcU_eq
    simpa only [eU, hcomm] using h
  let E_U := CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eU
  let θ : vCurve ≫ f' ≅ (vFam ≫ m') ≫ uBase :=
    cV ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) vFam baseCell'.symm ≪≫
      (α_ vFam m' uBase).symm
  let L : (schemeStack C₀).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} f' uBase :=
    twoFibreProductLift.{u, u + 1, u, u + 1} f' uBase vCurve (vFam ≫ m') θ
  have hcomp : ∃ k : C₀ ⟶ U.curve,
      (schemeStackMap k : (schemeStack C₀).toSchPseudofunctor ⟶
        (schemeStack U.curve).toSchPseudofunctor) = L ≫ E_U.inv := by
    obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap (L ≫ E_U.inv)
    refine ⟨yoneda.preimage α, ?_⟩
    rw [HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
    exact hα.symm
  obtain ⟨k, hk⟩ := hcomp
  let k' : (schemeStack C₀).toSchPseudofunctor ⟶ (schemeStack U.curve).toSchPseudofunctor :=
    schemeStackMap k
  let e_k : k' ≫ eU ≅ L :=
    eqToIso (congrArg (· ≫ eU) hk) ≪≫ α_ L E_U.inv eU ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) L E_U.counit ≪≫ ρ_ L
  let π₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' uBase
  let π₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' uBase
  let eU_fst := twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} f' uBase uCurve uFam cU
  let eU_snd := twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} f' uBase uCurve uFam cU
  let L_fst := twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} f' uBase vCurve (vFam ≫ m') θ
  let L_snd := twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} f' uBase vCurve (vFam ≫ m') θ
  let curveCell : k' ≫ uCurve ≅ vCurve :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k' eU_fst.symm ≪≫
      (α_ k' eU π₁).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e_k π₁ ≪≫ L_fst
  let famCell : k' ≫ uFam ≅ vFam ≫ m' :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k' eU_snd.symm ≪≫
      (α_ k' eU π₂).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e_k π₂ ≪≫ L_snd
  have hw : k ≫ U.family = p₀ ≫ m := by
    have hpt := hom_eq (yoneda.obj U.base)
      ((famCell.hom.as.app ⟨op C₀⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 C₀))))
    change (𝟙 C₀ ≫ k) ≫ U.family = (𝟙 C₀ ≫ p₀) ≫ m at hpt
    simpa [Category.id_comp] using hpt
  have hcurve_eq : curveCell.hom =
      k' ◁ eU_fst.inv ≫ (α_ k' eU π₁).inv ≫ e_k.hom ▷ π₁ ≫ L_fst.hom := by
    simp only [curveCell, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom]
  have hfam_eq' : famCell.hom =
      k' ◁ eU_snd.inv ≫ (α_ k' eU π₂).inv ≫ e_k.hom ▷ π₂ ≫ L_snd.hom := by
    simp only [famCell, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom]
  have hL_comm : L_fst.hom ▷ f' ≫ cV.hom ≫ vFam ◁ baseCell'.inv ≫ (α_ vFam m' uBase).inv =
      (α_ L π₁ f').hom ≫ L ◁ (twoFibreProductComm.{u, u + 1} f' uBase).hom ≫
        (α_ L π₂ uBase).inv ≫ L_snd.hom ▷ uBase := by
    have h := twoFibreProductLift_comm.{u, u + 1, u, u + 1} f' uBase vCurve (vFam ≫ m') θ
    simpa only [θ, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Category.assoc] using h
  have hcoh : curveCell.hom ▷ f' ≫ cV.hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u}) cU.hom famCell.hom ≫
      vFam ◁ baseCell'.hom :=
    refinement_bicat_coheres (B := SchPseudofunctor.{u})
      (twoFibreProductComm.{u, u + 1} f' uBase) cU cV baseCell'
      eU_fst eU_snd L_fst L_snd e_k
      (twoFibreProductLift_comm.{u, u + 1, u, u + 1} f' uBase uCurve uFam cU)
      hL_comm hcurve_eq hfam_eq'
  have hsq : IsPullback k p₀ U.family m :=
    nodalChart_isPullback_of_square U sq₀ m k hw baseCell curveCell
      (refinement_coheres_pt_of_square U sq₀ m k hw baseCell curveCell famCell hcoh)
  refine ⟨k, hsq, curveCell, ?_⟩
  apply Iso.ext
  simp only [Iso.trans_hom, asIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom]
  have hfam_eq : famCell.hom = (schemeNodalSquareCell hsq).hom :=
    (subsingleton_strongTrans_hom_schemeStack (C := C₀) (T := U.base) _ _).elim _ _
  rw [← hfam_eq]
  exact hcoh

/-- Given two nodal scheme charts `U` and `V` for `f`, any base morphism `m : V.base ⟶ U.base`
together with an invertible 2-cell `baseCell : (schemeStackMap m).vcomp U.toBase ≅ V.toBase`
lifts to a full `NodalChartRefinement U V` with `baseMap = m` and `baseCell = baseCell`. -/
theorem exists_nodalChartRefinement_of_baseMap {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} (U V : NodalSchemeChart f)
    (m : V.base ⟶ U.base)
    (baseCell : Cell(schemeStack V.base, S; (schemeStackMap m).vcomp U.toBase, V.toBase)) :
    ∃ (k : V.curve ⟶ U.curve) (sq : IsPullback k V.family U.family m)
      (curveCell : Cell(schemeStack V.curve, X; (schemeStackMap k).vcomp U.toCurve, V.toCurve)),
      let pasted := Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{u})
        (cartesianSquareCell U.cartesian).hom (schemeNodalSquareCell sq).hom
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
          cartesianSquareCell V.cartesian =
        (@asIso _ _ _ _ pasted
          (HodgeAtoms.Stack.isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{u})
            (cartesianSquareCell U.cartesian).hom (schemeNodalSquareCell sq).hom)) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap V.family) baseCell := by
  exact exists_nodalChartLift_of_square U V.cartesian m baseCell

end HodgeAtoms
