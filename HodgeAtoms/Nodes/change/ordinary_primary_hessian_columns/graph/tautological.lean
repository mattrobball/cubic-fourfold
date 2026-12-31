module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1a_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_reindex.equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_families_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.pullback_equivalence
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.curve_comparison.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.api

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/-- The action on the two factors of the tautological curve preserves
the comma isomorphism and the graphs of the markings. -/
theorem exists_relabel_tautologicalCurve
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let rSlice := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun S η hη => degreeStableMapProperty_reindex Y n β (T := S) η σ hη)
    ∃ rho : (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y n β).1,
      (∀ a, ((rho.app a).toFunctor).IsEquivalence) ∧
      Nonempty (rho ≫ (tautologicalCurve Y n β).2 ≅
        (tautologicalCurve Y n β).2 ≫ liftStrongTrans.{1} rSlice) ∧
      ∀ j : Fin n, Nonempty (universalSections Y n β (σ j) ≫ rho ≅
        liftStrongTrans.{1} rSlice ≫ universalSections Y n β j) := by
  let := degreeStableMapProperty_isClosed Y n β
  let S : Scheme.{0} := Spec (.of ℂ)
  let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
    (Over.forget S).op.toPseudofunctor
  let q := degreeForgetfulMorphism Y n β
  let piUniv :=
    Pseudofunctor.StrongTrans.vcomp
      (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver S))
      (markedCurveStackLiftToFamilies n S)
  let rSliceOf (τ : Equiv.Perm (Fin n)) :=
    markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) τ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η τ hη)
  let RfamOf (τ : Equiv.Perm (Fin n)) :=
    abs.whiskerLeft (markedCurveFamiliesReindex.{0} n τ)
  let RcurOf (τ : Equiv.Perm (Fin n)) :=
    liftStrongTrans.{1} (abs.whiskerLeft (curvePseudofunctorReindex.{0} n τ))
  let mkEq (τ : Equiv.Perm (Fin n)) := (reindex_forgetful_cell Y.structureMap n (degreeStableMapProperty Y n β) τ (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η τ hη)).choose
  let mkEpi (τ : Equiv.Perm (Fin n)) := (reindex_projection_cell n τ).choose
  let fst := TauCeti.Stack.twoFiberProduct.fst.{0, 1, 0, 1} q piUniv
  let snd := TauCeti.Stack.twoFiberProduct.snd.{0, 1, 0, 1} q piUniv
  let buildE (τ : Equiv.Perm (Fin n)) :
      (fst ≫ liftStrongTrans.{1} (rSliceOf τ)) ≫ q ≅ (snd ≫ RcurOf τ) ≫ piUniv :=
    (α_ fst (liftStrongTrans.{1} (rSliceOf τ)) q) ≪≫
    Bicategory.whiskerLeftIso fst (mkEq τ) ≪≫
    (α_ fst q (RfamOf τ)).symm ≪≫
    Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso q piUniv) (RfamOf τ) ≪≫
    (α_ snd piUniv (RfamOf τ)) ≪≫
    Bicategory.whiskerLeftIso snd (mkEpi τ).symm ≪≫
    (α_ snd (RcurOf τ) piUniv).symm
  let rhoOf (τ : Equiv.Perm (Fin n)) :
      (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y n β).1 :=
    TauCeti.Stack.twoFiberProduct.lift q piUniv
      (fst ≫ liftStrongTrans.{1} (rSliceOf τ)) (snd ≫ RcurOf τ) (buildE τ)
  have liftEquiv {C : Type 1} [Category.{0} C] (F : C ⥤ C) [F.IsEquivalence] :
      ((ULiftHom.down : ULiftHom.{1} C ⥤ C) ⋙ F ⋙ (ULiftHom.up : C ⥤ ULiftHom.{1} C)).IsEquivalence := by
    let e : CategoryTheory.Equivalence C (ULiftHom.{1} C) := ULiftHom.equiv
    exact (e.symm.trans (F.asEquivalence.trans e)).isEquivalence_functor
  refine ⟨rhoOf σ, ?_, ?_, ?_⟩

  · intro a
    apply twoFiberProduct_reindex_isEquivalence q piUniv
      (liftStrongTrans.{1} (rSliceOf σ)) (RcurOf σ) (RfamOf σ) (mkEq σ) (mkEpi σ) a
    · haveI : ((rSliceOf σ).app a).toFunctor.IsEquivalence :=
        markedMapReindexSlice_isEquivalence Y.structureMap n (degreeStableMapProperty Y n β) σ
          (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη)
          (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ.symm hη)
          a.as.unop
      exact liftEquiv ((rSliceOf σ).app a).toFunctor
    · have := curvePseudofunctorReindex_app_isEquivalence n σ (abs.obj a)
      exact liftEquiv ((curvePseudofunctorReindex n σ).app (abs.obj a)).toFunctor
    · have : ((RfamOf σ).app a).toFunctor.IsEquivalence :=
        markedCurveFamiliesReindex_isEquivalence n σ a.as.unop.left
      exact CategoryTheory.Functor.FullyFaithful.ofFullyFaithful _
  · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst q piUniv
      (fst ≫ liftStrongTrans.{1} (rSliceOf σ)) (snd ≫ RcurOf σ) (buildE σ)⟩
  · intro j
    refine tautologicalCurve_section_relabel Y n β (σ j) j
      (liftStrongTrans.{1} (rSliceOf σ)) (snd ≫ RcurOf σ) (buildE σ) ?_
    exact reindex_section_point Y n β σ j

end HodgeAtoms.Stack
