module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api
public import HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization
import HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization.api
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.Concepts.double_to_map_complex_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma_natural.cochain_double_map_f
public import Mathlib.Algebra.Homology.Double
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open HomologicalComplex
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The compatibility square of a two-term presentation is the cochain compatibility
square at the two-term double complex, with the all-degrees linearization and the
presentation marking. -/
theorem presentationSquare_iff_cochainPresentationCompatSquare_double
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    {action : DmStackGroupAction (S := S) (G := G) X toBase}
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd)
    (hDerivedProd : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X))
    {hDerivedTriple : HasDerivedCategory.{u + 1}
      (DifferentialStackModules (tripDom (G := G) toBase))}
    (descent : EquivariantActionGroupoidDescent S G hX action E hProd hDerivedProd
      linearization.hTriple hDerivedTriple) :
    EquivariantTwoTermLinearization.PresentationSquare S G hX linearization hDerivedProd descent ↔
      CochainPresentationCompatSquare hX action hProd linearization.hTriple descent
        ((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj
          (Arrow.mk pres.differential))
        (twoTermDoubleLinearization hX linearization)
        (twoTermDoubleLinearization_diff_eq hX linearization)
        pres.iso := by
  let P := (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let p : StackInGroupoids.Hom P X :=
    Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩
  let pTopos := inducedEtaleRingedToposMorphism p hX hProd
  let aTopos := inducedEtaleRingedToposMorphism action.smul hX hProd
  let F := dmModulePullback
    (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
    hX hProd
  let A := dmModulePullback action.smul hX hProd
  letI : F.Additive := by
    unfold F dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP pTopos).choose
  letI : A.Additive := by
    unfold A dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP aTopos).choose
  let d := Arrow.mk pres.differential
  let step : (ComplexShape.up ℤ).Rel (-1) ((-1 : ℤ) + 1) := rfl
  let distinct : (-1 : ℤ) ≠ ((-1 : ℤ) + 1) := by decide
  let Kd := HomologicalComplex.double pres.differential step
  let arrowIso : F.mapArrow.obj d ≅ A.mapArrow.obj d := by
    with_unfolding_all
      exact EquivariantTwoTermLinearization.pullbackArrowIso S G hX linearization
  letI := doubleToMapComplexIsIso F pres.differential step distinct
  letI := doubleToMapComplexIsIso A pres.differential step distinct
  let eP := asIso
    (HomologicalComplex.doubleToMapHomologicalComplex F pres.differential step distinct)
  let eA := asIso
    (HomologicalComplex.doubleToMapHomologicalComplex A pres.differential step distinct)
  let chainIso := eP.symm ≪≫
    (cochainDoubleFunctor (DifferentialStackModules P) (-1)).mapIso arrowIso ≪≫ eA
  have harrow_left : arrowIso.hom.left = linearization.linNeg.lin.hom := by
    with_unfolding_all
      simpa only [arrowIso] using
        (EquivariantTwoTermLinearization.pullbackArrowIso_hom_left (S := S) (G := G)
          (X := X) (toBase := toBase) (hX := hX) linearization)
  have harrow_right : arrowIso.hom.right = linearization.linZero.lin.hom := by
    with_unfolding_all
      simpa only [arrowIso] using
        (EquivariantTwoTermLinearization.pullbackArrowIso_hom_right (S := S) (G := G)
          (X := X) (toBase := toBase) (hX := hX) linearization)
  have heP_inv_hom :
      eP.inv.f (-1) ≫ eP.hom.f (-1) = 𝟙 (F.obj (Kd.X (-1))) := by
    have h := congrArg (fun φ :
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kd ⟶
          (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kd => φ.f (-1))
      eP.inv_hom_id
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      Functor.mapHomologicalComplex_obj_X] using h
  have heP_hom_f :
      eP.hom.f (-1) =
        (doubleXIso₀ (F.map pres.differential) step).hom ≫
          F.map (doubleXIso₀ pres.differential step).inv := by
    dsimp only [eP]
    simp only [asIso_hom, HomologicalComplex.doubleToMapHomologicalComplex_f₀]
  have hePinv :
      eP.inv.f (-1) ≫ (doubleXIso₀ (F.map pres.differential) step).hom =
        F.map (doubleXIso₀ pres.differential step).hom := by
    refine (cancel_mono (F.map (doubleXIso₀ pres.differential step).inv)).mp ?_
    calc
      (eP.inv.f (-1) ≫ (doubleXIso₀ (F.map pres.differential) step).hom) ≫
          F.map (doubleXIso₀ pres.differential step).inv
          = eP.inv.f (-1) ≫
              ((doubleXIso₀ (F.map pres.differential) step).hom ≫
                F.map (doubleXIso₀ pres.differential step).inv) := by
            rw [Category.assoc]
      _ = eP.inv.f (-1) ≫ eP.hom.f (-1) := by rw [← heP_hom_f]
      _ = 𝟙 (F.obj (Kd.X (-1))) := heP_inv_hom
      _ = F.map (doubleXIso₀ pres.differential step).hom ≫
            F.map (doubleXIso₀ pres.differential step).inv := by
            rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
  have hmid_neg :
      ((cochainDoubleFunctor (DifferentialStackModules P) (-1)).map arrowIso.hom).f (-1) =
        (doubleXIso₀ (F.map pres.differential) step).hom ≫
          linearization.linNeg.lin.hom ≫
          (doubleXIso₀ (A.map pres.differential) step).inv := by
    rw [cochainDoubleFunctor_map_f0]
    simp only [Functor.mapArrow_obj, Arrow.mk_hom, harrow_left]
    rfl
  have heA_f_neg :
      eA.hom.f (-1) =
        (doubleXIso₀ (A.map pres.differential) step).hom ≫
          A.map (doubleXIso₀ pres.differential step).inv := by
    dsimp only [eA]
    simp only [asIso_hom, HomologicalComplex.doubleToMapHomologicalComplex_f₀]
  have hchain_neg :
      chainIso.hom.f (-1) =
        F.map (doubleXIso₀ pres.differential step).hom ≫
          linearization.linNeg.lin.hom ≫
          A.map (doubleXIso₀ pres.differential step).inv := by
    dsimp only [chainIso]
    simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
      Functor.mapIso_hom]
    rw [hmid_neg, heA_f_neg]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hePinv]
  have hdX0_l :
      (doubleXIso₀ pres.differential step).hom =
        eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential)) := by
    rfl
  have hdX0_r :
      (doubleXIso₀ pres.differential step).inv =
        eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential)).symm := by
    rfl
  have hcompare_neg :
      (twoTermDoubleLinearization hX linearization (-1)).lin.hom =
        F.map (doubleXIso₀ pres.differential step).hom ≫
          linearization.linNeg.lin.hom ≫
          A.map (doubleXIso₀ pres.differential step).inv := by
    rw [twoTermDoubleLinearization_lin_hom_neg_one hX linearization]
    rw [← hdX0_l, ← hdX0_r]
  have heA_hom_f_zero :
      eA.hom.f ((-1 : ℤ) + 1) =
        (doubleXIso₁ (A.map pres.differential) step distinct).hom ≫
          A.map (doubleXIso₁ pres.differential step distinct).inv := by
    dsimp only [eA]
    simp only [asIso_hom, HomologicalComplex.doubleToMapHomologicalComplex_f₁]
  have heP_hom_f_zero :
      eP.hom.f ((-1 : ℤ) + 1) =
        (doubleXIso₁ (F.map pres.differential) step distinct).hom ≫
          F.map (doubleXIso₁ pres.differential step distinct).inv := by
    dsimp only [eP]
    simp only [asIso_hom, HomologicalComplex.doubleToMapHomologicalComplex_f₁]
  have heP_inv_hom_zero :
      eP.inv.f ((-1 : ℤ) + 1) ≫ eP.hom.f ((-1 : ℤ) + 1) =
        𝟙 (F.obj (Kd.X ((-1 : ℤ) + 1))) := by
    have h := congrArg (fun φ :
        (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kd ⟶
          (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kd =>
            φ.f ((-1 : ℤ) + 1)) eP.inv_hom_id
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      Functor.mapHomologicalComplex_obj_X] using h
  have hePinv_zero :
      eP.inv.f ((-1 : ℤ) + 1) ≫
          (doubleXIso₁ (F.map pres.differential) step distinct).hom =
        F.map (doubleXIso₁ pres.differential step distinct).hom := by
    refine (cancel_mono
      (F.map (doubleXIso₁ pres.differential step distinct).inv)).mp ?_
    calc
      (eP.inv.f ((-1 : ℤ) + 1) ≫
          (doubleXIso₁ (F.map pres.differential) step distinct).hom) ≫
          F.map (doubleXIso₁ pres.differential step distinct).inv
          = eP.inv.f ((-1 : ℤ) + 1) ≫
              ((doubleXIso₁ (F.map pres.differential) step distinct).hom ≫
                F.map (doubleXIso₁ pres.differential step distinct).inv) := by
            rw [Category.assoc]
      _ = eP.inv.f ((-1 : ℤ) + 1) ≫ eP.hom.f ((-1 : ℤ) + 1) := by
            rw [← heP_hom_f_zero]
      _ = 𝟙 (F.obj (Kd.X ((-1 : ℤ) + 1))) := heP_inv_hom_zero
      _ = F.map (doubleXIso₁ pres.differential step distinct).hom ≫
            F.map (doubleXIso₁ pres.differential step distinct).inv := by
            rw [← F.map_comp, Iso.hom_inv_id, F.map_id]
  have hmid_zero :
      ((cochainDoubleFunctor (DifferentialStackModules P) (-1)).map arrowIso.hom).f
          ((-1 : ℤ) + 1) =
        (doubleXIso₁ (F.map pres.differential) step distinct).hom ≫
          linearization.linZero.lin.hom ≫
          (doubleXIso₁ (A.map pres.differential) step distinct).inv := by
    rw [cochainDoubleFunctor_map_f1]
    simp only [Functor.mapArrow_obj, Arrow.mk_hom, harrow_right]
    rfl
  have hchain_zero :
      chainIso.hom.f ((-1 : ℤ) + 1) =
        F.map (doubleXIso₁ pres.differential step distinct).hom ≫
          linearization.linZero.lin.hom ≫
          A.map (doubleXIso₁ pres.differential step distinct).inv := by
    dsimp only [chainIso]
    simp only [Iso.trans_hom, Iso.symm_hom, HomologicalComplex.comp_f,
      Functor.mapIso_hom]
    rw [hmid_zero, heA_hom_f_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, hePinv_zero]
  have hdX1_l :
      (doubleXIso₁ pres.differential step distinct).hom =
        eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)) := by
    rfl
  have hdX1_r :
      (doubleXIso₁ pres.differential step distinct).inv =
        eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)).symm := by
    rfl
  have hcompare_zero :
      (twoTermDoubleLinearization hX linearization ((-1 : ℤ) + 1)).lin.hom =
        F.map (doubleXIso₁ pres.differential step distinct).hom ≫
          linearization.linZero.lin.hom ≫
          A.map (doubleXIso₁ pres.differential step distinct).inv := by
    rw [twoTermDoubleLinearization_lin_hom_sub_one hX linearization]
    rw [← hdX1_l, ← hdX1_r]
  have hzero : ∀ n : ℤ, n ≠ -1 → n ≠ ((-1 : ℤ) + 1) →
      chainIso.hom.f n = (twoTermDoubleLinearization hX linearization n).lin.hom := by
    intro n hn hn0
    have hzK : IsZero (Kd.X n) :=
      isZero_double_X pres.differential step n hn hn0
    have hzF : IsZero (F.obj (Kd.X n)) := Functor.map_isZero F hzK
    exact hzF.eq_of_src _ _
  have hmap :
      chainIso.hom =
        ({ f := fun n => (twoTermDoubleLinearization hX linearization n).lin.hom
           comm' := fun i j hij => by
             have hj : j = i + 1 := by
               change i + 1 = j at hij
               exact hij.symm
             subst hj
             exact (twoTermDoubleLinearization_diff_eq hX linearization i).symm } :
          (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kd ⟶
            (A.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kd) := by
    apply HomologicalComplex.hom_ext
    intro n
    change chainIso.hom.f n = (twoTermDoubleLinearization hX linearization n).lin.hom
    by_cases hn : n = -1
    · subst hn
      rw [hchain_neg, hcompare_neg]
    · by_cases hn1 : n = ((-1 : ℤ) + 1)
      · subst hn1
        rw [hchain_zero, hcompare_zero]
      · exact hzero n hn hn1
  rw [EquivariantTwoTermLinearization.PresentationSquare_iff,
      CochainPresentationCompatSquare_iff]
  dsimp only
  with_unfolding_all
    dsimp only [chainIso, eP, eA, arrowIso, F, A, d, Kd, step, distinct] at hmap
    unfold dmModulePullback at hmap
    rw [hmap]
    unfold dmModulePullback cochainDoubleFunctor
    exact Iff.rfl

end HodgeAtoms

