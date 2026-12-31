module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution_helpers
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare.api
public import HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
import HodgeAtoms.Nodes.Concepts.double_to_map_complex_is_iso
public import Mathlib.Algebra.Homology.Double
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import TauCeti.Algebra.Homology.HomologicalComplex.Double

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory ZeroObject

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

variable {S : Scheme.{u}} {G : Over S} [GrpObj G]
variable {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
variable {action : DmStackGroupAction (S := S) (G := G) X toBase}

/-- The linearization isomorphism of a cast linearization is the conjugation of the
original one by the canonical identifications of the pullbacks. -/
theorem dmStackModuleLinearizationCast_lin_hom
    (hX : IsDeligneMumford X)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    {M M' : DifferentialStackModules X} (h : M = M')
    (l : DmStackModuleLinearization S G hX action hProd hTriple M) :
    (dmStackModuleLinearizationCast hX hProd hTriple h l).lin.hom =
      (dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
          (S := S) (G := G) ⟨X, toBase⟩) hX hProd).map (eqToHom h.symm) ≫ l.lin.hom ≫
        (dmModulePullback action.smul hX hProd).map (eqToHom h) := by
  rfl

/-- In degree `-1`, the all-degrees linearization is the degree `-1` linearization,
conjugated by the identifications of the double complex terms. -/
theorem twoTermDoubleLinearization_neg_one
    (hX : IsDeligneMumford X)
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    twoTermDoubleLinearization hX linearization (-1) =
      dmStackModuleLinearizationCast hX hProd linearization.hTriple
        (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential)).symm
        linearization.linNeg := by
  unfold twoTermDoubleLinearization
  rfl

/-- In degree `-1 + 1 = 0`, the all-degrees linearization is the degree `0` linearization,
conjugated by the identifications of the double complex terms. -/
theorem twoTermDoubleLinearization_sub_one
    (hX : IsDeligneMumford X)
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    twoTermDoubleLinearization hX linearization ((-1 : ℤ) + 1) =
      dmStackModuleLinearizationCast hX hProd linearization.hTriple
        (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)).symm
        linearization.linZero := by
  unfold twoTermDoubleLinearization
  rfl

/-- The linearization isomorphism of the all-degrees linearization in degree `-1`,
unfolded as a conjugation of the degree `-1` linearization. -/
theorem twoTermDoubleLinearization_lin_hom_neg_one
    (hX : IsDeligneMumford X)
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    (twoTermDoubleLinearization hX linearization (-1)).lin.hom =
      (dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
          (S := S) (G := G) ⟨X, toBase⟩) hX hProd).map
          (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential))) ≫
        linearization.linNeg.lin.hom ≫
      (dmModulePullback action.smul hX hProd).map
          (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential)).symm) := by
  rw [twoTermDoubleLinearization_neg_one, dmStackModuleLinearizationCast_lin_hom]

/-- The linearization isomorphism of the all-degrees linearization in degree `0`,
unfolded as a conjugation of the degree `0` linearization. -/
theorem twoTermDoubleLinearization_lin_hom_sub_one
    (hX : IsDeligneMumford X)
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    (twoTermDoubleLinearization hX linearization ((-1 : ℤ) + 1)).lin.hom =
      (dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
          (S := S) (G := G) ⟨X, toBase⟩) hX hProd).map
          (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential))) ≫
        linearization.linZero.lin.hom ≫
      (dmModulePullback action.smul hX hProd).map
          (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)).symm) := by
  rw [twoTermDoubleLinearization_sub_one, dmStackModuleLinearizationCast_lin_hom]

/-- The all-degrees linearization is intertwined with the differential of the two-term
double complex, in the sense required by `CochainPresentationCompatSquare`. -/
theorem twoTermDoubleLinearization_diff_eq
    (hX : IsDeligneMumford X)
    {E : DerivedCategory (DifferentialStackModules X)}
    {pres : GlobalTwoTermPresentation X hX E}
    {hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X}
    (linearization : EquivariantTwoTermLinearization S G hX action E pres hProd) :
    ∀ n : ℤ,
      (dmModulePullback
          (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
          hX hProd).map
          (((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj
            (Arrow.mk pres.differential)).d n (n + 1)) ≫
          (twoTermDoubleLinearization hX linearization (n + 1)).lin.hom =
        (twoTermDoubleLinearization hX linearization n).lin.hom ≫
          (dmModulePullback action.smul hX hProd).map
            (((cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj
              (Arrow.mk pres.differential)).d n (n + 1)) := by
  intro n
  have hFAdd : (dmModulePullback
      (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).Additive := by
    unfold dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism
        (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
        hX hProd)).choose
  have hAAdd : (dmModulePullback action.smul hX hProd).Additive := by
    unfold dmModulePullback
    exact (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism action.smul hX hProd)).choose
  letI := hFAdd
  letI := hAAdd
  set K := (cochainDoubleFunctor (DifferentialStackModules X) (-1)).obj (Arrow.mk pres.differential)
    with hK
  by_cases h : n = -1
  · subst h
    rw [cochainDoubleFunctor_obj_d (-1) (Arrow.mk pres.differential),
        twoTermDoubleLinearization_lin_hom_neg_one hX linearization,
        twoTermDoubleLinearization_lin_hom_sub_one hX linearization,
        Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
    have hFuseR :
        (dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
            (S := S) (G := G) ⟨X, toBase⟩) hX hProd).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)).symm) ≫
          (dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
            (S := S) (G := G) ⟨X, toBase⟩) hX hProd).map
            (eqToHom (cochainDoubleFunctor_obj_X_right (-1)
            (Arrow.mk pres.differential))) =
          𝟙 _ := by
      rw [← Functor.map_comp, eqToHom_trans,
        show (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)).symm.trans
            (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)) = rfl from
          Subsingleton.elim _ _,
        eqToHom_refl]
      exact CategoryTheory.Functor.map_id _ _
    have hFuseL :
        (dmModulePullback action.smul hX hProd).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential)).symm) ≫
          (dmModulePullback action.smul hX hProd).map
            (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential))) =
          𝟙 _ := by
      rw [← Functor.map_comp, eqToHom_trans,
        show (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential)).symm.trans
            (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential)) = rfl from
          Subsingleton.elim _ _,
        eqToHom_refl]
      exact CategoryTheory.Functor.map_id _ _
    simp only [← Category.assoc]
    rw [cancel_mono (dmModulePullback action.smul hX hProd |>.map
          (eqToHom (cochainDoubleFunctor_obj_X_right (-1) (Arrow.mk pres.differential)).symm))]
    simp only [Category.assoc]
    rw [cancel_epi ((dmModulePullback (Stack.groupSchemeActionProjectionPseudofunctor
          (S := S) (G := G) ⟨X, toBase⟩) hX hProd).map
          (eqToHom (cochainDoubleFunctor_obj_X_left (-1) (Arrow.mk pres.differential))))]
    conv_lhs => arg 2; rw [← Category.assoc, hFuseR]
    conv_rhs => arg 2; rw [← Category.assoc, hFuseL]
    exact linearization.lin_differential
  · have hd0 : K.d n (n + 1) = 0 := by
      rw [hK]
      show (HomologicalComplex.double pres.differential (c := ComplexShape.up ℤ)
          (i₀ := -1) (i₁ := (-1 : ℤ) + 1) rfl).d n (n + 1) = 0
      exact double_d_eq_zero₀ _ _ _ _ h
    rw [hd0]
    simp only [Functor.map_zero, zero_comp, comp_zero]

end HodgeAtoms
