module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_square
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
open CategoryTheory.Bicategory

/-- The relative cotangent comparison on the test curve is invertible
by flat base change along the family of curves. -/
theorem bigJFixed_kernel_flat {M B C : StackInGroupoids.{0}}
    (p : St M ⟶ St B) (q : St C ⟶ St B)
    (hM : IsDeligneMumford M) (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) q)
    (A : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation (X := twoFibreProductStack p q) (S := C) (snd(p,q) : St (twoFibreProductStack p q) ⟶ St C)) :
    IsIso (RelativeDmCotangentDescent hM hU hB hC p snd(p,q) fst(p,q) q
      (twoFibreProductComm p q) A R).val := by
  have hr : IsRepresentableWith (fun _ _ _ => True) q := by
    refine ⟨hf.1,hf.2.1,fun T x => ?_⟩
    obtain ⟨X,_⟩ := hf.2.2 T x
    exact ⟨X,trivial⟩
  obtain ⟨_,_,_,_,h⟩ := stackCotangentFlatBaseChange (X' := twoFibreProductStack p q) hM hB hC p snd(p,q) q hr fst(p,q)
    (twoFibreProductComm p q) (Or.inr hf) (fun T => by
      have H := (stackTwoFibreProductCartesianCell p q).2.2.2.2.2 (Opposite.op T)
      let e := twoFibreProductComm p q
      let t : LocallyDiscrete (Scheme.{0})ᵒᵖ := ⟨Opposite.op T⟩
      have he : Pseudofunctor.StrongTrans.isoApp e t =
          { hom := e.hom.as.app t
            inv := e.inv.as.app t
            hom_inv_id := congrArg (fun m => m.as.app t) e.hom_inv_id
            inv_hom_id := congrArg (fun m => m.as.app t) e.inv_hom_id } :=
        Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom e t)
      unfold e t at he
      rw [he] at H
      exact (congrArg Functor.IsEquivalence H).mpr
        (CategoryTheory.Equivalence.isEquivalence_functor (CategoryTheory.Equivalence.refl (C := Limits.CategoricalPullback (p.app ⟨Opposite.op T⟩).toFunctor (q.app ⟨Opposite.op T⟩).toFunctor))))
  exact h A R _ _

end HodgeAtoms.Stack
