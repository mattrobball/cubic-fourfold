module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_spec
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)
open Stacks.Deformation (AlgebraExtension)
open HodgeAtoms.Nodes.«def».c.square_zero_thickening (IsSquareZeroThickening)

theorem affineObstruction_extension_terminal
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) [IsAffine U]
    (J : ModuleCat.{u} R)
    {A : Sheaf (etaleTopology (schemeStack U).toSchPseudofunctor) CommRingCat.{u+1}}
    {φ : A ⟶ structureSheafCommRing (schemeStack U).toSchPseudofunctor}
    (E : AlgebraExtension.{u+1,u+1,u+1} φ ((SheafOfModules.restrictScalars
      (structureSheafComparison (schemeStack U)).hom).obj
        ((etaleAssociatedModuleFunctor R U eU).obj J)))
    (hs : Function.Surjective (E.reduction.hom.app (op (I(U)))).hom) :
    ∃ (V : Scheme.{u}) (_ : IsAffine V) (j : U ⟶ V), IsSquareZeroThickening j ∧
      ∃ e : Γ(V, ⊤) ≃+* E.extension.obj.obj (op (I(U))),
        ∀ x : Γ(V, ⊤), schemeEtaleRingEquiv U (𝟙 U) (j.appTop x) =
          (E.reduction.hom.app (op (I(U)))).hom (e x) := by
  let T := op (I(U))
  let M := (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom).obj
    ((etaleAssociatedModuleFunctor R U eU).obj J)
  obtain ⟨m, -⟩ := (affineCoefficient_terminal_sections R U eU J).2
  let w := schemeEtaleRingEquiv U (𝟙 U)
  let O := structureSheafCommRing (schemeStack U).toSchPseudofunctor
  have : Small.{u} (O.obj.obj T) := small_of_injective w.symm.injective
  have : Small.{u} (M.val.obj T) := small_of_injective m.symm.injective
  obtain ⟨B, ⟨e⟩⟩ := affineObstruction_extension_small.{u+1,u+1,u+1,u} E T
  let f := (w.symm.toRingHom.comp (E.reduction.hom.app T).hom).comp e.toRingHom
  have hf : Function.Surjective f :=
    w.symm.surjective.comp (hs.comp e.surjective)
  have h2 : RingHom.ker f ^ 2 = ⊥ := by
    rw [pow_two, eq_bot_iff, Ideal.mul_le]
    intro x hx y hy
    have h : ∀ b ∈ RingHom.ker f, e b ∈ RingHom.ker (E.reduction.hom.app T).hom := by
      intro b hb
      rw [RingHom.mem_ker]
      apply w.symm.injective
      rw [map_zero]
      exact RingHom.mem_ker.mp hb
    have hz := E.squareZero T
    rw [pow_two, eq_bot_iff, Ideal.mul_le] at hz
    rw [Ideal.mem_bot]
    apply e.injective
    rw [map_mul, map_zero]
    exact Ideal.mem_bot.mp (hz _ (h x hx) _ (h y hy))
  obtain ⟨j, hj, he⟩ := affineObstruction_extension_spec U B B Γ(U, ⊤)
    (RingEquiv.refl _) (RingEquiv.refl _) f hf h2
  refine ⟨Spec B, inferInstance, j, hj,
    (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv.trans e, ?_⟩
  intro x
  exact (congrArg w (show j.appTop x = f ((Scheme.ΓSpecIso B).hom x) from he x)).trans
    (w.apply_symm_apply _)

end HodgeAtoms.Stack
