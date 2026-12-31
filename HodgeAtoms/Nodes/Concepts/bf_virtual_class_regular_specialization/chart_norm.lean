module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.parameter_norm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normal_model
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisorIntegral
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section
open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- On a common smooth affine refinement the residue norms computed on any
of the normalized charts give the same value at each height-one point. -/
theorem regularSpecialization_chartNorm {K : Type} [Field K]
    (C : CommRingCat.{0}) [IsDomain C] (p' : Spec C ⟶ Spec (.of K))
    [LocallyOfFiniteType p'] (r s : C) (y : Spec C) (hy : coheight y = 1) :
    ∃ w : (Spec C).residueField y, ∀ (B : CommRingCat.{0}) [IsDomain B]
      (φ : B ⟶ C) (_ : Smooth (Spec.map φ)) (u v : B), φ u = r → φ v = s →
      let Y := Spec B
      ∀ [IsNoetherian Y] [AlgebraicGeometry.IsIntegral Y]
        {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
        (n : X ⟶ Y) [IsFinite n] [IsDominant n] (_ : Stacks.AlgebraicGeometry.IsBirational n)
        (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p] (a b : Y.functionFieldˣ),
        a.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv u) →
        b.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv v) →
        ∀ (z : Y) (hz : coheight z = 1) (e : Spec.map φ y = z),
      let I := {x : X // n x = z}
      letI := fun x : I => ((Y.residueFieldCongr x.property).inv ≫ n.residueFieldMap x.val).hom.toAlgebra
      let t := fun x : I => Units.map (cycleComponentFunctionFieldEquiv x.val).symm.toMonoidHom
        (tameResidue X x.val (regularSpecialization_normalDivisor n p _ hz x)
          (Units.map n.functionFieldMap.hom.toMonoidHom a) (Units.map n.functionFieldMap.hom.toMonoidHom b))
      ∀ [Fintype I], (Spec.map φ).residueFieldMap y ((Y.residueFieldCongr e).inv
        (∏ x : I, Units.map (Algebra.norm (Y.residueField z) :
          X.residueField x.val →* Y.residueField z) (t x)).val) = w := by
  classical
  have : IsLocallyNoetherian (Spec C) := LocallyOfFiniteType.isLocallyNoetherian p'
  let W := Spec C
  have : AlgebraicGeometry.IsIntegral W := inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of C)))
  obtain ⟨X', n', hX', hn', hfin, hdom, _, hn⟩ := regularSpecialization_normalModel p'
  have : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian n'
  let J := {z : X' // n' z = y}
  let : Fintype J := (n'.finite_preimage_singleton y).fintype
  let := fun z : J => ((W.residueFieldCongr z.property).inv ≫ n'.residueFieldMap z.val).hom.toAlgebra
  let val := fun (a b : W.functionFieldˣ) =>
    let t := fun z : J => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
      (tameResidue X' z.val (regularSpecialization_normalDivisor n' p' _ hy z)
        (Units.map n'.functionFieldMap.hom.toMonoidHom a) (Units.map n'.functionFieldMap.hom.toMonoidHom b))
    (∏ z : J, Units.map (Algebra.norm (W.residueField y) :
      X'.residueField z.val →* W.residueField y) (t z)).val
  let F := fun x : C => W.germToFunctionField ⊤ ((Scheme.ΓSpecIso C).inv x)
  refine ⟨if h : F r ≠ 0 ∧ F s ≠ 0 then val (Units.mk0 _ h.1) (Units.mk0 _ h.2) else 0, ?_⟩
  intro B _ φ sm u v eu ev Y _ _ X _ _ _ n _ _ hb p _ a b ha hb' z hz e
  subst z
  intro I t fi
  have dom := Stacks.Chow.isDominant_of_flat (Spec.map φ)
  have lift (d : Y.functionFieldˣ) (x : B)
      (hx : d.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso B).inv x)) : F (φ x) ≠ 0 := by
    have eq : (Spec.map φ).functionFieldMap d.val = F (φ x) := by
      rw [hx]
      exact (congrArg (Spec.map φ).functionFieldMap
        (TauCeti.germToFunctionField_ΓSpecIso_inv B x)).trans
          ((TauCeti.functionFieldMap_specMap_algebraMap B φ.hom x).trans
            (TauCeti.germToFunctionField_ΓSpecIso_inv C (φ x)).symm)
    rw [← eq]
    exact (Units.map (Spec.map φ).functionFieldMap.hom.toMonoidHom d).ne_zero
  subst r s
  have h := And.intro (lift a u ha) (lift b v hb')
  rw [dite_eq_left h]
  have eq := regularSpecialization_parameterNorm φ.hom sm u v n n' hb hn p p' a b
    (Units.mk0 _ h.1) (Units.mk0 _ h.2) ha hb' rfl rfl y hz hy
  exact congrArg Units.val eq

end HodgeAtoms.Stack
