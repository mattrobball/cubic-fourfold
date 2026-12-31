module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_model
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisorIntegral

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry (IsNormalScheme)

namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- A rational parameter represented by a ring element on an affine
chart pulls back on any commuting square of dominant models. -/
theorem regularSpecialization_normalParam {B C : Type} [CommRing B] [CommRing C]
    [IsDomain B] [IsDomain C] (φ : B →+* C) [IsDominant (Spec.map (CommRingCat.ofHom φ))]
    {Y Y' : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Y']
    (n : Y ⟶ Spec (.of B)) (n' : Y' ⟶ Spec (.of C)) [IsDominant n] [IsDominant n']
    (h : Y' ⟶ Y) [IsDominant h] (eq : h ≫ n = n' ≫ Spec.map (CommRingCat.ofHom φ))
    (r : B) (s : C) (hs : φ r = s)
    (a : (Spec (.of B)).functionFieldˣ) (b : (Spec (.of C)).functionFieldˣ)
    (ha : a.val = (Spec (.of B)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv r))
    (hb : b.val = (Spec (.of C)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of C)).inv s)) :
    Units.map h.functionFieldMap.hom.toMonoidHom (Units.map n.functionFieldMap.hom.toMonoidHom a) =
      Units.map n'.functionFieldMap.hom.toMonoidHom b := by
  have e : n.functionFieldMap ≫ h.functionFieldMap =
      (Spec.map (CommRingCat.ofHom φ)).functionFieldMap ≫ n'.functionFieldMap := by
    rw [← Scheme.Hom.functionFieldMap_comp, ← Scheme.Hom.functionFieldMap_comp]
    have aux : ∀ (p q : Y' ⟶ Spec (.of B)) [IsDominant p] [IsDominant q],
        p = q → p.functionFieldMap = q.functionFieldMap := by
      rintro p _ _ _ rfl
      rfl
    exact aux _ _ eq
  apply Units.ext
  refine (ConcreteCategory.congr_hom e a.val).trans ?_
  change n'.functionFieldMap ((Spec.map (CommRingCat.ofHom φ)).functionFieldMap a.val) =
    n'.functionFieldMap b.val
  rw [ha, hb, TauCeti.germToFunctionField_ΓSpecIso_inv, TauCeti.germToFunctionField_ΓSpecIso_inv,
    TauCeti.functionFieldMap_specMap_algebraMap, hs]

set_option backward.isDefEq.respectTransparency false in
/-- Smooth affine change of the ambient scheme induces a Cartesian smooth
comparison of the normal double deformations with matching parameters. -/
theorem regularSpecialization_reesComparison {R S : Type} [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [Algebra R S] [Module.Flat R S]
    (sm : Smooth (Spec.map (CommRingCat.ofHom (algebraMap R S)))) (I J : Ideal R) :
    let I' := I.map (algebraMap R S)
    let J' := J.map (algebraMap R S)
    let B := doubleExtRees I J
    let C := doubleExtRees I' J'
    let X := Spec (.of B)
    let X' := Spec (.of C)
    ∀ [IsNoetherian X] [IsLocallyNoetherian X'] {Y Y' : Scheme.{0}}
      [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Y']
      [IsNormalScheme Y] [IsNormalScheme Y']
      (n : Y ⟶ X) (n' : Y' ⟶ X') [IsFinite n] [IsFinite n'] [IsDominant n] [IsDominant n']
      (_ : Stacks.AlgebraicGeometry.IsBirational n)
      (_ : ∀ U : X'.Opens, (U : Set X').Nonempty → IsNormalScheme U →
        Dense (n' ⁻¹ᵁ U : Set Y') ∧ IsIso (n' ∣_ U)),
    ∃ (φ : B →+* C) (h : Y' ⟶ Y) (_ : IsDominant h),
      Smooth h ∧ IsPullback h n' n (Spec.map (CommRingCat.ofHom φ)) ∧
      φ (u I J) = u I' J' ∧ φ (v I J) = v I' J' ∧
      ∀ (r : B) (a : X.functionFieldˣ) (b : X'.functionFieldˣ),
        a.val = X.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv r) →
        b.val = X'.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of C)).inv (φ r)) →
        Units.map h.functionFieldMap.hom.toMonoidHom (Units.map n.functionFieldMap.hom.toMonoidHom a) =
          Units.map n'.functionFieldMap.hom.toMonoidHom b := by
  intro I' J' B C X X' _ _ Y Y' _ _ _ _ n n' _ _ _ _ hn hn'
  obtain ⟨φ, hu, hv, _, hφ⟩ := regularSpecialization_smoothRees sm I J
  have dom := Stacks.Chow.isDominant_of_flat (Spec.map (CommRingCat.ofHom φ))
  obtain ⟨h, sq, hsm, hd⟩ := regularSpecialization_smoothNormalModel n n' hn hn'
    (Spec.map (CommRingCat.ofHom φ))
  exact ⟨φ, h, hd, hsm, sq, hu, hv, fun r => regularSpecialization_normalParam φ n n' h sq.w r _ rfl⟩

end HodgeAtoms.Stack
