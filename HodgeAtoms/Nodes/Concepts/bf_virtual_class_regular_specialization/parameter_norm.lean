module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_norm
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_comparison
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisorIntegral

public section
open AlgebraicGeometry CategoryTheory Order
open TauCeti.AlgebraicGeometry (IsNormalScheme)
open HodgeAtoms.Chow.FirstChernCapCommute

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The normalized product for two regular parameters is intrinsic
under smooth affine changes preserving those parameters, even when the
finite normal models have been chosen independently. -/
theorem regularSpecialization_parameterNorm {K : Type} [Field K]
    {B C : Type} [CommRing B] [CommRing C] [IsDomain B] [IsDomain C]
    (φ : B →+* C) (sm : Smooth (Spec.map (CommRingCat.ofHom φ))) (u v : B) :
    let Y := Spec (.of B)
    let Y' := Spec (.of C)
    let g := Spec.map (CommRingCat.ofHom φ)
    ∀ [IsNoetherian Y] [IsLocallyNoetherian Y']
      {X X' : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral X']
      [IsLocallyNoetherian X] [IsLocallyNoetherian X'] [IsNormalScheme X] [IsNormalScheme X']
      (n : X ⟶ Y) (n' : X' ⟶ Y') [IsFinite n] [IsFinite n'] [IsDominant n] [IsDominant n']
      (_ : Stacks.AlgebraicGeometry.IsBirational n)
      (_ : ∀ U : Y'.Opens, (U : Set Y').Nonempty → IsNormalScheme U →
        Dense (n' ⁻¹ᵁ U : Set X') ∧ IsIso (n' ∣_ U))
      (p : Y ⟶ Spec (.of K)) (p' : Y' ⟶ Spec (.of K)) [LocallyOfFiniteType p] [LocallyOfFiniteType p']
      (a b : Y.functionFieldˣ) (a' b' : Y'.functionFieldˣ),
      a.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv u) →
      b.val = Y.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of B)).inv v) →
      a'.val = Y'.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of C)).inv (φ u)) →
      b'.val = Y'.germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of C)).inv (φ v)) →
      ∀ (y : Y') (hy : coheight (g y) = 1) (hy' : coheight y = 1),
    let I := {z : X // n z = g y}
    let J := {z : X' // n' z = y}
    letI := fun z : I => ((Y.residueFieldCongr z.property).inv ≫ n.residueFieldMap z.val).hom.toAlgebra
    letI := fun z : J => ((Y'.residueFieldCongr z.property).inv ≫ n'.residueFieldMap z.val).hom.toAlgebra
    let t := fun z : I => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
      (tameResidue X z.val (regularSpecialization_normalDivisor n p _ hy z)
        (Units.map n.functionFieldMap.hom.toMonoidHom a) (Units.map n.functionFieldMap.hom.toMonoidHom b))
    let s := fun z : J => Units.map (cycleComponentFunctionFieldEquiv z.val).symm.toMonoidHom
      (tameResidue X' z.val (regularSpecialization_normalDivisor n' p' _ hy' z)
        (Units.map n'.functionFieldMap.hom.toMonoidHom a') (Units.map n'.functionFieldMap.hom.toMonoidHom b'))
    ∀ [Fintype I] [Fintype J], Units.map (g.residueFieldMap y).hom.toMonoidHom
      (∏ z : I, Units.map (Algebra.norm (Y.residueField (g y)) :
        X.residueField z.val →* Y.residueField (g y)) (t z)) =
      ∏ z : J, Units.map (Algebra.norm (Y'.residueField y) :
        X'.residueField z.val →* Y'.residueField y) (s z) := by
  intro Y Y' g _ _ X X' _ _ _ _ _ _ n n' _ _ _ _ hn hn' p p' _ _ a b a' b' ha hb ha' hb' y hy hy'
  intro I J t s fi fj
  have dom := Stacks.Chow.isDominant_of_flat g
  obtain ⟨h, sq, hs, hd⟩ := regularSpecialization_smoothNormalModel n n' hn hn' g
  have hu := regularSpecialization_normalParam φ n n' h sq.w u _ rfl a a' ha ha'
  have hv := regularSpecialization_normalParam φ n n' h sq.w v _ rfl b b' hb hb'
  have eq := regularSpecialization_normalizedNorm p p' sq y hy hy'
    (Units.map n.functionFieldMap.hom.toMonoidHom a) (Units.map n.functionFieldMap.hom.toMonoidHom b)
  rw [hu, hv] at eq
  exact eq

end HodgeAtoms.Stack
