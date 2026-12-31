module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Pushout.SquareSections
public import Mathlib.Algebra.Exact.Basic
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_node_singular.commring_pullback

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Over an affine open of a union along closed sections, restriction to the
branches and the difference of restrictions to the node form a short exact
sequence. The difference uses the second branch first. -/
theorem qrrFlowGRRNormalizationSections
    {X Y Z P : Scheme.{u}} {i : Z ⟶ X} {j : Z ⟶ Y} {a : X ⟶ P} {b : Y ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion j] [IsAffineHom a] [IsAffineHom b]
    (h : IsPushout i j a b) (U : P.Opens) (hU : IsAffineOpen U) :
    let e : i ⁻¹ᵁ (a ⁻¹ᵁ U) = j ⁻¹ᵁ (b ⁻¹ᵁ U) :=
      congrArg (fun f : Z ⟶ P => f ⁻¹ᵁ U) h.w
    let left := i.app (a ⁻¹ᵁ U) ≫ eqToHom (congrArg (fun V => Γ(Z, V)) e)
    let right := j.app (b ⁻¹ᵁ U)
    let restrict := fun x : Γ(P, U) => ((b.app U).hom x, (a.app U).hom x)
    let diff := fun p : Γ(Y, b ⁻¹ᵁ U) × Γ(X, a ⁻¹ᵁ U) => right.hom p.1 - left.hom p.2
    Function.Injective restrict ∧ Function.Exact restrict diff ∧ Function.Surjective diff := by
  intro e left right restrict diff
  have hp := Stacks.AlgebraicGeometry.structureSheaf_isPullback_of_isPushout_of_isAffineHom h U
  have agree (x : Γ(P, U)) : right.hom ((b.app U).hom x) = left.hom ((a.app U).hom x) :=
    congrArg (fun f : Γ(P, U) ⟶ Γ(Z, j ⁻¹ᵁ (b ⁻¹ᵁ U)) => f.hom x) hp.w
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    exact (existsUnique_of_isPullback_commRingCat hp _ _ (agree y)).unique
      ⟨congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩ ⟨rfl, rfl⟩
  · rintro ⟨y, x⟩
    change right.hom y - left.hom x = 0 ↔ ∃ z, restrict z = (y, x)
    rw [sub_eq_zero]
    constructor
    · intro hxy
      obtain ⟨z, hz, _⟩ := existsUnique_of_isPullback_commRingCat hp y x hxy
      exact ⟨z, Prod.ext hz.1 hz.2⟩
    · rintro ⟨z, hz⟩
      have he := Prod.mk.inj hz
      exact (congrArg right.hom he.1.symm).trans ((agree z).trans (congrArg left.hom he.2))
  · intro z
    obtain ⟨y, hy⟩ := j.app_surjective _ (hU.preimage b) z
    refine ⟨(y, 0), ?_⟩
    change right.hom y - left.hom 0 = z
    rw [map_zero, sub_zero]
    exact hy

end HodgeAtoms
