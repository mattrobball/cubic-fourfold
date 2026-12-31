module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

universe u

/-- If an integral scheme `Z` maps to an affine scheme `Spec T` by an open immersion near its
generic point, then every rational function on `Z` is a fraction of functions from `T`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.branch_chart_fractions"]
theorem exists_fraction_of_generic_openImmersion {Z : Scheme.{u}} [IsIntegral Z]
    {T : CommRingCat.{u}} (q : Z ⟶ Spec T) (G : Z.Opens) [Nonempty G] [IsOpenImmersion (G.ι ≫ q)]
    (x : Z.functionField) :
    ∃ a b : Γ(Spec T, ⊤), Z.germToFunctionField ⊤ (q.appTop b) ≠ 0 ∧
      x * Z.germToFunctionField ⊤ (q.appTop b) = Z.germToFunctionField ⊤ (q.appTop a) := by
  let ζ := genericPoint Z
  have hζG : ζ ∈ G := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem G
  have hiso : IsIso (q.stalkMap ζ) := by
    let ζ' : G.toScheme := ⟨ζ, hζG⟩
    have h : IsIso ((G.ι ≫ q).stalkMap ζ') := inferInstance
    rw [Scheme.Hom.stalkMap_comp] at h
    have hG : IsIso (G.ι.stalkMap ζ') := by
      rw [← Scheme.Opens.stalkIso_inv]
      exact Iso.isIso_inv (G.stalkIso ζ')
    first
      | exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hG h
      | exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h hG
  obtain ⟨s, hs⟩ := (ConcreteCategory.bijective_of_isIso (q.stalkMap ζ)).2 x
  letI : Algebra Γ(Spec T, ⊤) ((Spec T).presheaf.stalk (q ζ)) :=
    TopCat.Presheaf.algebra_section_stalk _ ⟨q ζ, trivial⟩
  have hloc := (isAffineOpen_top (Spec T)).isLocalization_stalk ⟨q ζ, trivial⟩
  obtain ⟨a, b, hab⟩ := IsLocalization.exists_mk'_eq
    ((isAffineOpen_top (Spec T)).primeIdealOf ⟨q ζ, trivial⟩).asIdeal.primeCompl s
  have hgerm : ∀ c : Γ(Spec T, ⊤), q.stalkMap ζ ((Spec T).presheaf.germ ⊤ (q ζ) trivial c) =
      Z.germToFunctionField ⊤ (q.appTop c) := fun c =>
    Scheme.Hom.germ_stalkMap_apply q ⊤ ζ trivial c
  have hbu : IsUnit ((Spec T).presheaf.germ ⊤ (q ζ) trivial (b : Γ(Spec T, ⊤))) :=
    IsLocalization.map_units _ b
  refine ⟨a, b, ?_, ?_⟩
  · rw [← hgerm]
    exact (hbu.map (q.stalkMap ζ).hom).ne_zero
  · rw [← hgerm, ← hgerm, ← hs, ← map_mul, ← hab]
    exact congrArg (q.stalkMap ζ) (IsLocalization.mk'_spec _ a b)

end HodgeAtoms
