module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_differential_cotangent_map
public import Mathlib.RingTheory.Kaehler.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open scoped KaehlerDifferential

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- Differentials of functions near a point `x` of a scheme over `K` can be evaluated in the
differentials of any `K`-algebra receiving the local ring of `x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_dualizing_pullback_component_degree.differential_section_value"]
theorem exists_differential_section_value {K : Type u} [Field K] {X : Scheme.{u}}
    (q : X ⟶ Spec (CommRingCat.of K)) (x : X) {L : Type u} [CommRing L] [Algebra K L]
    (χ : X.presheaf.stalk x →+* L)
    (hχ : ∀ k : K, χ (X.presheaf.germ ⊤ x trivial
      (q.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv k))) = algebraMap K L k)
    (V : X.Opens) (hx : x ∈ V) :
    ∃ δ : Γ((schemeDifferentialPair q).1, V) →+ Ω[L⁄K],
      (∀ (a : Γ(X, V)) (s : Γ((schemeDifferentialPair q).1, V)),
        δ (a • s) = χ (X.presheaf.germ V x hx a) • δ s) ∧
      ∀ a : Γ(X, V), δ ((schemeDifferentialPair q).2.d a) =
        KaehlerDifferential.D K L (χ (X.presheaf.germ V x hx a)) := by
  letI : X.Over (Spec (CommRingCat.of K)) := ⟨q⟩
  obtain ⟨e, he⟩ := schemeDifferentialPair_overSpec_iso_relativeDifferentials X q rfl
  letI : Algebra (X.presheaf.stalk x) L := χ.toAlgebra
  have : IsScalarTower K (X.presheaf.stalk x) L := IsScalarTower.of_algebraMap_eq fun k => by
    rw [← hχ k, Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
  let E := X.relativeDifferentialsStalkEquiv K x
  let κ := KaehlerDifferential.map K K (X.presheaf.stalk x) L
  let φ : @Quiver.Hom X.Modules _ (schemeDifferentialPair q).1 (X.relativeDifferentials K) := e.hom
  let val : Γ((schemeDifferentialPair q).1, V) → Ω[L⁄K] := fun s =>
    κ (E ((X.relativeDifferentials K).presheaf.germ V x hx (φ.app V s)))
  have hval : ∀ s, val s =
      κ (E ((X.relativeDifferentials K).presheaf.germ V x hx (φ.app V s))) := fun _ => rfl
  refine ⟨AddMonoidHom.mk' val fun s t => ?_, fun a s => ?_, fun a => ?_⟩
  · rw [hval, hval, hval, map_add, map_add, map_add, map_add]
  · change val (a • s) = _ • val s
    rw [hval, hval, Scheme.Modules.Hom.app_smul, Scheme.Modules.germ_smul, map_smul, map_smul,
      ← algebraMap_smul L]
    rfl
  · change val _ = _
    have h : φ.app V ((schemeDifferentialPair q).2.d a) = (X.universalDerivation K).d a :=
      he (op V) a
    rw [hval, h, Scheme.relativeDifferentialsStalkEquiv_germ_d, KaehlerDifferential.map_D]
    rfl

end HodgeAtoms
