module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_analytification.child4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_analytification.child3
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a natural number `N` and a closed immersion into complex projective `N`-space, use
the internally supplied coherence of its kernel ideal to form the analytified ideal and its
analytic closed subspace. Return the descended map from that subspace to the kernel subscheme,
its transport to the source using the inverse of `asIso i.toImage`, the induced ring-sheaf
morphism, and the native sheaf-of-modules pullback-pushforward adjunction. For every module
sheaf on the source, also return its pullback and the corresponding adjunction-unit component,
with equality witnesses identifying all returned data with these constructions. This
construction is specialized to the complex numbers: it uses the complex-point manifold of
projective space, modeled on `Fin N → ℂ`, and its holomorphic structure sheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_analytification.child2"]
noncomputable def closed_subscheme_analytification_for_closed_immersion
    (N : ℕ) {X : Scheme}
    (i : X ⟶ ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ)))
    [IsClosedImmersion i] :
    closed_immersion_analytification_data N i (closed_immersion_kernel_ideal_coherent N i) := by
  let hI := closed_immersion_kernel_ideal_coherent N i
  let Q := projectiveIdealAnalyticSubspace N i.ker hI
  let h₀ : Q.toLocallyRingedSpace ⟶ i.ker.subscheme.toLocallyRingedSpace :=
    Classical.choose (Classical.choose_spec (closed_subscheme_quotient_descent N i.ker hI)).1.2
  let e : X ≅ i.ker.subscheme := asIso i.toImage
  let h : Q.toLocallyRingedSpace ⟶ X.toLocallyRingedSpace := h₀ ≫ e.inv.toLRSHom
  let φ := h.toRingSheafHom
  letI : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  letI : (SheafOfModules.pushforward φ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward φ
  exact {
    descendedHom := h₀
    sourceHom := h
    ringSheafMap := φ
    adjunction := SheafOfModules.pullbackPushforwardAdjunction φ
    modulePullback := fun F => (SheafOfModules.pullback φ).obj F
    unit := fun F => (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app F
    descendedHom_eq := rfl
    sourceHom_eq := rfl
    sourceHom_eq_comp := rfl
    ringSheafMap_eq := rfl
    adjunction_eq := rfl
    modulePullback_eq := fun _ => rfl
    unit_eq := fun _ => HEq.rfl }

end HodgeAtoms

end
