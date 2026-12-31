module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.chart_over_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.chart_descent

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Contraction of a genus zero prestable family by a line bundle of nonnegative degree on every
component and positive total degree: there are a proper, flat, locally finitely presented scheme
over the base and a surjection onto it from the curve which stays an isomorphism on functions after
every base change, with affine charts given by the nonvanishing loci of a basis of sections. The
map `j` to the projective bundle of sections of `L`, built from the counit of `π_* L`, factors as
the contraction `c` followed by the closed immersion of the scheme-theoretic image, and `j` is over
`S`. -/
theorem exists_flat_contraction {C S : Scheme.{u}} (π : C ⟶ S) [PrestableFamily π]
    (hgenus : Stack.GenusZero π) (L : InvertibleSheaf C)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C L.obj]
    [((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent]
    (hnonneg : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      ∀ (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
        let ν := g.fromNormalization
        letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
        0 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
          ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)))
    (hpos : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ S) (c : C ⟶ Y) (hc : c ≫ p = π)
      (i : Y ⟶ ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundle)
      (j : C ⟶ ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundle),
      IsProper p ∧ Flat p ∧
      LocallyOfFinitePresentation p ∧ Surjective c ∧
      IsClosedImmersion i ∧ j = c ≫ i ∧
        j ≫ ((Scheme.Modules.pushforward π).obj L.obj).projectiveBundleπ = π ∧
      (∀ {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens),
        IsIso ((pullback.map π g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)).app W)) ∧
      (∀ s : S, ∃ (U : S.Opens), IsAffineOpen U ∧ s ∈ U ∧ ∃ r : ℕ,
        Nonempty (Module.Basis (Fin r) Γ(S, U) Γ((Scheme.Modules.pushforward π).obj L.obj, U))) ∧
      ∀ (U : S.Opens), IsAffineOpen U → ∀ (r : ℕ)
        (b : Module.Basis (Fin r) Γ(S, U) Γ((Scheme.Modules.pushforward π).obj L.obj, U)),
        ∃ O : Fin r → Y.Opens, p ⁻¹ᵁ U ≤ ⨆ i, O i ∧ ∀ i, IsAffineOpen (O i) ∧ O i ≤ p ⁻¹ᵁ U ∧
          c ⁻¹ᵁ O i = L.obj.nonvanishingLocus (show Γ(L.obj, π ⁻¹ᵁ U) from b i) ∧
          IsIso (c.app (O i)) := by
  obtain ⟨Y, p, c, hc, i, j, hp, hsurj, hi, hj2, hj, hfree, hchart⟩ :=
    exists_contraction_image π hgenus L hnonneg hpos
  have : IsProper π := inferInstance
  have : IsProper (c ≫ p) := by
    rw [hc]
    infer_instance
  have : IsProper c := IsProper.of_comp c p
  have H : ∀ y : Y, ∃ (U : S.Opens) (hU : IsAffineOpen U) (O : Y.Opens) (V : C.Opens)
      (hV : V ≤ π ⁻¹ᵁ U), c ⁻¹ᵁ O = V ∧ IsAffineOpen O ∧ O ≤ p ⁻¹ᵁ U ∧ y ∈ O ∧
      IsIso (c.app O) ∧ (π.appLE U V hV).hom.Flat ∧ (π.appLE U V hV).hom.FinitePresentation ∧
      ∀ {R' : Type u} [CommRing R'] (α : Γ(S, U) ⟶ .of R') {C' : Scheme.{u}} (g' : C' ⟶ C)
        (π' : C' ⟶ Spec (.of R')), IsPullback g' π' π (Spec.map α ≫ hU.fromSpec) →
        IsPushout (α ≫ (Scheme.ΓSpecIso (.of R')).inv) (π.appLE U V hV)
          (π'.appLE ⊤ (g' ⁻¹ᵁ V) le_top) (g'.app V) := by
    intro y
    obtain ⟨U, hU, hsU, r, ⟨b⟩⟩ := hfree (p y)
    obtain ⟨O, hcov, hO⟩ := hchart U hU r b
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hcov (show y ∈ p ⁻¹ᵁ U from hsU))
    obtain ⟨hOaff, hOU, hcO, hiso⟩ := hO i
    obtain ⟨hV, ⟨-, -, hflat, hfp, -⟩, hpush⟩ :=
      (genusZero_chart_over_affineOpen π hgenus L hnonneg hpos U hU b).2 i
    exact ⟨U, hU, O i, _, hV, hcO, hOaff, hOU, hi, hiso, hflat, hfp, hpush⟩
  have h1 := flat_locallyOfFinitePresentation_of_charts π p c hc fun y => by
    obtain ⟨U, hU, O, V, hV, hOV, hO, hOU, hy, hiso, hflat, hfp, -⟩ := H y
    exact ⟨U, hU, O, V, hV, hOV, hO, hOU, hy, hiso, hflat, hfp⟩
  refine ⟨Y, p, c, hc, i, j, hp, h1.1, h1.2, hsurj, hi, hj2, hj, fun g W => ?_, hfree, hchart⟩
  refine isIso_app_pullback_map_of_charts π p c hc (fun y => ?_) g W
  obtain ⟨U, hU, O, V, hV, hOV, hO, hOU, hy, hiso, -, -, hpush⟩ := H y
  exact ⟨U, hU, O, V, hV, hOV, hO, hOU, hy, hiso, hpush⟩

end HodgeAtoms
