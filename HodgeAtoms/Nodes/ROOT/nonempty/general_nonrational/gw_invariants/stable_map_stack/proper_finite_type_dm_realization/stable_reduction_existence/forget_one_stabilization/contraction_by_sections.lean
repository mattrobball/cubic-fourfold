module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_acyclic_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.contraction_components

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- **Contraction by sections, with the immersion.** The same data as
`exists_contraction_of_componentDegree_nonneg`, and also: the map `j` from the curve to the
projective bundle of sections of `L` built from the counit of `π_* L` factors as the contraction
`c` followed by a closed immersion `i` of the contraction target into the projective bundle, with
`j = c ≫ i`, and `j` is over `S`. -/
theorem exists_contraction_of_componentDegree_nonneg_closedImmersion {C S : Scheme.{u}}
    (π : C ⟶ S)
    [PrestableFamily π] (hgenus : Stack.GenusZero π) (L : InvertibleSheaf C)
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
      (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
        (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        ((pullback.map π s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)) ''
          v).Subsingleton ↔
          (let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
           let ν := g.fromNormalization
           letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
           InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
             ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) = 0)) := by
  obtain ⟨Y, p, c, hc, i, j, hp, hflat, hfp, hsurj, hi, hj2, hj, hiso, hfree, hchart⟩ :=
    exists_flat_contraction π hgenus L hnonneg hpos
  refine ⟨Y, p, c, hc, i, j, hp, hflat, hfp, hsurj, hi, hj2, hj, hiso, fun K _ _ s v hv => ?_⟩
  refine component_image_subsingleton_iff_eulerDegree_eq_zero π p c hc L hfree
    (fun U hU r b => ?_) K s v hv
  obtain ⟨O, hcov, hO⟩ := hchart U hU r b
  exact ⟨O, hcov, fun i => ⟨(hO i).1, (hO i).2.1, (hO i).2.2.1⟩⟩

/-- **Contraction by sections.** Let `L` be an invertible sheaf on a genus zero prestable family of
nonnegative degree on every component of every geometric fibre and of positive total degree. There
is a proper, flat, locally finitely presented family over the base and a surjection onto it from the
curve, an isomorphism on functions after every base change, which on each geometric fibre sends a
component to a point exactly when `L` has degree zero on it. -/
theorem exists_contraction_of_componentDegree_nonneg {C S : Scheme.{u}} (π : C ⟶ S)
    [PrestableFamily π] (hgenus : Stack.GenusZero π) (L : InvertibleSheaf C)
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
    ∃ (Y : Scheme.{u}) (p : Y ⟶ S) (c : C ⟶ Y) (hc : c ≫ p = π), IsProper p ∧ Flat p ∧
      LocallyOfFinitePresentation p ∧ Surjective c ∧
      (∀ {T : Scheme.{u}} (g : T ⟶ S) (W : (pullback p g).Opens),
        IsIso ((pullback.map π g p g c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)).app W)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
        (v : Set ↥(pullback π s)) (hv : v ∈ irreducibleComponents ↥(pullback π s)),
        ((pullback.map π s p s c (𝟙 _) (𝟙 _) (by simpa using hc.symm) (by simp)) ''
          v).Subsingleton ↔
          (let g := (pullback π s).fromSpecResidueField hv.1.genericPoint
           let ν := g.fromNormalization
           letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ pullback.snd π s⟩
           InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback ν).obj
             ((InvertibleSheaf.pullback (pullback.fst π s)).obj L)) = 0) := by
  have hqc : ((Scheme.Modules.pushforward π).obj L.obj).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _
      (Stack.genusZero_acyclic_pushforward π hgenus L hnonneg).1
  obtain ⟨Y, p, c, hc, i, j, hp, hflat, hfp, hsurj, hi, hj2, hj, hiso, hdeg⟩ :=
    exists_contraction_of_componentDegree_nonneg_closedImmersion π hgenus L hnonneg hpos
  exact ⟨Y, p, c, hc, hp, hflat, hfp, hsurj, hiso, hdeg⟩

end HodgeAtoms
