module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.singular_to_de_rham_conj
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.de_rham_hypercohomology_finite_dimensional
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_antitone
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.direct_sum_filtration_piece
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.de_rham_class_dolbeault_finrank
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_finrank_le_dolbeault
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.direct_sum
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.Hodge.Filtration

/-!
# The smooth-form Hodge components agree with HodgeConjecture's `hodgePiece`

Two models of the Hodge component `H^{p,q}` of a smooth projective complex variety `X` meet in
the graph. One is our smooth-form model: the classes in Tau Ceti singular cohomology
`H^{p+q}(X(ℂ); ℂ)` represented by closed smooth forms of type `(p,q)` (the second component of
`HodgeAtoms.deRhamClass`). The other is HodgeConjecture's
`AlgebraicGeometry.ComplexPoint.hodgePiece X p q (p+q) = F^p ∩ conj F^q` inside the holomorphic
de Rham hypercohomology `H_dR^{p+q}(X)`.

The canonical comparison identifies singular cohomology with complex coefficients with
constant-sheaf cohomology and then with holomorphic de Rham hypercohomology (holomorphic
Poincaré lemma). For projective `X` it carries the smooth-form Hodge components onto `F^p ∩ conj F^q`
(Hodge theory: Dolbeault resolution and degeneration of the Hodge-to-de Rham spectral sequence,
with Hodge symmetry). The equation for the canonical comparison also supplies the existential
comparison of the two families of Hodge components.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

open CategoryTheory in
/-- The canonical comparison sends the smooth-form Hodge component onto HodgeConjecture's
`hodgePiece`. Here `N` is the relative complex dimension: `Fin N → ℂ` is `ℂ^N`, and
`𝓘(ℝ, Fin N → ℂ)` is its underlying real model, of real dimension `2 * N`. -/
theorem singularToDeRhamComparison_hodgePiece
    (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [Smooth Y.hom]
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom]
    [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)] :
    ∀ p q : ℕ,
      ((deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).2 p q).map
          (singularToDeRhamComparison Y (p + q)).toLinearMap =
        hodgePiece Y (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ) := by
  let X := Y
  let d := N
  open CategoryTheory TopologicalSpace in
  let Φ : ∀ n : ℕ,
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
        (Opposite.op (TopCat.of (ComplexPoint X))) ≃ₗ[ℂ] H_dR^(n : ℤ)(X) :=
    fun n => HodgeAtoms.singularToDeRhamComparison X n
  change ∀ p q : ℕ,
    ((HodgeAtoms.deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 p q).map
        (Φ (p + q)).toLinearMap =
      hodgePiece X (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ)
  let T : TopCat.{0} := TopCat.of (ComplexPoint X)
  let D := (HodgeAtoms.deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2
  have hproj := HodgeAtoms.complexPoint_projective_embedding X d
  have hproj' : ∃ N : ℕ, ∃ f : ComplexPoint X → TauCeti.ComplexProjectiveSpace N,
      MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) f ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω f ∧
        Topology.IsClosedEmbedding f := by
    obtain ⟨N, f, hf1, hf2, hf3⟩ := hproj
    exact ⟨N, f, hf1, hf2, hf3⟩
  have hfinite : ∀ m : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj T).homology m) := fun m =>
    HodgeAtoms.finiteDimensional_singularHomology_of_compactManifold
      (𝓘(ℝ, Fin d → ℂ)) m (ComplexPoint X)
  have hW_le_step : ∀ {k : ℕ} (a b : ℕ) (h : a + b = k) (r : ℕ), r ≤ a →
      ((h ▸ D a b).map (Φ k).toLinearMap) ≤ F^(r : ℤ) H_dR^(k : ℤ)(X) := by
    intro k a b h r hra
    subst h
    exact le_trans (HodgeAtoms.smoothType_maps_to_hodgeFiltration X d a b)
      (HodgeAtoms.hodgeFiltration_antitone X (by exact_mod_cast hra) ((a + b : ℕ) : ℤ))
  have hW_finrank_step : ∀ {k : ℕ} (a b : ℕ) (h : a + b = k),
      Module.finrank ℂ (((h ▸ D a b).map (Φ k).toLinearMap) : Submodule ℂ (H_dR^(k : ℤ)(X))) =
        Module.finrank ℂ (TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ a b) := by
    intro k a b h
    subst h
    exact ((Φ (a + b)).submoduleMap (D a b)).symm.finrank_eq.trans
      (HodgeAtoms.deRhamClass_dolbeault_finrank (E := Fin d → ℂ) (ComplexPoint X) hproj a b)
  have hW_conj_step : ∀ {k : ℕ} (a b : ℕ) (h₁ : a + b = k) (h₂ : b + a = k),
      ((h₁ ▸ D a b).map (Φ k).toLinearMap).map (deRhamConjSemilinear X (k : ℤ)) =
        (h₂ ▸ D b a).map (Φ k).toLinearMap := by
    intro k a b h₁ h₂
    subst h₁
    have hcs := HodgeAtoms.conjugationSymmetry (E := Fin d → ℂ) (ComplexPoint X) a b hproj'
    dsimp only at hcs
    let eULiftC :=
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (a + b)).mapIso
        (singularCochainULiftIso ℂ T).1.symm).toLinearEquiv
    let c := (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite (a + b)).1
    have hmap : ((D a b).map (Φ (a + b)).toLinearMap).map (deRhamConjSemilinear X ((a + b : ℕ) : ℤ)) =
        (((D a b).map eULiftC.toLinearMap).map c).map ((Φ (a + b)).toLinearMap.comp eULiftC.symm.toLinearMap) := by
      ext y
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨c (eULiftC x), ⟨eULiftC x, ⟨x, hx, rfl⟩, rfl⟩,
          (HodgeAtoms.singularToDeRhamComparison_conj X hfinite (a + b) x).symm⟩
      · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Φ (a + b) x, ⟨x, hx, rfl⟩,
          HodgeAtoms.singularToDeRhamComparison_conj X hfinite (a + b) x⟩
    rw [hmap]
    have hcs' : ((D a b).map eULiftC.toLinearMap).map c =
        (h₂ ▸ D b a).map eULiftC.toLinearMap := hcs
    rw [hcs']
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by
        change Φ (a + b) x = Φ (a + b) (eULiftC.symm (eULiftC x))
        rw [eULiftC.symm_apply_apply]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨eULiftC x, ⟨x, hx, rfl⟩,
        congrArg (Φ (a + b)) (eULiftC.symm_apply_apply x)⟩
  intro p q
  let n : ℕ := p + q
  have : FiniteDimensional ℂ (H_dR^(n : ℤ)(X)) :=
    HodgeAtoms.finiteDimensional_deRhamHypercohomology X n
  let W : ↥(Finset.antidiagonal n) → Submodule ℂ (H_dR^(n : ℤ)(X)) := fun i =>
    ((Finset.mem_antidiagonal.mp i.2) ▸ D i.1.1 i.1.2).map (Φ n).toLinearMap
  have hW_internal : DirectSum.IsInternal W := by
    have hint := HodgeAtoms.hodgeDecompositionDirectSum (E := Fin d → ℂ) (ComplexPoint X) n hproj
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hint ⊢
    let o := Submodule.orderIsoMapComap (Φ n)
    refine ⟨(iSupIndep_map_orderIso_iff o).mpr hint.1, ?_⟩
    have h1 := o.map_iSup (fun i : ↥(Finset.antidiagonal n) =>
      ((Finset.mem_antidiagonal.mp i.2) ▸ D i.1.1 i.1.2))
    rw [hint.2, o.map_top] at h1
    exact h1.symm
  exact HodgeAtoms.directSum_filtration_piece n W hW_internal
    (deRhamConjSemilinear X (n : ℤ)) (deRhamConj_involutive X (n : ℤ))
    (fun i => hW_conj_step i.1.1 i.1.2 (Finset.mem_antidiagonal.mp i.2)
      (by rw [Nat.add_comm]; exact Finset.mem_antidiagonal.mp i.2))
    (fun r => F^(r : ℤ) H_dR^(n : ℤ)(X))
    (fun a b => Module.finrank ℂ (TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ a b))
    (fun i => hW_finrank_step i.1.1 i.1.2 (Finset.mem_antidiagonal.mp i.2))
    (fun r i hr => hW_le_step i.1.1 i.1.2 (Finset.mem_antidiagonal.mp i.2) r hr)
    (fun r => HodgeAtoms.hodgeFiltration_finrank_le_dolbeault X d r n)
    ⟨(p, q), Finset.mem_antidiagonal.mpr rfl⟩

/-- Let `X` be a smooth projective integral scheme over `ℂ` of relative dimension `d`. Give its
complex points `X(ℂ)` the analytic topology, the complex-manifold structure of HodgeConjecture's
algebraic charts (model `ℂ^d`), and the underlying real smooth structure. Assume `X(ℂ)` is
compact, which holds because `X` is projective. Then in every degree `n` there is a `ℂ`-linear
isomorphism `Φ_n` from Tau Ceti singular cohomology `Hⁿ(X(ℂ); ℂ)` onto HodgeConjecture's
holomorphic de Rham hypercohomology `H_dRⁿ(X)`. For all natural numbers `p, q`, `Φ_{p+q}`
carries the smooth-form Hodge component `H^{p,q}(X(ℂ))` (classes of closed smooth `(p,q)`-forms,
`HodgeAtoms.deRhamClass`) onto `hodgePiece X p q (p+q) = F^p ∩ conj F^q`. The canonical
singular/de Rham comparison is such a family. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison"]
theorem hodgeComponent_hodgePiece_comparison
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (ComplexPoint X)] [CompactSpace (ComplexPoint X)] :
    ∃ Φ : ∀ n : ℕ,
        (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
          (Opposite.op (TopCat.of (ComplexPoint X))) ≃ₗ[ℂ] H_dR^(n : ℤ)(X),
      ∀ p q : ℕ,
        ((HodgeAtoms.deRhamClass (E := Fin d → ℂ) (ComplexPoint X)).2 p q).map
            (Φ (p + q)).toLinearMap =
          hodgePiece X (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ) := by
  exact ⟨singularToDeRhamComparison X, singularToDeRhamComparison_hodgePiece d X⟩

end HodgeAtoms
