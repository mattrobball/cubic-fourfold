module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

import SymplecticGeometry.Geometry.Manifold.Projectivization.Hypersurface.BettiNumber
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology_public.complex_points_compact_topology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.rational_complex_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.complex_points_kahler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_native_hodge_antidiagonal_internal
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

public section

open CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-- Evaluating the partial derivative of the dehomogenization of `P` at `v / v j` equals
evaluating the partial derivative of `P` at `v / v j`. -/
theorem eval_pderiv_dehomogenize_eq
    (j : Fin 6) (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (i : Fin 5)
    (v : Fin 6 → ℂ) (hvj : v j ≠ 0) (P : MvPolynomial (Fin 6) ℂ) :
    let g : Fin 6 → MvPolynomial (Fin 5) ℂ := fun k =>
      if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)
    MvPolynomial.eval (fun k => v (e k).1 / v j)
      (MvPolynomial.pderiv i (MvPolynomial.eval₂Hom (algebraMap ℂ _) g P)) =
    MvPolynomial.eval (fun k => v k / v j) (MvPolynomial.pderiv (e i).1 P) := by
  intro g
  have hval : ∀ k : Fin 6, MvPolynomial.eval (fun t => v (e t).1 / v j) (g k) = v k / v j := by
    intro k
    by_cases hk : k = j
    · subst hk; simp [g, div_self hvj]
    · simp [g, hk]
  have hpderiv_g : ∀ k : Fin 6,
      MvPolynomial.eval (fun t => v (e t).1 / v j) (MvPolynomial.pderiv i (g k)) =
      if k = (e i).1 then 1 else 0 := by
    intro k
    by_cases hk : k = j
    · have hne : j ≠ (e i).1 := (e i).2.symm
      simp [g, hk, hne]
    · simp only [g, dite_eq_right hk, MvPolynomial.pderiv_X, Pi.single_apply]
      by_cases hki : k = (e i).1
      · have hsymm : e.symm ⟨k, hk⟩ = i := by
          apply e.injective
          apply Subtype.ext
          simpa using hki
        simp [hki]
      · have hsymm : e.symm ⟨k, hk⟩ ≠ i := by
          intro h
          apply hki
          have := congrArg (fun t => (e t).1) h
          simpa using this
        simp [hki, hsymm]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p k hp =>
    have hev_p : MvPolynomial.eval (fun t => v (e t).1 / v j)
        (MvPolynomial.eval₂Hom (algebraMap ℂ _) g p) =
        MvPolynomial.eval (fun t => v t / v j) p := by
      change (MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun t => v (e t).1 / v j)).comp
        (MvPolynomial.eval₂Hom (algebraMap ℂ _) g) p = _
      rw [MvPolynomial.comp_eval₂Hom]
      have hc : (MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun t => v (e t).1 / v j)).comp
          (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)) = RingHom.id ℂ := by ext; simp
      have hg : (fun t => MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun s => v (e s).1 / v j) (g t)) =
          fun t => v t / v j := funext hval
      rw [hc, hg]
      rfl
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      MvPolynomial.eval₂Hom_X', MvPolynomial.pderiv_X, MvPolynomial.eval_X,
      hval, hev_p, hp, hpderiv_g]
    by_cases hki : k = (e i).1
    · subst hki; simp
    · simp [hki]

/-- A smooth algebraic cubic fourfold gives a `SymplecticGeometry.SmoothProjectiveHypersurface 4 3`. -/
private noncomputable def cubicSmoothHypersurface
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    SymplecticGeometry.SmoothProjectiveHypersurface 4 3 where
  poly := F
  isHomogeneous := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  smooth := fun L hL => by
    have hFhom : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
    have hrep : MvPolynomial.eval L.rep F = 0 := by
      rw [TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep (fun _ => hFhom)] at hL
      exact hL ()
    obtain ⟨j, hj, e, i, hderiv⟩ :=
      «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian»
        F hF hhom hSmooth L.rep L.rep_ne_zero hrep
    refine ⟨(e i).1, ?_⟩
    have heq := eval_pderiv_dehomogenize_eq j e i L.rep hj F
    have hne : MvPolynomial.eval (fun k => L.rep k / L.rep j)
        (MvPolynomial.pderiv (e i).1 F) ≠ 0 := by
      rw [← heq]
      exact hderiv
    have hphom : (MvPolynomial.pderiv (e i).1 F).IsHomogeneous 2 := hFhom.pderiv
    have hscale : MvPolynomial.eval (fun k => L.rep k / L.rep j)
        (MvPolynomial.pderiv (e i).1 F) =
        (L.rep j)⁻¹ ^ 2 * MvPolynomial.eval L.rep (MvPolynomial.pderiv (e i).1 F) := by
      have hdiv : (fun k => L.rep k / L.rep j) = (L.rep j)⁻¹ • L.rep := by
        funext k; simp [div_eq_inv_mul]
      rw [hdiv]
      exact MvPolynomial.IsHomogeneous.eval_smul hphom (L.rep j)⁻¹ L.rep
    rw [hscale] at hne
    exact right_ne_zero_of_mul hne

/-- For a smooth cubic fourfold `X = V(F)` in complex projective 5-space, with `X(C)` its
complex points, the singular cohomology `H^{2a}(X(C), C)` has complex dimension one and
equals its Hodge component `H^{a,a}(X(C))` for each `a ∈ {0, 1, 3, 4}`. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions"]
theorem lowDegreeHodgeDimensions
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y : Over (Spec (CommRingCat.of ℂ)) :=
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hSmooth
    letI : SmoothOfRelativeDimension 4 Y.hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let M := ComplexPoint Y
    let Xtop := TopCat.of M
    let hgeo := analytic_manifold_orientation_fundamental_class 4 Y
    letI : CompactSpace M := hgeo.1.1
    letI : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω M := hgeo.1.2.2.2.2
    let BC := ModuleCat.of ℂ ℂ
    let coh (k : ℕ) :=
      (TauCeti.singularCohomologyFunctor BC ℂ BC k).obj (Opposite.op Xtop)
    let hodge (a b : ℕ) : Submodule ℂ (coh (a + b)) :=
      (deRhamClass (E := Fin 4 → ℂ) M).2 a b
    ∀ a : ℕ, a = 0 ∨ a = 1 ∨ a = 3 ∨ a = 4 →
      Module.finrank ℂ (coh (a + a)) = 1 ∧ hodge a a = ⊤ := by
  intro _fourfold Y M Xtop hgeo BC coh hodge a ha
  have : Smooth Y.hom := hSmooth
  have : AlgebraicGeometry.IsIntegral Y.left := (cubicHypersurface_isIntegral F hF hhom hSmooth).1
  have : IsProjective Y.hom := cubicHypersurface_isProjective F hF hhom hSmooth
  have : SmoothOfRelativeDimension 4 Y.hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  have : CompactSpace M := hgeo.1.1
  have : T2Space M := hgeo.1.2.2.1
  have : SecondCountableTopology M := hgeo.1.2.2.2.1
  have : IsManifold 𝓘(ℂ, Fin 4 → ℂ) ω M := hgeo.1.2.2.2.2
  -- Step 1: Identify `M` homeomorphically with `X : SmoothProjectiveHypersurface 4 3`
  -- and read off `b_{2a} = 1` from `SymplecticGeometry.SmoothProjectiveHypersurface.bettiNumber_of_ne`.
  let X : SymplecticGeometry.SmoothProjectiveHypersurface 4 3 :=
    cubicSmoothHypersurface F hF hhom hSmooth
  have hFhom : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  have hSet : X.carrier = TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := by
    ext L
    rw [X.mem_carrier_iff, TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep (fun _ => hFhom)]
    exact ⟨fun h _ => h, fun h => h 0⟩
  obtain ⟨_, _, _, _, _, ⟨eZ⟩⟩ :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology»
      F hF hhom hSmooth
  let eHomeo : X ≃ₜ M := (Homeomorph.setCongr hSet).trans eZ
  have hbnX : TauCeti.bettiNumber ℚ X (a + a) = 1 := by
    have h1 := X.bettiNumber_of_ne (by decide : (3 : ℕ) ≠ 0) (k := a + a) (by omega)
    have hcond : Even (a + a) ∧ a + a ≤ 2 * 4 := ⟨⟨a, rfl⟩, by omega⟩
    simp only [hcond, ↓reduceIte] at h1
    exact h1
  have hbnM : TauCeti.bettiNumber ℚ M (a + a) = 1 :=
    (eHomeo.toHomotopyEquiv.bettiNumber_eq (k := ℚ) (j := a + a)).symm.trans hbnX
  have hfinHom : Module.finrank ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) (a + a)).obj
        (ModuleCat.of ℚ ℚ)).obj Xtop) = 1 := by
    simpa [TauCeti.bettiNumber_def, Xtop] using hbnM
  have : Module.Finite ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) (a + a)).obj
        (ModuleCat.of ℚ ℚ)).obj Xtop) :=
    Module.finite_of_finrank_pos (by omega)
  have hfinQ : Module.finrank ℚ
      (Xtop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (a + a)) = 1 := by
    rw [(TopCat.singularCohomologyDualEquiv (k := ℚ) Xtop (a + a)).finrank_eq,
      Subspace.dual_finrank_eq, hfinHom]
  have hfinC : Module.finrank ℂ (coh (a + a)) = 1 :=
    (singularCohomology_finrank_rat_eq_complex M (E := Fin 4 → ℂ) (a + a)).symm.trans hfinQ
  refine ⟨hfinC, ?_⟩
  -- Step 2: By the Kähler Hodge decomposition and conjugation symmetry, a 1-dimensional
  -- even cohomology group `H^{2a}` must lie wholly in `H^{a,a}`.
  obtain ⟨σ, hσ⟩ := complexPoint_nonempty_kahlerMetric Y 4 (by decide) ⟨inferInstance, inferInstance⟩
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) M
  let V := TauCeti.complexDeRhamCohomology 𝓘(ℝ, Fin 4 → ℂ) M (a + a)
  let f : V →ₗ[ℂ] coh (a + a) := complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) M (a + a)
  have hf : Function.Bijective f := integrationComparison_bijective_degrees (E := Fin 4 → ℂ) M (a + a)
  have hfinV : Module.finrank ℂ V = 1 :=
    (LinearEquiv.ofBijective f hf).finrank_eq.trans hfinC
  have : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  let P : ↥(Finset.antidiagonal (a + a)) → Submodule ℂ V := fun i =>
    TauCeti.complexDeRhamCohomology.hodgePiece J (a + a) i.val.1 i.val.2
  have hInt : DirectSum.IsInternal P := kahlerNativeHodgeAntidiagonalInternal σ hσ (a + a)
  let iaa : ↥(Finset.antidiagonal (a + a)) := ⟨(a, a), Finset.mem_antidiagonal.2 rfl⟩
  have hoff : ∀ i : ↥(Finset.antidiagonal (a + a)), i ≠ iaa → P i = ⊥ := by
    intro i hne
    have hsum : i.val.1 + i.val.2 = a + a := Finset.mem_antidiagonal.1 i.property
    have hneq : i.val.1 ≠ i.val.2 := by
      intro heq
      apply hne
      apply Subtype.ext
      apply Prod.ext <;> dsimp [iaa] <;> omega
    let i' : ↥(Finset.antidiagonal (a + a)) :=
      ⟨(i.val.2, i.val.1), Finset.mem_antidiagonal.2 (by omega)⟩
    have hii' : i ≠ i' := fun h => hneq (congrArg (fun x => x.val.1) h)
    have hdisj : Disjoint (P i) (P i') := hInt.submodule_iSupIndep.pairwiseDisjoint hii'
    have hconj_map : (P i).map (TauCeti.complexDeRhamCohomology.conj
        (I := 𝓘(ℝ, Fin 4 → ℂ)) (M := M) (a + a)).toEquiv.toLinearMap = P i' :=
      TauCeti.complexDeRhamCohomology.map_conj_hodgePiece J i.val.1 i.val.2
    let cEq := (TauCeti.complexDeRhamCohomology.conj
      (I := 𝓘(ℝ, Fin 4 → ℂ)) (M := M) (a + a)).toEquiv
    have hfr_eq : Module.finrank ℂ (P i) = Module.finrank ℂ (P i') := by
      let eSub : P i ≃ₛₗ[starRingEnd ℂ] P i' :=
        { toFun := fun x => ⟨cEq x.1, hconj_map ▸ ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨cEq.symm y.1, by
            have hy : y.1 ∈ (P i).map cEq.toLinearMap := hconj_map.symm ▸ y.2
            obtain ⟨x, hx, hxy⟩ := hy
            rw [← hxy]
            simpa using hx⟩
          left_inv := fun x => Subtype.ext (LinearEquiv.symm_apply_apply cEq x.1)
          right_inv := fun y => Subtype.ext (LinearEquiv.apply_symm_apply cEq y.1)
          map_add' := fun x y => Subtype.ext (map_add cEq x.1 y.1)
          map_smul' := fun r x => Subtype.ext (map_smulₛₗ cEq r x.1) }
      unfold Module.finrank
      rw [rank_eq_of_equiv_equiv (starRingEnd ℂ) eSub.toAddEquiv
        (Function.Involutive.bijective (f := starRingEnd ℂ) fun z => by simp)
        (fun r m => map_smulₛₗ eSub r m)]
    have hinf : P i ⊓ P i' = ⊥ := disjoint_iff.1 hdisj
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (P i) (P i')
    rw [hinf, finrank_bot, add_zero, ← hfr_eq] at hsup
    have hle : Module.finrank ℂ ↥(P i ⊔ P i') ≤ Module.finrank ℂ V :=
      Submodule.finrank_le (P i ⊔ P i')
    have hzero : Module.finrank ℂ (P i) = 0 := by omega
    exact Submodule.finrank_eq_zero.1 hzero
  have hPtop : P iaa = ⊤ := by
    have htop := hInt.submodule_iSup_eq_top
    rw [← htop]
    refine le_antisymm (le_iSup P iaa) (iSup_le fun i => ?_)
    by_cases hi : i = iaa
    · subst hi; exact le_rfl
    · rw [hoff i hi]; exact bot_le
  show (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) M).2 a a = ⊤
  rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
  change (P iaa).map f = ⊤
  rw [hPtop, Submodule.map_top, LinearMap.range_eq_top.2 hf.2]

end HodgeAtoms
