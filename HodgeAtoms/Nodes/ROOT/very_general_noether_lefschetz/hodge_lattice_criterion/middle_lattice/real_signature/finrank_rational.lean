module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import SymplecticGeometry.Geometry.Manifold.Projectivization.Hypersurface.BettiNumber
import SymplecticGeometry.Geometry.Manifold.Projectivization.Hypersurface.EulerCharacteristic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology_public.complex_points_compact_topology
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian

public section

open AlgebraicGeometry CategoryTheory

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- The fourth rational Betti number of a smooth cubic fourfold is `23`: rational singular
cohomology in degree `4` of its complex points has rational dimension `23`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.middle_lattice.real_signature.finrank_rational"]
theorem ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.middle_lattice.real_signature.finrank_rational
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) :=
      («def.cubic_fourfold» F hF hhom hSmooth).2.1
    letI : AlgebraicGeometry.IsIntegral Y.left := (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : IsProjective Y.hom := HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    let X := AlgebraicGeometry.ComplexPoint Y
    let Xtop := TopCat.of X
    Module.finrank ℚ (Xtop.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4) = 23 := by
  intro Y X Xtop
  have hFhom : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
  have eval_pderiv_dehomogenize_eq : ∀ (j : Fin 6) (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (i : Fin 5)
      (v : Fin 6 → ℂ), v j ≠ 0 → ∀ P : MvPolynomial (Fin 6) ℂ,
      let g : Fin 6 → MvPolynomial (Fin 5) ℂ := fun k =>
        if hk : k = j then MvPolynomial.C 1 else MvPolynomial.X (e.symm ⟨k, hk⟩)
      MvPolynomial.eval (fun k => v (e k).1 / v j)
        (MvPolynomial.pderiv i (MvPolynomial.eval₂Hom (algebraMap ℂ _) g P)) =
      MvPolynomial.eval (fun k => v k / v j) (MvPolynomial.pderiv (e i).1 P) := by
    intro j e i v hvj P g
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
      simp only [map_add, hp, hq]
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
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        MvPolynomial.eval₂Hom_X', MvPolynomial.pderiv_X, MvPolynomial.eval_X,
        hval, hev_p, hp, hpderiv_g]
      by_cases hki : k = (e i).1
      · subst hki; simp
      · simp [hki]
  let Xhyp : SymplecticGeometry.SmoothProjectiveHypersurface 4 3 := {
    poly := F
    isHomogeneous := hFhom
    smooth := fun L hL => by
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
      exact right_ne_zero_of_mul hne }
  have hSet : Xhyp.carrier = TauCeti.complexProjectiveZeroLocus (fun _ : Fin 1 => F) := by
    ext L
    rw [Xhyp.mem_carrier_iff, TauCeti.mem_complexProjectiveZeroLocus_iff_eval_rep (fun _ => hFhom)]
    exact ⟨fun h _ => h, fun h => h 0⟩
  obtain ⟨_, _, _, _, _, ⟨eZ⟩⟩ :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology»
      F hF hhom hSmooth
  let eHomeo : Xhyp ≃ₜ X := (Homeomorph.setCongr hSet).trans eZ
  have hbX : TauCeti.bettiNumber ℚ Xhyp 4 = 23 := by
    have hchi := Xhyp.eulerChar_eq
    have hchi27 : ((3 : ℕ) : ℤ) * (∑ j ∈ Finset.range (4 + 1),
        (((4 + 2).choose (4 - j) : ℕ) : ℤ) * (-((3 : ℕ) : ℤ)) ^ j) = 27 := by decide
    rw [hchi27] at hchi
    have hmid := Xhyp.bettiNumber_middle (by norm_num : (3 : ℕ) ≠ 0)
    rw [hchi, if_pos (show Even (4 : ℕ) from ⟨2, rfl⟩)] at hmid
    norm_num at hmid
    exact_mod_cast hmid
  have hbM : TauCeti.bettiNumber ℚ X 4 = 23 := by
    rw [← eHomeo.toHomotopyEquiv.bettiNumber_eq (k := ℚ) (j := 4)]
    exact hbX
  have hfinHom : Module.finrank ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 4).obj
        (ModuleCat.of ℚ ℚ)).obj Xtop) = 23 := by
    simpa [TauCeti.bettiNumber_def, Xtop] using hbM
  rw [(TopCat.singularCohomologyDualEquiv (k := ℚ) Xtop 4).finrank_eq,
    Subspace.dual_finrank_eq, hfinHom]
