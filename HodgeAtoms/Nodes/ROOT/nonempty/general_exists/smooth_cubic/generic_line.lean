module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.line_criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.nowhere_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.fermat
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.class_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.derivative_negative
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.equation_of_gradient
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_square_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.period_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.transport_type

public section

open MvPolynomial TauCeti Filter Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

namespace SmoothCubicEquation

/-- **Noether-Lefschetz for cubic fourfolds near the Fermat cubic.** Let `P j` be finitely many
homogeneous cubic polynomials in six variables that span the cubic forms. There are a point `a₀`, a
positive radius `r` and a residual set of coefficients such that for each `a` in this set and in the ball
of radius `r` around `a₀` the polynomial `∑ a j • P j` is the equation of a smooth cubic fourfold on which
the rational classes of type `(2,2)` are the rational multiples of the square of the hyperplane class. -/
@[blueprint "nl_residual_line"]
theorem exists_ball_residual_line {J : Type*} [Fintype J]
    (P : J → MvPolynomial (Fin (3 + 1 + 2)) ℂ) (hP : ∀ j, (P j).IsHomogeneous (2 + 1))
    (hspan : ∀ G : MvPolynomial (Fin (3 + 1 + 2)) ℂ, G.IsHomogeneous (2 + 1) →
      ∃ D : J → ℂ, ∑ j, D j • P j = G) :
    ∃ (a₀ : J → ℂ) (r : ℝ), 0 < r ∧ ∃ Good ∈ residual (J → ℂ), ∀ a ∈ Metric.ball a₀ r ∩ Good,
      ∃ E : SmoothCubicEquation, E.form = ∑ j, a j • P j ∧
        cubicHodgeClassesInHyperplaneSquareLine E.form E.ne_zero E.mem_homogeneous E.smooth := by
  classical
  obtain ⟨F₀, hF⟩ := exists_fermatEquation
  obtain ⟨a₀, ha₀⟩ := hspan (∑ i, X i ^ 3) fermatCubic_isHomogeneous
  obtain ⟨n, β, hβ, hcount⟩ := F₀.exists_class_space
  obtain ⟨r, hr, R, hR, hRv, Per, hPs, hPd, hnear⟩ :=
    exists_period_data P hP F₀ hF a₀ (hF.trans ha₀.symm) β
  obtain ⟨h, hh, -⟩ := hβ F₀.kahlerSquare
  obtain ⟨B, hB⟩ := F₀.exists_pairing_bilinear
  let q : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) →ₗ[ℝ] ℝ := B.compl₁₂ β β
  have hq (v w) : q v w = F₀.pairing (β v) (β w) := hB _ _
  have hne (v : Fin n → ℝ) (hv : v ≠ 0) : F₀.realClass 4 (β v) ≠ 0 := by
    intro hz
    refine hv ((hβ 0).unique (y₁ := v) (y₂ := 0) ?_ ?_)
    · simp only [hz, map_zero]
    · simp only [map_zero]
  -- the parameters of type `(2,2)` at a nearby cubic
  have hT (a : J → ℂ) : ∃ T : Submodule ℝ (Fin n → ℝ), a ∈ Metric.ball a₀ r →
      ∃ (E : SmoothCubicEquation)
        (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ E.Points),
        E.form = ∑ j, a j • P j ∧
        F₀.realClass 2 (TauCeti.closedForms.mpullback ψ ψ.contMDiff 2 E.closedKahlerForm) =
          F₀.realClass 2 F₀.closedKahlerForm ∧
        (∀ v, v ∈ T ↔
          E.complexClass (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 (β v)) ∈
            (deRhamClass (E := Fin 4 → ℂ) E.Points).2 2 2) ∧ ∀ v ∈ T, Per a v = 0 := by
    by_cases ha : a ∈ Metric.ball a₀ r
    · obtain ⟨E, ψ, hE, hψ, hv⟩ := hnear a ha
      obtain ⟨T, hT⟩ := exists_type_submodule ψ β
      exact ⟨T, fun _ => ⟨E, ψ, hE, hψ, hT, fun v hvT => hv v ((hT v).mp hvT)⟩⟩
    · exact ⟨⊥, fun h => absurd h ha⟩
  choose T hT using hT
  have hev : ∀ᶠ a in 𝓝 a₀, a ∈ Metric.ball a₀ r := Metric.ball_mem_nhds a₀ hr
  obtain ⟨r', hr', Good, hGood, hline⟩ := exists_ball_residual Per a₀ (hPs.contDiffAt.of_le (by simp)) q
    h (by
      rw [hq, F₀.pairing_congr hh hh]
      exact F₀.pairing_kahlerSquare_pos.ne') T
    (hev.mono fun a ha => by
      obtain ⟨E, ψ, -, hψ, hTa, -⟩ := hT a ha
      exact (hTa h).mpr (complexClass_transport_kahlerSquare_mem ψ hψ _ hh))
    (hev.mono fun a ha => by
      obtain ⟨E, ψ, -, -, -, hPer⟩ := hT a ha
      exact hPer)
    (hev.mono fun a ha v hv hvh hv0 => by
      obtain ⟨E, ψ, -, hψ, hTa, -⟩ := hT a ha
      rw [hq]
      exact pairing_self_pos_of_transport ψ hψ (β v) (β h) hh ((hTa v).mp hv)
        ((hq v h).symm.trans hvh) (hne v hv0))
    (fun v hv0 hvh hD => by
      rw [hq]
      refine pairing_self_neg_of_derivatives P hspan F₀ hF R hR hRv (β v) (hPd v hD) ?_ (hne v hv0)
      exact (F₀.pairing_congr rfl hh.symm).trans ((hq v h).symm.trans hvh))
    hcount
  refine ⟨a₀, min r r', lt_min hr hr', Good, hGood, fun a ha => ?_⟩
  obtain ⟨E, ψ, hE, hψ, hTa, -⟩ := hT a (Metric.ball_subset_ball (min_le_left _ _) ha.1)
  refine ⟨E, hE, E.hodgeClassesInLine_of_forms fun b hb hrat => ?_⟩
  let c := TauCeti.closedForms.mpullback ψ ψ.contMDiff 4 b
  obtain ⟨v, hv, -⟩ := hβ c
  have hback : E.realClass 4 (TauCeti.closedForms.mpullback ψ.symm ψ.symm.contMDiff 4 (β v)) =
      E.realClass 4 b := by
    refine realClass_eq_of_mpullback ψ ?_
    rw [mpullback_mpullback_symm]
    exact hv
  have hvT : v ∈ T a := by
    rw [hTa]
    rw [E.complexClass_eq_coefficientMap] at hb ⊢
    rwa [hback]
  have hvS : ∃ u, coefficientMap (algebraMap ℚ ℝ) (TopCat.of F₀.Points) 4 u =
      F₀.realClass 4 (β v) := by
    rw [hv]
    exact exists_rational_mpullback ψ ψ.contMDiff hrat
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (hline a ⟨Metric.ball_subset_ball (min_le_right _ _) ha.1, ha.2⟩ v hvS hvT)
  refine ⟨t, (realClass_eq_of_mpullback ψ (b' := t • E.kahlerSquare) ?_).trans (map_smul _ _ _)⟩
  rw [map_smul, map_smul, realClass_mpullback_kahlerSquare ψ hψ, ← hh, ← map_smul, ← map_smul, ht]
  exact hv.symm

end SmoothCubicEquation

end HodgeAtoms
