module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.noether_lefschetz_of_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.residual_line
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

public section

open AlgebraicGeometry

namespace HodgeAtoms

/-- Some smooth cubic in complex projective five-space has rational Hodge classes
in each degree `2a`, `0 ≤ a ≤ 4`, exactly the line spanned by the `a`-th cup power
of its hyperplane class, with the unit in degree zero. -/
@[blueprint "ROOT.nonempty.general_exists"]
theorem existsNoetherLefschetzGeneralCubic :
    ∃ (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
      (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
      (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2),
      letI : SmoothOfRelativeDimension 4 ((«def.cubic_fourfold» F hF hhom hsmooth).2.1).hom :=
        cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
      noetherLefschetzGeneral F hF hhom hsmooth := by
  have : Fintype {d : Fin 6 →₀ ℕ // d.degree = 3} := Fintype.ofFinite _
  obtain ⟨a₀, r, hr, Good, hGood, h⟩ := cubicHodgeLine_residual
  obtain ⟨a, ha⟩ := (dense_of_mem_residual hGood).inter_open_nonempty _ Metric.isOpen_ball
    ⟨a₀, Metric.mem_ball_self hr⟩
  obtain ⟨E, -, hline⟩ := h a ha
  exact ⟨E.form, E.ne_zero, E.mem_homogeneous, E.smooth,
    noetherLefschetzGeneral_of_hodgeLine E.form E.ne_zero E.mem_homogeneous E.smooth hline⟩

end HodgeAtoms
