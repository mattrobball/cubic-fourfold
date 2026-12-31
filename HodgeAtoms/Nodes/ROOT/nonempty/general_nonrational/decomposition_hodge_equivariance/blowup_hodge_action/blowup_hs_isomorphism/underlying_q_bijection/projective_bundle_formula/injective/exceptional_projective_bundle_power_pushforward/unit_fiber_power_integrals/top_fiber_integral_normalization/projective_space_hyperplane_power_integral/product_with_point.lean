module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.H1k
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWNoeth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.instWProper
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.hW_int
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.cut_r
import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles
import StacksFrontier.AlgebraicGeometry.Constructions.ProjOfPolynomialOneVariable
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import TauCeti.AlgebraicGeometry.ResidueDegree

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

namespace BidegProj

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective space of dimension zero over the complex numbers is the point `Spec ℂ`. -/
theorem isIso_projectiveZero_hom : IsIso (P 0).hom := by
  rw [hToSpec]
  have h1 : IsIso (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) ℂ)) :=
    Stacks.AlgebraicGeometry.ProjectiveSpace.isIso_toSpecZero_oneVariable (A := ℂ)
  have h2 : IsIso (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) ℂ 0))) := by
    refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun a b hab => ?_, ?_⟩
    · exact MvPolynomial.C_injective (Fin (0 + 1)) ℂ (congrArg Subtype.val hab)
    · rintro ⟨p, hp⟩
      have hp' := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (Nat.le_zero.mp ((MvPolynomial.mem_homogeneousSubmodule 0 p).mp hp).totalDegree_le)
      exact ⟨_, Subtype.ext hp'.symm⟩
  change IsIso (Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) ℂ 0))))
  infer_instance

/-- The zero-cycle class `c₁(𝒪(1))^n ∩ [ℙⁿ × ℙ⁰]` has degree one, where `𝒪(1)` is pulled back
from the first factor. -/
theorem degree_hyperplanePower_product_point (n : ℕ) :
    haveI := (H1k n 0).property
    (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ (W n 0)).1
      (ChernOperators.chernCapPow ℂ (H1k n 0).obj n 0
        (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W n 0)) ((0 : ℤ) + n)))) = 1 := by
  classical
  have hCut : ∀ (k : ℕ) (_ : k = 0 + n),
      ∃ (f : W 0 0 ⟶ W k 0) (_ : IsClosedImmersion f) (_ : f.IsOver (Spec (CommRingCat.of ℂ))),
        haveI := (H1k k 0).property
        ChernOperators.chernCapPow ℂ (H1k k 0).obj n 0
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W k 0)) ((0 : ℤ) + n))) =
          ChowGroup.pushforward f
            (cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 (W 0 0)) 0)) := by
    rintro _ rfl
    obtain ⟨f, hf, hfO, -, -, h⟩ := hCutL_pow 0 0 n
    exact ⟨f, hf, hfO, h⟩
  obtain ⟨f, hf, hfO, h⟩ := hCut n (Nat.zero_add n).symm
  rw [h, hDegPush f]
  have hIso0 : IsIso (P 0).hom := isIso_projectiveZero_hom
  have hIso : IsIso (W 0 0 ↘ Spec (CommRingCat.of ℂ)) := by
    change IsIso (pullback.fst (P 0).hom (P 0).hom ≫ (P 0).hom)
    infer_instance
  rw [HodgeAtoms.Chow.properDegreeOfZeroCycles_cycleClass]
  refine (congrArg (cyclesDegree ℂ (W 0 0)) (hFundSingle (X := W 0 0) 0 (hW_dim 0 0))).trans ?_
  refine (cyclesDegree_single ℂ _).trans ?_
  rw [Scheme.Hom.residueDegree_eq_one_of_isIso_morphismRestrict (W 0 0 ↘ Spec (CommRingCat.of ℂ))
    (U := ⊤) trivial]
  norm_num

end BidegProj

end HodgeAtoms
