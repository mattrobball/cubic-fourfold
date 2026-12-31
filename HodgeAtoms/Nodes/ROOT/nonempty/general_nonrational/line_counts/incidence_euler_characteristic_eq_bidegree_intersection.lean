module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_top_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_koszul_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_bidegree_cap_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_koszul_section_theorem
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
public import StacksFrontier.AlgebraicGeometry.Chow.Degrees.DegreeHomomorphism
public import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRule
import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegreeClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_length_eq_euler_characteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme.api
import HodgeAtoms.Nodes.def.chow.closed_subscheme_cycle.api

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The Koszul resolution of the four incidence coefficients computes the top intersection
    number from the Euler characteristic of the finite incidence scheme. The scheme `Z` carries
    the canonical structure over `Spec ℂ` inherited from the closed immersion into
    `P^a × P^b` and the canonical projection to `P^a` and then to the point. -/
@[blueprint "incidence_euler_characteristic_eq_bidegree_intersection"]
theorem incidence_euler_characteristic_eq_bidegree_intersection (a b : ℕ) (hab : a + b = 4)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (hfin : Finite (incidenceZeroIdeal a b F hhom M N).subscheme) :
    letI : (pullback (standardProjectiveO1 a).1.hom
        (standardProjectiveO1 b).1.hom).Over (Spec (.of ℂ)) :=
      ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
    letI : (incidenceZeroIdeal a b F hhom M N).subscheme.Over (Spec (.of ℂ)) :=
      Scheme.IdealSheafData.instOverSubscheme _
    Scheme.Modules.eulerCharBelow ℂ (incidenceZeroIdeal a b F hhom M N).subscheme
        (SheafOfModules.unit
          ((incidenceZeroIdeal a b F hhom M N).subscheme).ringCatSheaf) 1 =
      bidegreeTopIntersection a b hab := by
  classical
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  let Wover : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  have : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
  have : CompactSpace W := (quasiCompact_iff_compactSpace (W ↘ Spec (.of ℂ))).mp inferInstance
  let C := Stacks.Chow.fieldChowSituation ℂ
  have hδ0 : ∀ t : C.S, C.dimensionFunction t = 0 := fun _ => rfl
  have hδClosed : ∀ t : C.S, IsClosed ({t} : Set C.S) → C.dimensionFunction t = 0 :=
    fun _ _ => rfl
  have : JacobsonSpace C.S := inferInstanceAs (JacobsonSpace (Spec (.of ℂ)))
  have : Subsingleton C.S := inferInstanceAs (Subsingleton (Spec (.of ℂ)))
  obtain ⟨s, hz, hreg, hWdim⟩ := incidence_koszul_section a b hab F hhom M N hfin
  have hrank : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
      (bidegreeKoszulModule a b) 4 := bidegreeKoszulModule_rank_four a b
  let Zscheme := Stacks.RegularSectionSequence.zeroScheme W (bidegreeKoszulModule a b) s
  let zip := Zscheme.subschemeι
  have hZfin : Finite Zscheme.subscheme := by
    show Finite (Stacks.RegularSectionSequence.zeroScheme W (bidegreeKoszulModule a b) s).subscheme
    rw [hz]
    exact hfin
  have hZsupp : (Zscheme.support : Set W).Finite := by
    show ((Stacks.RegularSectionSequence.zeroScheme W (bidegreeKoszulModule a b) s).support : Set W).Finite
    rw [hz]
    rw [← (incidenceZeroIdeal a b F hhom M N).range_subschemeι]
    exact Set.finite_range _
  have hZfinMap : IsFinite (zip ≫ (W ↘ Spec (.of ℂ))) :=
    Scheme.IdealSheafData.isFinite_subschemeι_comp_of_finite_support ℂ Zscheme hZsupp
  have : JacobsonSpace Zscheme.subscheme := LocallyOfFiniteType.jacobsonSpace (zip ≫ (W ↘ Spec (.of ℂ)))
  have : DiscreteTopology Zscheme.subscheme := inferInstance
  -- The zero scheme is finite (it is `Z`), so its `δ`-dimension is at most `0`.
  have hZ : Stacks.Chow.schemeDeltaDimension C
      (zip ≫ (W ↘ Spec (.of ℂ))) ≤ ((0 : ℤ) : EInt) := by
    apply Stacks.Chow.schemeDeltaDimension_le_of_forall_point C (W ↘ Spec (.of ℂ)) zip
    intro z
    have hx : IsClosed ({zip z} : Set W) := by
      simpa only [Set.image_singleton] using zip.isClosedMap {z} isClosed_singleton
    exact (Stacks.Chow.relativeDimension_eq_zero_of_isClosed C hδClosed (W ↘ Spec (.of ℂ)) _ hx).le
  have h0fa9 := Stacks.Chow.chernCap_cap_fundamentalCycle_eq_zeroScheme C (W ↘ Spec (.of ℂ))
    (bidegreeKoszulModule a b) 4 s 4 hWdim hZ hreg
  have h0fa9' : (Stacks.Chow.GenuineChern.chernCap C 4 (W ↘ Spec (.of ℂ))
        (bidegreeKoszulModule a b) 4 (Fin.last 4))
        ((QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences C (W ↘ Spec (.of ℂ)) 4))
          (Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ)) (𝟙 W) 4)) =
      QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences C (W ↘ Spec (.of ℂ)) 0)
        (Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ))
          (Stacks.RegularSectionSequence.zeroScheme W (bidegreeKoszulModule a b) s).subschemeι 0) := by
    simpa using h0fa9
  -- Transport the zero-scheme closed immersion across `hz`.
  have hcyc : Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ))
        (Stacks.RegularSectionSequence.zeroScheme W (bidegreeKoszulModule a b) s).subschemeι 0 =
      Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ))
        (incidenceZeroIdeal a b F hhom M N).subschemeι 0 := by
    rw [hz]
  -- The closed subscheme cycle of `Z` is the cycle associated to its closed immersion.
  have hc := Chow.closedSubschemeCycle_zero_eq_stacks_of_finite C hδClosed (W ↘ Spec (.of ℂ))
    (incidenceZeroIdeal a b F hhom M N).subschemeι
  -- The fundamental connection to `eulerCharBelow`.
  have hL := incidence_length_eq_euler_characteristic a b F hhom M N hfin
  have hB := incidence_bidegree_cap_degree a b hab
  let Ie := incidenceZeroIdeal a b F hhom M N
  let ι := Ie.subschemeι
  calc Scheme.Modules.eulerCharBelow ℂ (incidenceZeroIdeal a b F hhom M N).subscheme
        (SheafOfModules.unit ((incidenceZeroIdeal a b F hhom M N).subscheme).ringCatSheaf) 1
      = incidenceZeroLength a b F hhom M N := hL.symm
    _ = AlgebraicCycle.degree (W ↘ Spec (.of ℂ))
          (Chow.closedSubschemeCycle ι 0).val :=
        incidenceZeroLength_eq_degree a b F hhom M N
    _ = AlgebraicCycle.degree (W ↘ Spec (.of ℂ))
          (Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ)) ι 0).val :=
        congrArg (AlgebraicCycle.degree (W ↘ Spec (.of ℂ))) hc
    _ = Stacks.Chow.chowDegree C hδ0 (W ↘ Spec (.of ℂ)) (IsLocalRing.closedPoint ℂ)
          (QuotientAddGroup.mk'
            (Stacks.Chow.rationalEquivalences C (W ↘ Spec (.of ℂ)) 0)
            (Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ)) ι 0)) := by
        rw [← Stacks.Chow.cycleDegree_eq_degree C hδ0 (W ↘ Spec (.of ℂ))
            (IsLocalRing.closedPoint ℂ)
            (Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ)) ι 0),
          ← Stacks.Chow.chowDegree_mk C hδ0 (W ↘ Spec (.of ℂ)) (IsLocalRing.closedPoint ℂ)
            (Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ)) ι 0)]
    _ = Stacks.Chow.chowDegree C hδ0 (W ↘ Spec (.of ℂ)) (IsLocalRing.closedPoint ℂ)
          (QuotientAddGroup.mk'
            (Stacks.Chow.rationalEquivalences C (W ↘ Spec (.of ℂ)) 0)
            (Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ))
              (Stacks.RegularSectionSequence.zeroScheme W (bidegreeKoszulModule a b) s).subschemeι
              0)) := by
        rw [← hcyc]
    _ = Stacks.Chow.chowDegree C hδ0 (W ↘ Spec (.of ℂ)) (IsLocalRing.closedPoint ℂ)
          (Stacks.Chow.GenuineChern.chernCap C 4 (W ↘ Spec (.of ℂ)) (bidegreeKoszulModule a b) 4
            (Fin.last 4)
            (QuotientAddGroup.mk'
              (Stacks.Chow.rationalEquivalences C (W ↘ Spec (.of ℂ)) 4)
              (Stacks.Chow.cycleAssociatedToClosedSubscheme C (W ↘ Spec (.of ℂ)) (𝟙 W) 4))) := by
        rw [← h0fa9']
    _ = bidegreeTopIntersection a b hab := hB

end HodgeAtoms
