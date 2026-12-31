module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme.api
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle.api
import StacksFrontier.AlgebraicGeometry.Chow.Degrees.ZeroCycleDegreeClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.FlatPullbackPrincipalDivisor
import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.IdealSheaf.Over

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

/-- For a finite incidence scheme, its Chow degree is its coherent Euler characteristic. -/
@[blueprint "incidence_length_eq_euler_characteristic"]
theorem incidence_length_eq_euler_characteristic (a b : ℕ)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (hfin : Finite (incidenceZeroIdeal a b F hhom M N).subscheme) :
    incidenceZeroLength a b F hhom M N =
      @Scheme.Modules.eulerCharBelow ℂ _
        (incidenceZeroIdeal a b F hhom M N).subscheme
        ⟨(incidenceZeroIdeal a b F hhom M N).subschemeι ≫
          (pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
            (standardProjectiveO1 a).1.hom)⟩
        (SheafOfModules.unit (incidenceZeroIdeal a b F hhom M N).subscheme.ringCatSheaf) 1 := by
  classical
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  let p := W ↘ Spec (.of ℂ)
  have : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace W := (quasiCompact_iff_compactSpace p).mp inferInstance
  let I : W.IdealSheafData := incidenceZeroIdeal a b F hhom M N
  have : Finite I.subscheme := hfin
  have hs : (I.support : Set W).Finite := by
    rw [← I.range_subschemeι]
    exact Set.finite_range _
  have hf : IsFinite (I.subschemeι ≫ p) :=
    Scheme.IdealSheafData.isFinite_subschemeι_comp_of_finite_support ℂ I hs
  have : IsFinite (I.subscheme ↘ Spec (.of ℂ)) := hf
  have : JacobsonSpace I.subscheme := LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ p)
  have : DiscreteTopology I.subscheme := inferInstance
  let C := Stacks.Chow.fieldChowSituation ℂ
  have hδ : ∀ t : C.S, IsClosed ({t} : Set C.S) → C.dimensionFunction t = 0 :=
    fun _ _ => rfl
  have hdim : Stacks.Chow.schemeDeltaDimension C (I.subschemeι ≫ p) ≤ ((0 : ℤ) : EInt) := by
    apply Stacks.Chow.schemeDeltaDimension_le_of_forall_point C p I.subschemeι
    intro z
    have hx : IsClosed ({I.subschemeι z} : Set W) := by
      simpa only [Set.image_singleton] using
        I.subschemeι.isClosedMap {z} isClosed_singleton
    exact (Stacks.Chow.relativeDimension_eq_zero_of_isClosed C hδ p _ hx).le
  obtain ⟨s⟩ := Stacks.Chow.nonempty_fieldChowSituation_base ℂ
  have hdeg := Stacks.Chow.cycleDegree_cycleAssociatedToClosedSubscheme_eq_finrank_globalSections
    ℂ p I hdim s
  letI : Algebra ℂ Γ(I.subscheme, ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ (I.subschemeι ≫ p).appTop).hom.toAlgebra
  have hχ := Scheme.Hom.eulerCharBelow_pushforward_structureSheaf I.subschemeι ℂ s 0
  have he := Scheme.Hom.eulerCharBelow_pushforward I.subschemeι ℂ
    (SheafOfModules.unit I.subscheme.ringCatSheaf) 1
  have hf' := Scheme.Hom.finrank_eq_finrank_of_field (I.subscheme ↘ Spec (.of ℂ)) rfl s
  have hχ' := (he.symm.trans hχ).trans (congrArg (fun n : ℕ => (n : ℤ)) hf')
  have : Subsingleton C.S := inferInstanceAs (Subsingleton (Spec (.of ℂ)))
  have : JacobsonSpace C.S := inferInstanceAs (JacobsonSpace (Spec (.of ℂ)))
  have hc := Chow.closedSubschemeCycle_zero_eq_stacks_of_finite C hδ p I.subschemeι
  have hd := Stacks.Chow.cycleDegree_eq_degree C (fun _ => rfl) p s
    (Stacks.Chow.cycleAssociatedToClosedSubscheme C p I.subschemeι 0)
  exact (incidenceZeroLength_eq_degree a b F hhom M N).trans <|
    (congrArg (AlgebraicCycle.degree p) hc).trans <|
      hd.symm.trans (hdeg.trans hχ'.symm)

end HodgeAtoms
