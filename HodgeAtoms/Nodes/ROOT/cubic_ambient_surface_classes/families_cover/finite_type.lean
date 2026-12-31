module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.incidence
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.FiniteType

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The coefficient parameters are of finite type and the incidence projection is proper
and locally of finite presentation. -/
@[blueprint "projective_generator_incidence_finite_type"]
theorem universalGeneratorIncidence_finiteType {K σ ι : Type} [Field K] [Finite σ] [Finite ι]
    {B X : Scheme.{0}} (p : B ⟶ Spec (.of K)) (π : X ⟶ B)
    [LocallyOfFiniteType p] [QuasiCompact p] [IsProper π] [LocallyOfFinitePresentation π]
    (a : X ⟶ Proj (homogeneousSubmodule σ K)) (ha : a ≫ Proj.projToSpec σ K = π ≫ p)
    (d : ι → ℕ) :
    let A := MvPolynomial (Σ j, {m : σ →₀ ℕ // m.degree = d j}) K
    let c := Spec.map (CommRingCat.ofHom (algebraMap K A))
    let q := pullback.fst p c
    let W := universalGeneratorIncidence p π a ha d
    LocallyOfFiniteType (q ≫ p) ∧ QuasiCompact (q ≫ p) ∧
      IsProper (W.hom ≫ pullback.fst q π) ∧ LocallyOfFinitePresentation (W.hom ≫ pullback.fst q π) := by
  classical
  intro A c q W
  letI := Fintype.ofFinite ι
  letI (j : ι) := (Finsupp.finite_of_degree_eq (σ := σ) (d j)).fintype
  haveI : LocallyOfFiniteType c := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  haveI : QuasiCompact c := inferInstanceAs (QuasiCompact (Spec.map _))
  haveI : LocallyOfFiniteType (q ≫ p) := inferInstance
  haveI : IsLocallyNoetherian (pullback p c) :=
    LocallyOfFiniteType.isLocallyNoetherian (q ≫ p)
  haveI : IsClosedImmersion W.hom := universalGeneratorIncidence_isClosedImmersion p π a ha d
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end HodgeAtoms
