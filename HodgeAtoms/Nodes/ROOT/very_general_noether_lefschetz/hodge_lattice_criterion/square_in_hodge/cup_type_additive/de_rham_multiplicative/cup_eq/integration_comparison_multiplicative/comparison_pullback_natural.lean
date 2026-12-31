module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period

@[expose] public section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Naturality of the complex de Rham comparison under pullback by a smooth map. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_pullback_natural"]
theorem complexDeRhamComparison_pullback
    {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M N : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
    [ChartedSpace H' N] [IsManifold J ∞ N]
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (n : ℕ)
    (theta : TauCeti.complexClosedForms J N n)
    (xi : TauCeti.complexClosedForms I M n)
    (hxi : (xi : TauCeti.SmoothForm I M ℂ n) =
      TauCeti.SmoothForm.mpullback f hf (theta : TauCeti.SmoothForm J N ℂ n)) :
    HodgeAtoms.complexDeRhamComparison I M n
            (TauCeti.complexDeRhamCohomology.mk I n xi) =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) n
        (HodgeAtoms.complexDeRhamComparison J N n
            (TauCeti.complexDeRhamCohomology.mk J n theta)) := by
  let A := ModuleCat.of ℂ ℂ
  let X := TopCat.of M
  let Y := TopCat.of N
  let g : X ⟶ Y := TopCat.ofHom ⟨f, hf.continuous⟩
  let a := HodgeAtoms.complexDeRhamComparison J N n (TauCeti.complexDeRhamCohomology.mk J n theta)
  let d := HodgeAtoms.complexDeRhamComparison I M n (TauCeti.complexDeRhamCohomology.mk I n xi)
  let C := (TauCeti.smoothSingularSubcomplex I M : SSet).chainComplex A
  let D := (TauCeti.smoothSingularSubcomplex J N : SSet).chainComplex A
  let S : C ⟶ D := SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f hf) A
  let i := TauCeti.smoothSingularHomologyIso I M A n
  let j := TauCeti.smoothSingularHomologyIso J N A n
  let _ : Injective A := Module.injective_object_of_injective_module ℂ ℂ
    (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  have hβ : xi.val.val = TauCeti.mpullback I J f theta.val.val :=
    (congrArg Subtype.val hxi).trans (TauCeti.SmoothForm.coe_mpullback f hf theta.val)
  change d = TopCat.singularCohomologyMap g n a
  apply (X.singularKronecker_bijective (R := A) (M := A) ℂ n).injective
  rw [TopCat.singularKronecker_naturality]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := i.toLinearEquiv.surjective v
  obtain ⟨z, rfl⟩ := C.moduleCat_homologyπ_surjective n w
  let z' := HomologicalComplex.cyclesMap S n z
  have hπ : SSet.homologyMap (TauCeti.smoothSingularSubcomplexMap f hf) A n (C.homologyπ n z) =
      D.homologyπ n z' :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality S n) z
  have hi : D.iCycles n z' = S.f n (C.iCycles n z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i S n) z
  have hnat := ConcreteCategory.congr_hom
    (TauCeti.smoothSingularHomologyIso_hom_naturality A hf n) (C.homologyπ n z)
  change (X.singularKronecker (R := A) (M := A) ℂ n d).hom (i.hom (C.homologyπ n z)) =
      (Y.singularKronecker (R := A) (M := A) ℂ n a).hom
        (SSet.homologyMap (TopCat.toSSet.map g) A n (i.hom (C.homologyπ n z)))
  change SSet.homologyMap (TopCat.toSSet.map g) A n (i.hom (C.homologyπ n z)) =
    j.hom (SSet.homologyMap (TauCeti.smoothSingularSubcomplexMap f hf) A n (C.homologyπ n z)) at hnat
  rw [hnat, hπ]
  rw [HodgeAtoms.complexDeRhamComparison_period I M n xi z,
    HodgeAtoms.complexDeRhamComparison_period J N n theta z', hi, hβ]
  exact (TauCeti.integrationCochain_chainComplexMap_apply (R := ℂ) hf theta.val.val
    (C.iCycles n z)).symm

end HodgeAtoms
