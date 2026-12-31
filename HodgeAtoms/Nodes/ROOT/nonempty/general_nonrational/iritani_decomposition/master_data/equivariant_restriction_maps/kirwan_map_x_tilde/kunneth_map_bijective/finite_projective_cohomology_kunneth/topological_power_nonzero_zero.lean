module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import Mathlib.GroupTheory.Complement
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import TauCeti.AlgebraicTopology.Cohomology.Point

open CategoryTheory MonoidalCategory

@[expose] public section

noncomputable section

namespace HodgeAtoms

@[blueprint "topological_power_nonzero_zero"]
theorem topologicalChernClass_cupPower_zero_ne_zero (n : ℕ) :
    let P := TopCat.of (TauCeti.ComplexProjectiveSpace n)
    let HP : ℕ → Type := fun d ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) d).obj (Opposite.op P)
    let t : HP 2 := complexIntegralClass P 2
      ((cochainModelComparison ℤ P 2).inv
        (integralLineFirstChernClass
          (TauCeti.ComplexProjectiveSpace n) ℂ (weightOneLineBundle n).Fiber
          (Module.finrank_self ℂ)))
    (singularCohomologyCupPower P t).1 0 ≠ 0 := by
  extract_lets P HP t
  -- The zeroth cup power is the class of the constant 0-cocycle with value 1.
  rw [(singularCohomologyCupPower P t).2.1]
  intro hc
  let pt : TopCat := TopCat.of PUnit
  let x : TauCeti.ComplexProjectiveSpace n :=
    TauCeti.ComplexProjectiveSpace.mk n
      ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ), by
        rw [mem_sphere_iff_norm, sub_zero, PiLp.norm_single, norm_one]⟩
  let f : pt ⟶ P := TopCat.ofHom (ContinuousMap.const PUnit x)
  have hpull :=
    TopCat.singularCohomologyMap_homologyπ_constSingularCocycle
      (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) f ℂ (𝟙 (ModuleCat.of ℂ ℂ))
  have hval :=
    TauCeti.singularCohomologyPointZeroIso_hom_constSingularCocycle
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) pt (𝟙 (ModuleCat.of ℂ ℂ))
  have hcpt :
      (pt.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        (pt.constSingularCocycle ℂ (𝟙 (ModuleCat.of ℂ ℂ))) = 0 := by
    rw [← hpull, hc]
    exact LinearMap.map_zero
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f 0).hom
  have hid : (𝟙 (ModuleCat.of ℂ ℂ) : (ModuleCat.of ℂ ℂ) ⟶ ModuleCat.of ℂ ℂ) = 0 := by
    rw [← hval, hcpt]
    exact LinearMap.map_zero
      (TauCeti.singularCohomologyPointZeroIso (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) pt).hom.hom
  have hZ : CategoryTheory.Limits.IsZero (ModuleCat.of ℂ ℂ) :=
    (CategoryTheory.Limits.IsZero.iff_id_eq_zero _).2 hid
  exact one_ne_zero <|
    ((ModuleCat.isZero_of_iff_subsingleton (R := ℂ) (M := ℂ)).1 hZ).allEq (1 : ℂ) 0

end HodgeAtoms
