module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.borel_fibre_inclusion_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
import TauCeti.Topology.Covering.BalancedProduct.Basic
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance

public section

open CategoryTheory

namespace HodgeAtoms

/-- The stage-zero restriction map from the Borel model to the fibre is surjective in degree
zero. -/
theorem borelStageRes_zero_surjective (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z]
    (a : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0) :
    ∃ v : (borelApproximation Z 0).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0,
      borelStageRes Z 0 0 v = a := by
  classical
  let P := borelApproximation PUnit.{1} 0
  have hsub : Subsingleton P := by
    constructor
    intro x y
    induction x using TauCeti.BalancedProduct.ind with
    | h ex px =>
      induction y using TauCeti.BalancedProduct.ind with
      | h ey py =>
        have hx0 : ex.1 0 ≠ 0 := by
          intro h0
          apply ex.2
          funext i
          have hi : i = 0 := by
            apply Fin.ext
            have := i.isLt
            omega
          rw [hi]
          exact h0
        have hy0 : ey.1 0 ≠ 0 := by
          intro h0
          apply ey.2
          funext i
          have hi : i = 0 := by
            apply Fin.ext
            have := i.isLt
            omega
          rw [hi]
          exact h0
        let t : ℂˣ := Units.mk0 (ex.1 0 / ey.1 0) (div_ne_zero hx0 hy0)
        have ht : t • ey = ex := by
          apply Subtype.ext
          funext i
          have hi : i = 0 := by
            apply Fin.ext
            have := i.isLt
            omega
          rw [hi]
          change (t : ℂ) * ey.1 0 = ex.1 0
          rw [show (t : ℂ) = ex.1 0 / ey.1 0 from rfl]
          exact div_mul_cancel₀ (ex.1 0) hy0
        exact TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
          ⟨t, ht, Subsingleton.elim (t • py) px⟩
  let p : borelApproximation Z 0 ⟶ borelApproximation PUnit.{1} 0 :=
    borelApproximationMap (ContinuousMap.const Z PUnit.unit)
      (fun _ _ => Subsingleton.elim _ _) 0
  obtain ⟨b, e, he⟩ := borelFibreInclusionHomeomorph Z 0
  let X : Type := (borelApproximation Z 0 : Type)
  have hset : {x : X | p x = b} = Set.univ := by
    apply Set.ext
    intro x
    constructor
    · intro _
      trivial
    · intro _
      exact Subsingleton.elim (p x) b
  let eFiber : ({x : X | p x = b} : Type) ≃ₜ X :=
    (Homeomorph.setCongr hset).trans (Homeomorph.Set.univ X)
  let h : Z ≃ₜ X := e.trans eFiber
  have hcoe : ∀ y : Z, h y = borelFibreInclusion Z 0 y := by
    intro y
    exact he y
  have hmap : TopCat.ofHom h.toContinuousMap = borelFibreInclusion Z 0 := by
    ext y
    exact hcoe y
  haveI : CategoryTheory.IsIso
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom h.toContinuousMap) 0) :=
    h.toHomotopyEquiv.isIso_singularCohomologyMap
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 0
  haveI : CategoryTheory.IsIso
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z 0) 0) := by
    rw [← hmap]
    infer_instance
  have hbij : Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (borelFibreInclusion Z 0) 0).hom :=
    ConcreteCategory.bijective_of_isIso _
  obtain ⟨v, hv⟩ := hbij.2 a
  refine ⟨v, ?_⟩
  rw [borelStageRes_apply]
  exact hv

end HodgeAtoms
