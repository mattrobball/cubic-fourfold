module

public import Mathlib.Basic.Complex.Basic

public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

import Other.RingTheory.IntegralPrimitiveElement
import HodgeConjecture.Mathlib.Algebra.PolynomialCatenary
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.smooth_pointed_curve_cover.normalization_cover.normal_affine_curve_finite_cover"]
theorem normal_affine_curve_finite_cover
    (A : Type*) [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.FiniteType ℂ A]
    (h_dim : ringKrullDim A = 1) :
    Module.Finite A (integralClosure A (FractionRing A)) ∧
      IsDedekindDomain (integralClosure A (FractionRing A)) := by
  classical
  let N := Classical.choice (Algebra.exists_complexNoetherNormalization A)
  let P := MvPolynomial (Fin N.dimension) ℂ
  let F := FractionRing P
  let K := FractionRing A
  have hPdim : ringKrullDim P = (N.dimension : WithBot ℕ∞) := by
    simp [P]
  let : Algebra P A := N.hom.toAlgebra
  let : Module.Finite P A := N.finite
  let : Algebra.IsIntegral P A := Algebra.IsIntegral.of_finite P A
  have hAdim : ringKrullDim A = ringKrullDim P :=
    PolynomialCatenary.ringKrullDim_eq_of_isIntegral_of_injective N.injective
  have hNdim : N.dimension = 1 := by
    have h : (N.dimension : WithBot ℕ∞) = 1 := by
      calc
        (N.dimension : WithBot ℕ∞) = ringKrullDim P := hPdim.symm
        _ = ringKrullDim A := hAdim.symm
        _ = 1 := h_dim
    exact_mod_cast h
  have hPdimLE : ringKrullDim P ≤ 1 := by
    rw [hPdim, hNdim]
    exact le_rfl
  let : Ring.KrullDimLE 1 P := Ring.krullDimLE_iff.mpr hPdimLE
  let : Ring.DimensionLEOne P :=
    { maximalOfPrime := fun hne hp => hp.isMaximal_of_ne_bot hne }
  have hAdimLEOne : Ring.DimensionLEOne A :=
    Ring.DimensionLEOne.of_isIntegral P A
  let : SMul P K := (Algebra.compHom K N.hom.toRingHom).toSMul
  let : Algebra P K := Algebra.compHom K N.hom.toRingHom
  let : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : FaithfulSMul P K :=
    (faithfulSMul_iff_algebraMap_injective P K).mpr
      ((IsFractionRing.injective A K).comp N.injective)
  let : Algebra F K := N.fractionFieldAlgebra
  let : FiniteDimensional F K := N.finiteDimensionalFractionFields
  let : Algebra.IsSeparable F K := N.separableFractionFields
  have hfinitePD : Module.Finite P (integralClosure P K) := by
    exact IsIntegralClosure.finite P F K (integralClosure P K)
  let B := integralClosure A K
  let D := integralClosure P K
  let : Algebra P B := Algebra.compHom B (algebraMap P A)
  let : IsScalarTower P A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hclosure_le : ∀ x : B, (x.1 : K) ∈ D := by
    intro x
    change IsIntegral P (x.1 : K)
    exact isIntegral_trans (R := P) (x.1 : K) x.2
  let f : B →ₗ[P] D :=
    { toFun := fun x => ⟨x.1, hclosure_le x⟩
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    change (f x).1 = (f y).1
    exact congrArg Subtype.val h
  have hfinitePB : Module.Finite P B := Module.Finite.of_injective f hf
  have hfiniteAB : Module.Finite A B := by
    have hfgP : (⊤ : Submodule P B).FG := Module.Finite.fg_top
    obtain ⟨ι, hι, s, hs⟩ :=
      (Submodule.fg_iff_exists_finite_generating_family.{u_1, u_1, 0}).mp hfgP
    let S : Set B := Set.range s
    have hS : S.Finite := Set.finite_range s
    let : Finite S := hS
    let g : S → B := fun x => x.1
    have hRange : Set.range g = S := by
      ext x
      simp [g]
    have hs' : Submodule.span P (Set.range g) = ⊤ := by
      rw [hRange]
      exact hs
    have hspanA : Submodule.span A (Set.range g) = ⊤ := by
      apply top_unique
      intro x hx
      have hle : Submodule.span P (Set.range g) ≤
          (Submodule.span A (Set.range g)).restrictScalars P := by
        apply Submodule.span_le.mpr
        intro y hy
        exact Submodule.subset_span hy
      have hxP : x ∈ Submodule.span P (Set.range g) := by
        rw [hs']
        trivial
      exact hle hxP
    let f := Finsupp.linearCombination A g
    have hsurj : Function.Surjective f := by
      apply LinearMap.range_eq_top.mp
      rw [Finsupp.range_linearCombination, hspanA]
    exact Module.Finite.of_surjective f hsurj
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  let : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A K
  have hBdimLEOne : Ring.DimensionLEOne B :=
    Ring.DimensionLEOne.of_isIntegral A B
  let : IsFractionRing B K :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K K B
  refine ⟨hfiniteAB, ?_⟩
  apply (isDedekindDomain_iff B K).2
  refine ⟨inferInstance, inferInstance, hBdimLEOne, ?_⟩
  intro x hx
  exact IsIntegrallyClosedIn.isIntegral_iff.mp hx
