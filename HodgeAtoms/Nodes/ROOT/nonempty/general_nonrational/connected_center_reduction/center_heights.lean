module

public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

public section

universe u

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- An injective morphism of schemes does not lower the codimension of a point. -/
theorem coheight_le_of_injective {A B : Scheme.{u}} (f : A ⟶ B)
    (hf : Function.Injective f) (a : A) : Order.coheight a ≤ Order.coheight (f a) := by
  have hmono : Monotone f := fun x y hxy =>
    Specializes.map (show y ⤳ x from hxy) f.continuous
  have hstrict : StrictMono f := fun x y hxy => by
    refine lt_of_le_not_ge (hmono hxy.le) fun hle => ?_
    have h1 : f y ⤳ f x := hmono hxy.le
    have h2 : f x ⤳ f y := hle
    exact hxy.ne (hf (h2.antisymm h1).eq)
  exact Order.coheight_le_coheight_apply_of_strictMono f hstrict a

/-- An isomorphism of schemes preserves the codimension of a point. -/
theorem coheight_iso {A B : Scheme.{u}} (e : A ≅ B) (a : A) :
    Order.coheight (e.hom a) = Order.coheight a := by
  have hinj : Function.Injective e.hom := e.hom.homeomorph.injective
  have hinj' : Function.Injective e.inv := e.inv.homeomorph.injective
  refine le_antisymm ?_ (coheight_le_of_injective e.hom hinj a)
  simpa using coheight_le_of_injective e.inv hinj' (e.hom a)

/-- A morphism that is a local isomorphism at a point preserves its codimension. -/
theorem coheight_eq_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A)
    (h : IsIso (f.stalkMap a)) : Order.coheight (f a) = Order.coheight a := by
  have hdim : ringKrullDim (B.presheaf.stalk (f a)) = ringKrullDim (A.presheaf.stalk a) :=
    ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at hdim
  exact_mod_cast hdim

/-- The height of a minimal prime of a closed irreducible subscheme on an affine open is the
codimension of the generic point of the subscheme. -/
theorem height_minimalPrime_eq {Y : Scheme.{u}} (W : Y.IdealSheafData)
    [IrreducibleSpace W.subscheme] (U : Y.affineOpens) (p : Ideal Γ(Y, U.1))
    (hp : p ∈ (W.ideal U).minimalPrimes) :
    p.height = Order.coheight (W.subschemeι (genericPoint W.subscheme)) := by
  have hU := U.2
  have : p.IsPrime := hp.1.1
  let P : PrimeSpectrum Γ(Y, U.1) := ⟨p, inferInstance⟩
  let x0 : U.1.toScheme := hU.isoSpec.inv P
  have hx0 : hU.primeIdealOf x0 = P := by
    change (hU.isoSpec.inv ≫ hU.isoSpec.hom) P = P
    simp
    rfl
  have hh : p.height = Order.coheight x0 := by
    have := hU.primeIdealOf_height_eq_coheight x0
    rwa [hx0] at this
  have hco : Order.coheight (U.1.ι x0) = Order.coheight x0 :=
    coheight_eq_of_isIso_stalkMap U.1.ι x0 inferInstance
  have hy : hU.fromSpec P = x0.1 := by
    have h := hU.fromSpec_primeIdealOf x0
    rwa [hx0] at h
  have hP : P ∈ PrimeSpectrum.zeroLocus ((W.ideal U : Ideal _) : Set Γ(Y, U.1)) := hp.1.2
  have hymem : x0.1 ∈ W.supportSet := by
    refine (W.mem_supportSet_iff_of_mem (U := U) x0.2).2 ?_
    rw [← hy]
    have h : P ∈ hU.fromSpec ⁻¹' Y.zeroLocus (U := U.1) ((W.ideal U : Ideal _) : Set Γ(Y, U.1)) := by
      rw [hU.fromSpec_preimage_zeroLocus]
      exact hP
    exact h
  obtain ⟨w, hw⟩ : x0.1 ∈ Set.range W.subschemeι := by
    rw [W.range_subschemeι]
    exact hymem
  have hspec : W.subschemeι (genericPoint W.subscheme) ⤳ x0.1 := by
    rw [← hw]
    exact (genericPoint_specializes w).map W.subschemeι.continuous
  have hηU : W.subschemeι (genericPoint W.subscheme) ∈ U.1 :=
    hspec.mem_open U.1.isOpen x0.2
  let x1 : U.1.toScheme := ⟨_, hηU⟩
  have hx1x0 : x1 ⤳ x0 := Topology.IsInducing.subtypeVal.specializes_iff.1 hspec
  have hq : hU.primeIdealOf x1 ⤳ P := by
    rw [← hx0]
    exact hx1x0.map hU.isoSpec.hom.continuous
  have hqle : (hU.primeIdealOf x1).asIdeal ≤ p :=
    (PrimeSpectrum.le_iff_specializes _ P).2 hq
  have hηmem : W.subschemeι (genericPoint W.subscheme) ∈ W.supportSet := by
    have h : W.subschemeι (genericPoint W.subscheme) ∈ Set.range W.subschemeι := ⟨_, rfl⟩
    rw [W.range_subschemeι] at h
    exact h
  have hIq : W.ideal U ≤ (hU.primeIdealOf x1).asIdeal := by
    have h1 := (W.mem_supportSet_iff_of_mem (U := U) hηU).1 hηmem
    have h2 : hU.primeIdealOf x1 ∈
        hU.fromSpec ⁻¹' Y.zeroLocus (U := U.1) ((W.ideal U : Ideal _) : Set Γ(Y, U.1)) := by
      have h3 : hU.fromSpec (hU.primeIdealOf x1) ∈
          Y.zeroLocus (U := U.1) ((W.ideal U : Ideal _) : Set Γ(Y, U.1)) := by
        rw [hU.fromSpec_primeIdealOf]
        exact h1
      exact h3
    rw [hU.fromSpec_preimage_zeroLocus] at h2
    exact h2
  have hple : p ≤ (hU.primeIdealOf x1).asIdeal :=
    hp.2 ⟨(hU.primeIdealOf x1).isPrime, hIq⟩ hqle
  have hqeq : hU.primeIdealOf x1 = P :=
    PrimeSpectrum.ext (le_antisymm hqle hple)
  have hx1 : x1 = x0 :=
    hU.isoSpec.hom.homeomorph.injective (hqeq.trans hx0.symm)
  have hηy : W.subschemeι (genericPoint W.subscheme) = x0.1 := congrArg Subtype.val hx1
  rw [hηy, hh]
  exact hco.symm

end HodgeAtoms
