module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Algebra.Rat
public import TauCeti.Algebra.Homology.ModuleCat.Basic

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import SymplecticGeometry.Geometry.Manifold.DeRham.ComplexCoefficients
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison_period

@[expose] public section

open CategoryTheory Limits AlgebraicTopology
open Simplicial
open scoped Simplicial ContDiff Manifold TensorProduct

noncomputable section

local notation "R₀" => ModuleCat.of ℝ ℝ
local notation "C₀" => ModuleCat.of ℂ ℂ

private abbrev liftedCoefficients (K : Type) [Ring K] : ModuleCat.{0} K :=
  ModuleCat.of K (ULift.{0} K)
local notation "B[" K "]" => liftedCoefficients K
private abbrev liftedCochains (X : TopCat) (K : Type) [CommRing K] :=
  X.singularCochainComplex B[K] K B[K]
local notation "D[" X "," K "]" => liftedCochains X K

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientChange_class {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) (X : TopCat) (n : ℕ) (u : D[X,K].cycles n) :
    ∃ (v : D[X,L].cycles n),
      (HodgeAtoms.singularCoefficientChange f X).val.2 n (D[X,K].homologyπ n u) =
        D[X,L].homologyπ n v ∧
      ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌,
        ((SSet.ιChainComplex (R := B[L]) (TopCat.toSSet.obj X) σ ≫
          (D[X,L].iCycles n v : _ ⟶ B[L])).hom (ULift.up 1)).down =
        f ((SSet.ιChainComplex (R := B[K]) (TopCat.toSSet.obj X) σ ≫
          (D[X,K].iCycles n u : _ ⟶ B[K])).hom (ULift.up 1)).down := by
  let F := ModuleCat.restrictScalars.{0} f
  let C := D[X,L]
  let S := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj C
  let G := HodgeAtoms.singularCoefficientChange f X
  let z := HomologicalComplex.cyclesMap G.val.1 n u
  let v : C.cycles n := ((C.sc n).mapCyclesIso F).hom z
  have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality G.val.1 n) u
  have hmap := ConcreteCategory.congr_hom ((C.sc n).homologyπ_mapHomologyIso_hom F) z
  refine ⟨v, ?_, ?_⟩
  · rw [G.property.2 n]
    exact (congrArg (fun t => ((C.sc n).mapHomologyIso F).hom t) hπ).trans hmap
  · intro σ
    have hi := ConcreteCategory.congr_hom ((C.sc n).mapCyclesIso_hom_iCycles F) z
    have hi' := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i G.val.1 n) u
    change C.iCycles n v = S.iCycles n z at hi
    change S.iCycles n z = G.val.1.f n (D[X,K].iCycles n u) at hi'
    rw [show (D[X,L].iCycles n v : _ ⟶ B[L]) = G.val.1.f n (D[X,K].iCycles n u) from hi.trans hi']
    exact G.property.1 n _ σ

set_option backward.isDefEq.respectTransparency false in
private theorem coefficientChange_conj_fix (X : TopCat) (n : ℕ)
    (a : D[X,ℚ].homology n) :
    let j := (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).val.2 n
    let c := (HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X).val.2 n
    c (j a) = j a := by
  intro j c
  obtain ⟨u, rfl⟩ := D[X,ℚ].moduleCat_homologyπ_surjective n a
  obtain ⟨v, his, hval⟩ := coefficientChange_class (algebraMap ℚ ℂ) X n u
  obtain ⟨w, hcs, hcval⟩ := coefficientChange_class (starRingEnd ℂ) X n v
  change j (D[X,ℚ].homologyπ n u) = _ at his
  change c (D[X,ℂ].homologyπ n v) = _ at hcs
  rw [his, hcs]
  congr 1
  apply (D[X,ℂ].moduleCat_iCycles_injective n)
  apply SSet.chainComplex_hom_ext
  intro σ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift ℂ) := by
    apply ULift.ext
    exact (mul_one _).symm
  rw [ha, map_smul, map_smul]
  congr 1
  apply ULift.ext
  rw [hcval, hval]
  change starRingEnd ℂ (_ : ℚ) = (_ : ℂ)
  exact map_ratCast (starRingEnd ℂ) _

/-- `castChains K n v` is the complex cast of the real chain `v`: the change of
coefficients supplied by `SSet.restrictScalarsChainMap` along `algebraMap ℝ ℂ`, with
coefficient map sending `a : ℝ` to `(a : ℂ)`, i.e. induced coefficientwise by the
canonical inclusion `ℝ → ℂ`. -/
private theorem conjugateCochains_eval_realChain (K : SSet) (n : ℕ)
    (p q : (K.chainComplex C₀).X n ⟶ C₀)
    (h : ∀ σ : K _⦋n⦌, (K.ιChainComplex σ ≫ q).hom (1 : ℂ) =
      starRingEnd ℂ ((K.ιChainComplex σ ≫ p).hom (1 : ℂ)))
    (v : (K.chainComplex R₀).X n) :
    q (castChains K n v) = starRingEnd ℂ (p (castChains K n v)) := by
  let e := (K.chainsLinearEquivFinsupp (k := ℝ) ℝ n).symm
  obtain ⟨w, rfl⟩ := e.surjective v
  induction w using Finsupp.induction_linear with
  | zero => simp [castChains_zero]
  | add x y hx hy => simp only [map_add, castChains_add, hx, hy]
  | single σ a =>
    change q (castChains K n
      ((K.chainsLinearEquivFinsupp (k := ℝ) ℝ n).symm (Finsupp.single σ a))) = _
    rw [SSet.chainsLinearEquivFinsupp_symm_single, castChains_simplex]
    change (K.ιChainComplex σ ≫ q).hom ((a : ℝ) : ℂ) =
      starRingEnd ℂ ((K.ιChainComplex σ ≫ p).hom ((a : ℝ) : ℂ))
    conv_lhs => rw [← mul_one ((a : ℝ) : ℂ)]
    conv_rhs => rw [← mul_one ((a : ℝ) : ℂ)]
    change (K.ιChainComplex σ ≫ q).hom (((a : ℝ) : ℂ) • (1 : ℂ)) =
      starRingEnd ℂ ((K.ιChainComplex σ ≫ p).hom (((a : ℝ) : ℂ) • (1 : ℂ)))
    rw [map_smul, map_smul, h σ]
    simp only [smul_eq_mul, map_mul, Complex.conj_ofReal]

set_option backward.isDefEq.respectTransparency false in
private theorem kronecker_conjugation_real (X : TopCat) (k : ℕ)
    (a : D[X,ℂ].homology k)
    (v : ((singularHomologyFunctor (ModuleCat ℝ) k).obj R₀).obj X) :
    let c := (HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X).val.2 k
    let e := (HodgeAtoms.singularCochainULiftIso ℂ X).val
    let lower := (HomologicalComplex.homologyMap e.hom k)
    let w := X.singularHomologyBaseChangeEquiv ℝ ℂ k ((1 : ℂ) ⊗ₜ[ℝ] v)
    (X.singularKronecker ℂ k (lower (c a))).hom w =
      starRingEnd ℂ ((X.singularKronecker ℂ k (lower a)).hom w) := by
  intro c e lower w
  let K := TopCat.toSSet.obj X
  let RC := K.chainComplex R₀
  let CC := K.chainComplex C₀
  let D := X.singularCochainComplex C₀ ℂ C₀
  obtain ⟨z, rfl⟩ := RC.moduleCat_homologyπ_surjective k v
  obtain ⟨u, rfl⟩ := D[X,ℂ].moduleCat_homologyπ_surjective k a
  obtain ⟨t, hct, ht⟩ := coefficientChange_class (starRingEnd ℂ) X k u
  change c (D[X,ℂ].homologyπ k u) = _ at hct
  rw [hct]
  let α := HomologicalComplex.cyclesMap e.hom k u
  let β := HomologicalComplex.cyclesMap e.hom k t
  have hα : lower (D[X,ℂ].homologyπ k u) = D.homologyπ k α :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality e.hom k) u
  have hβ : lower (D[X,ℂ].homologyπ k t) = D.homologyπ k β :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality e.hom k) t
  rw [hα, hβ]
  let zz := extendCycles K k ((1 : ℂ) ⊗ₜ[ℝ] z)
  have hw : w = CC.homologyπ k zz := by
    change X.singularHomologyBaseChangeEquiv ℝ ℂ k ((1 : ℂ) ⊗ₜ[ℝ] RC.homologyπ k z) = _
    exact (extendHomology_singular X k _).symm.trans
      (homologyπ_extendCycles K k z).symm
  rw [hw]
  have hκ (s : D.cycles k) :
      (X.singularKronecker ℂ k (D.homologyπ k s)).hom (CC.homologyπ k zz) =
        (D.iCycles k s : CC.X k ⟶ C₀).hom (CC.iCycles k zz) :=
    ConcreteCategory.congr_hom (X.singularKronecker_homologyπ (R := C₀) (M := C₀) ℂ k s) zz
  rw [hκ α, hκ β, show CC.iCycles k zz = castChains K k (RC.iCycles k z) from
    iCycles_extendCycles K k z]
  apply conjugateCochains_eval_realChain
  intro σ
  have hi (v : D[X,ℂ].cycles k) :
      D.iCycles k (HomologicalComplex.cyclesMap e.hom k v) = e.hom.f k (D[X,ℂ].iCycles k v) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i e.hom k) v
  rw [hi u, hi t]
  rw [(HodgeAtoms.singularCochainULiftIso ℂ X).property k (D[X,ℂ].iCycles k u) σ,
    (HodgeAtoms.singularCochainULiftIso ℂ X).property k (D[X,ℂ].iCycles k t) σ]
  exact ht σ

set_option backward.isDefEq.respectTransparency false in
/-- For `t : ℂ ⊗[ℝ] H^k(X; ℝ)`, conjugation by coefficient change along complex
conjugation, in the ULift model, commutes with the canonical complexification
`HodgeAtoms.singularCohomologyComplexification X k`: applying `TauCeti.tmulConj`
(conjugating the complex scalar factor, fixing the real cohomology factor) before
complexifying is the same as complexifying first, then conjugating. -/
private theorem cohomologyComplexification_conj (X : TopCat) (k : ℕ)
    (t : ℂ ⊗[ℝ] X.singularCohomology R₀ ℝ R₀ k) :
    (HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X).val.2 k
        ((((HomologicalComplex.homologyFunctor _ _ k).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ X).val).inv)
          (HodgeAtoms.singularCohomologyComplexification X k t)) =
      ((((HomologicalComplex.homologyFunctor _ _ k).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ X).val).inv)
        (HodgeAtoms.singularCohomologyComplexification X k (TauCeti.tmulConj _ t))) := by
  let E := (HodgeAtoms.singularCochainULiftIso ℂ X).val
  let L := (HomologicalComplex.homologyFunctor _ _ k).mapIso E
  let c := (HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X).val.2 k
  let f := HodgeAtoms.singularCohomologyComplexification X k
  change c (L.inv (f t)) = L.inv (f (TauCeti.tmulConj _ t))
  apply (L.toLinearEquiv).injective
  change L.hom (c (L.inv (f t))) = L.hom (L.inv (f (TauCeti.tmulConj _ t)))
  have hLU (a) : L.hom (L.inv a) = a :=
    ConcreteCategory.congr_hom L.inv_hom_id a
  rw [hLU]
  let _ : Injective C₀ := Module.injective_object_of_injective_module ℂ ℂ
    (inj := Module.injective_of_isSemisimpleRing ℂ ℂ)
  let κ := X.singularKroneckerEquiv (R := C₀) (M := C₀) ℂ k
  apply κ.injective
  rw [X.singularKroneckerEquiv_apply, X.singularKroneckerEquiv_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  let e := X.singularHomologyBaseChangeEquiv ℝ ℂ k
  obtain ⟨w, rfl⟩ := e.surjective v
  refine TensorProduct.inductionOn w ?_ ?_
  · intro a v
    rw [show a ⊗ₜ[ℝ] v = a • ((1 : ℂ) ⊗ₜ[ℝ] v) by simp [TensorProduct.smul_tmul']]
    simp only [map_smul]
    congr 1
    rw [show L.hom (c (L.inv (f t))) = HomologicalComplex.homologyMap E.hom k (c (L.inv (f t)))
      from rfl]
    rw [kronecker_conjugation_real X k (L.inv (f t)) v]
    change starRingEnd ℂ ((X.singularKronecker ℂ k (L.hom (L.inv (f t)))).hom _) = _
    rw [hLU]
    refine TensorProduct.inductionOn t ?_ ?_
    · intro g α
      rw [TauCeti.tmulConj_tmul, kronecker_complexification_tmul X k g α v,
        kronecker_complexification_tmul X k (starRingEnd ℂ g) α v, map_mul]
      rw [Complex.conj_ofReal]
    · intro x y hx hy
      simp only [map_add, ModuleCat.hom_add, LinearMap.add_apply, hx, hy]
  · intro x y hx hy
    simp only [map_add, hx, hy]

set_option backward.isDefEq.respectTransparency false in
/-- Integration into the lifted singular coefficient model intertwines native de Rham
conjugation (`TauCeti.complexDeRhamCohomology.conj`, transported from tensor-factor
conjugation on the complexification of real de Rham cohomology) with conjugation
transported from rational singular cohomology. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj.integration_conjugation"]
theorem HodgeAtoms.integrationComparisonULift_conj
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (hfinite : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of M)).homology n))
    (k : ℕ) :
    let integrate := HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) M k
    let lift := ((HomologicalComplex.homologyFunctor _ _ k).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of M)).1.symm).hom.hom
    ∀ x : TauCeti.complexDeRhamCohomology 𝓘(ℝ, E) M k,
      (HodgeAtoms.complexConjugation M hfinite k).1 (lift (integrate x)) =
        lift (integrate ((TauCeti.complexDeRhamCohomology.conj
          (I := 𝓘(ℝ, E)) (M := M) k).toEquiv x)) := by
  intro integrate lift x
  let I := 𝓘(ℝ, E)
  let X := TopCat.of M
  let c := (HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X).val.2 k
  let j := (HodgeAtoms.rationalToComplexBettiCoefficients X).val.2.1 k
  let cAdd : D[X,ℂ].homology k →+ D[X,ℂ].homology k := c.hom.toAddMonoidHom
  have hj : j = (HodgeAtoms.singularCoefficientChange (algebraMap ℚ ℂ) X).val.2 k :=
    (HodgeAtoms.rationalToComplexBettiCoefficients X).property.2.1 k
  have hc : ⇑cAdd = ⇑(HodgeAtoms.complexConjugation M hfinite k).val := by
    apply (HodgeAtoms.complexConjugation M hfinite k).property.2.2.2.2.1
    · intro a
      change c (j a) = j a
      rw [hj]
      exact coefficientChange_conj_fix X k a
    · intro z a
      exact map_smul c.hom z a
  rw [← congrFun hc (lift (integrate x))]
  let U := TauCeti.complexDeRhamCohomology.complexificationEquiv I (M := M) k
  obtain ⟨t, rfl⟩ := U.surjective x
  rw [show (TauCeti.complexDeRhamCohomology.conj (I := I) (M := M) k).toEquiv (U t) =
    U (TauCeti.tmulConj _ t) from
      TauCeti.complexDeRhamCohomology.conj_complexificationEquiv I k t]
  let f := TauCeti.deRhamHom I M k
  have hG (v) : integrate (U v) = HodgeAtoms.singularCohomologyComplexification X k
      (f.baseChange ℂ v) := by
    change HodgeAtoms.singularCohomologyComplexification X k
      (f.baseChange ℂ (U.symm (U v))) = _
    rw [U.symm_apply_apply]
  rw [hG, hG, ← TauCeti.tmulConj_baseChange]
  exact cohomologyComplexification_conj X k (f.baseChange ℂ t)
