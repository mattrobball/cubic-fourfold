module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.RestrictScalars
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso

public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace HodgeAtoms

/-- The coefficient map `ULift k → ULift k'` applying `φ` to the underlying element, viewed as a
`k`-linear map into the restriction of scalars along `φ`. This is an `abbrev`, a transparent
renaming of the semilinear-map-to-morphism conversion `ModuleCat.semilinearMapAddEquiv`. -/
noncomputable abbrev uliftCoefficientChange {k k' : Type} [CommRing k] [CommRing k']
    (φ : k →+* k') :
    ModuleCat.of k (ULift.{0} k) ⟶
      (ModuleCat.restrictScalars.{0} φ).obj (ModuleCat.of k' (ULift.{0} k')) :=
  (ModuleCat.semilinearMapAddEquiv φ (ModuleCat.of k (ULift.{0} k))
    (ModuleCat.of k' (ULift.{0} k')))
    { toFun := fun a => ULift.up (φ a.down)
      map_add' := by intro a b; apply ULift.ext; simp
      map_smul' := by intro c a; apply ULift.ext; simp [map_mul] }

/-- The coefficient map `uliftCoefficientChange` applies `φ` to the underlying element. -/
@[simp] theorem uliftCoefficientChange_apply {k k' : Type} [CommRing k] [CommRing k']
    (φ : k →+* k') (a : ULift.{0} k) :
    (uliftCoefficientChange φ).hom a = ULift.up (φ a.down) :=
  rfl

/-- The Kronecker pairing commutes with coefficient change in absolute singular cohomology,
stated on cycles: pairing the changed class against the changed cycle equals `φ` applied to the
original pairing. -/
theorem singularKronecker_singularCoefficientChange_cycles {k k' : Type} [CommRing k]
    [CommRing k'] (φ : k →+* k') (X : TopCat.{0}) (n : ℕ)
    (α : X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k
      (ModuleCat.of k (ULift.{0} k)) n)
    (c : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k (ULift.{0} k))).cycles n) :
    (((X.singularKronecker (R := ModuleCat.of k' (ULift.{0} k'))
        (M := ModuleCat.of k' (ULift.{0} k')) k' n
        (((singularCoefficientChange φ X).1.2 n).hom α)).hom
      ((((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k' (ULift.{0} k'))).homologyπ n).hom
        (((((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k' (ULift.{0} k'))).sc n).mapCyclesIso
            (ModuleCat.restrictScalars φ)).hom.hom
          ((HomologicalComplex.cyclesMap
            (SSet.restrictScalarsChainMap φ (uliftCoefficientChange φ)
              (TopCat.toSSet.obj X)) n).hom c)))).down) =
      φ (((X.singularKronecker (R := ModuleCat.of k (ULift.{0} k))
        (M := ModuleCat.of k (ULift.{0} k)) k n α).hom
        ((((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k (ULift.{0} k))).homologyπ n).hom
          c)).down) := by
  let R := ModuleCat.restrictScalars.{0} φ
  let B := ModuleCat.of k (ULift.{0} k)
  let B' := ModuleCat.of k' (ULift.{0} k')
  let K := TopCat.toSSet.obj X
  let g : B ⟶ R.obj B' := uliftCoefficientChange φ
  have hg : ∀ x : ULift.{0} k, g.hom x = ULift.up (φ x.down) :=
    fun x => uliftCoefficientChange_apply φ x
  have G : ∀ (S : ShortComplex (ModuleCat.{0} k')), (S.map R).homologyπ ≫
      (S.mapHomologyIso R).hom = (S.mapCyclesIso R).hom ≫ R.map S.homologyπ :=
    fun S => CategoryTheory.ShortComplex.homologyπ_mapHomologyIso_hom S R
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((X.singularCochainComplex B k B).homologyπ n)).1 inferInstance α
  obtain ⟨a', ha', hΦa⟩ : ∃ a' : ((X.singularCochainComplex B' k' B').sc n).cycles,
      (((X.singularCochainComplex B' k' B').sc n).iCycles.hom a') =
        ((singularCoefficientChange φ X).1.1.f n).hom
          (((X.singularCochainComplex B k B).sc n).iCycles.hom a) ∧
      ((singularCoefficientChange φ X).1.2 n).hom
          (((X.singularCochainComplex B k B).homologyπ n).hom a) =
        (((X.singularCochainComplex B' k' B').homologyπ n).hom a') := by
    refine ⟨(((X.singularCochainComplex B' k' B').sc n).mapCyclesIso R).hom.hom
      ((HomologicalComplex.cyclesMap (singularCoefficientChange φ X).1.1 n).hom a), ?_, ?_⟩
    · have e := congrArg (fun g => g.hom
          ((HomologicalComplex.cyclesMap (singularCoefficientChange φ X).1.1 n).hom a))
        (((X.singularCochainComplex B' k' B').sc n).mapCyclesIso_hom_iCycles R)
      have e' := congrArg (fun g => g.hom a)
        (HomologicalComplex.cyclesMap_i (singularCoefficientChange φ X).1.1 n)
      exact e.trans e'
    · rw [(singularCoefficientChange φ X).2.2 n]
      have e := congrArg (fun g => g.hom a)
        (HomologicalComplex.homologyπ_naturality (singularCoefficientChange φ X).1.1 n)
      have e2 := congrArg (fun g => g.hom
          ((HomologicalComplex.cyclesMap (singularCoefficientChange φ X).1.1 n).hom a))
        (G ((X.singularCochainComplex B' k' B').sc n))
      exact (congrArg (fun x => (((X.singularCochainComplex B' k' B').sc n).mapHomologyIso R).hom.hom x) e).trans
        e2
  let cc : ((K.chainComplex B').sc n).cycles :=
    (((K.chainComplex B').sc n).mapCyclesIso R).hom.hom
      ((HomologicalComplex.cyclesMap (SSet.restrictScalarsChainMap φ g K) n).hom c)
  have hcc : (((K.chainComplex B').sc n).iCycles.hom cc) =
      ((SSet.restrictScalarsChainMap φ g K).f n).hom
        (((K.chainComplex B).sc n).iCycles.hom c) := by
    have e := congrArg (fun t => t.hom
        ((HomologicalComplex.cyclesMap (SSet.restrictScalarsChainMap φ g K) n).hom c))
      (((K.chainComplex B').sc n).mapCyclesIso_hom_iCycles R)
    have e' := congrArg (fun g => g.hom c)
      (HomologicalComplex.cyclesMap_i (SSet.restrictScalarsChainMap φ g K) n)
    exact e.trans e'
  have key : ∀ (A : (K.chainComplex B).X n ⟶ B) (C : (K.chainComplex B).X n),
      (((singularCoefficientChange φ X).1.1.f n).hom A).hom
          (((SSet.restrictScalarsChainMap φ g K).f n).hom C) =
        (ULift.up (φ ((A.hom C).down)) : ULift.{0} k') := by
    intro A C
    let eL : (K.chainComplex B).X n ≃ₗ[k] (K _⦋n⦌ →₀ ULift.{0} k) :=
      K.chainsLinearEquivFinsupp (V := ULift.{0} k) n
    have hstep : ∀ (w : K _⦋n⦌ →₀ ULift.{0} k),
        (((singularCoefficientChange φ X).1.1.f n).hom A).hom
            (((SSet.restrictScalarsChainMap φ g K).f n).hom (eL.symm w)) =
          (ULift.up (φ ((A.hom (eL.symm w)).down)) : ULift.{0} k') := by
      intro w
      induction w using Finsupp.induction_linear with
      | zero =>
        rw [map_zero, map_zero]
        have h : ModuleCat.Hom.hom (ModuleCat.Hom.hom ((singularCoefficientChange φ X).1.1.f n) A)
            (0 : (K.chainComplex B').X n) = 0 := map_zero _
        refine h.trans (ULift.ext ?_)
        exact ((congrArg (fun t : ULift.{0} k => φ t.down) (map_zero A.hom)).trans
          (map_zero φ)).symm
      | add w₁ w₂ h₁ h₂ =>
        rw [map_add, map_add]
        have h2 : ∀ (x y : (K.chainComplex B').X n),
            ModuleCat.Hom.hom (ModuleCat.Hom.hom ((singularCoefficientChange φ X).1.1.f n) A)
                (x + y) =
              ModuleCat.Hom.hom (ModuleCat.Hom.hom ((singularCoefficientChange φ X).1.1.f n) A) x +
              ModuleCat.Hom.hom (ModuleCat.Hom.hom ((singularCoefficientChange φ X).1.1.f n) A) y :=
          fun x y => map_add _ x y
        refine (h2 _ _).trans ((congrArg₂ (fun x y : ULift.{0} k' => x + y) h₁ h₂).trans
          (ULift.ext ?_))
        have h3 : (A.hom (eL.symm w₁ + eL.symm w₂)).down =
            (A.hom (eL.symm w₁)).down + (A.hom (eL.symm w₂)).down :=
          congrArg ULift.down (map_add A.hom (eL.symm w₁) (eL.symm w₂))
        exact ((congrArg φ h3).trans (map_add φ _ _)).symm
      | single σ b =>
        rw [SSet.chainsLinearEquivFinsupp_symm_single]
        rw [SSet.restrictScalarsChainMap_f_ιChainComplex]
        rw [hg b]
        have hlin : (K.ιChainComplex (R := B') σ).hom (ULift.up (φ b.down)) =
            (φ b.down) • (K.ιChainComplex (R := B') σ).hom (ULift.up 1) := by
          have h1 : (ULift.up (φ b.down) : ULift.{0} k') =
              (φ b.down) • (ULift.up 1 : ULift.{0} k') := by
            apply ULift.ext; simp
          rw [h1, map_smul]
        rw [hlin, map_smul]
        apply ULift.ext
        show (φ b.down) * ((((singularCoefficientChange φ X).1.1.f n).hom A).hom
              ((K.ιChainComplex (R := B') σ).hom (ULift.up 1))).down = _
        have hval := (singularCoefficientChange φ X).2.1 n A σ
        have hcomp : (((singularCoefficientChange φ X).1.1.f n).hom A).hom
              ((K.ιChainComplex (R := B') σ).hom (ULift.up 1)) =
            (K.ιChainComplex (R := B') σ ≫
              (((singularCoefficientChange φ X).1.1.f n).hom A)).hom (ULift.up 1) := rfl
        rw [hcomp, hval]
        have hb : b = b.down • (ULift.up 1 : ULift.{0} k) := by
          apply ULift.ext; simp
        have hR : (A.hom ((K.ιChainComplex (R := B) σ).hom b)).down =
            b.down * (A.hom ((K.ιChainComplex (R := B) σ).hom (ULift.up 1))).down := by
          have hb' : ((K.ιChainComplex (R := B) σ).hom b) =
              b.down • ((K.ιChainComplex (R := B) σ).hom (ULift.up 1)) := by
            rw [hb, map_smul]
            simp
          rw [hb', map_smul]
          rfl
        rw [hR, map_mul]
        rfl
    have hC : C = eL.symm (eL C) := (LinearEquiv.symm_apply_apply eL C).symm
    conv_lhs => rw [hC]
    conv_rhs => rw [hC]
    exact hstep (eL C)
  have eL : ((X.singularKronecker (R := B') (M := B') k' n
        (((X.singularCochainComplex B' k' B').homologyπ n).hom a')).hom
      (((K.chainComplex B').homologyπ n).hom cc)).down =
      ((((X.singularCochainComplex B' k' B').sc n).iCycles.hom a').hom
        (((K.chainComplex B').sc n).iCycles.hom cc)).down :=
    congrArg ULift.down (ConcreteCategory.congr_hom
      (TopCat.singularKronecker_homologyπ X k' n a') cc)
  have eR : φ (((X.singularKronecker (R := B) (M := B) k n
        (((X.singularCochainComplex B k B).homologyπ n).hom a)).hom
      (((K.chainComplex B).homologyπ n).hom c)).down) =
      φ (((((X.singularCochainComplex B k B).sc n).iCycles.hom a).hom
        (((K.chainComplex B).sc n).iCycles.hom c)).down) := by
    congr 1
    exact congrArg ULift.down (ConcreteCategory.congr_hom
      (TopCat.singularKronecker_homologyπ X k n a) c)
  rw [hΦa, eL, eR, ha', hcc]
  exact congrArg ULift.down (key _ _)

end HodgeAtoms
