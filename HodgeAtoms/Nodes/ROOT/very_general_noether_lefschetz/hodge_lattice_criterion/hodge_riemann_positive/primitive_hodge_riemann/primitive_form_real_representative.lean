module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_real_representative_harmonic_conj
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.conj_closed_form
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_real_representative_average
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_decomposition.conjugation_symmetry.de_rham_class_conj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.harmonic_forms_public.smoothHermitianHodgeData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class_public.analytic_manifold_orientation_fundamental_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
@[expose] public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear
set_option cleanup.letToHave false

/-- Complex conjugation on complex singular cohomology fixes the image of real-to-complex
coefficient extension. -/
theorem HodgeAtoms.complexConjugation_fixes_real_coeffChange
    (T : Type) [TopologicalSpace T]
    (hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of T)).homology n))
    (n : ℕ)
    (w : (TopCat.of T).singularCohomology (ModuleCat.of ℝ (ULift.{0} ℝ)) ℝ
      (ModuleCat.of ℝ (ULift.{0} ℝ)) n) :
    (HodgeAtoms.complexConjugation T hfinite n).1
      (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of T)).1.2 n).hom w) =
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of T)).1.2 n).hom w := by
  let X := TopCat.of T
  have cycle_lift : ∀ {k k' : Type} [CommRing k] [CommRing k'] (φ : k →+* k') (m : ℕ),
      let B := ModuleCat.of k (ULift.{0} k)
      let B' := ModuleCat.of k' (ULift.{0} k')
      let D := X.singularCochainComplex B k B
      let D' := X.singularCochainComplex B' k' B'
      let p := HodgeAtoms.singularCoefficientChange φ X
      ∀ u : D.cycles m, ∃ v : D'.cycles m,
        (p.1.2 m).hom (D.homologyπ m u) = D'.homologyπ m v ∧
        D'.iCycles m v = (p.1.1.f m).hom (D.iCycles m u) := by
    intro k k' _ _ φ m B B' D D' p u
    let R := ModuleCat.restrictScalars.{0} φ
    let S := (R.mapHomologicalComplex (ComplexShape.up ℕ)).obj D'
    let Sc := D'.sc m
    let c' : S.cycles m := HomologicalComplex.cyclesMap p.1.1 m u
    refine ⟨(Sc.mapCyclesIso R).hom c', ?_, ?_⟩
    · rw [p.2.2 m]
      have h1 : HomologicalComplex.homologyMap p.1.1 m (D.homologyπ m u) = S.homologyπ m c' :=
        congrArg (fun f => f.hom u) (HomologicalComplex.homologyπ_naturality p.1.1 m)
      have h2 := congrArg (fun f => f.hom c') (Sc.homologyπ_mapHomologyIso_hom R)
      exact (congrArg (fun t => (Sc.mapHomologyIso R).hom t) h1).trans h2
    · have h1 := congrArg (fun f => f.hom c') (Sc.mapCyclesIso_hom_iCycles R)
      have h2 : S.iCycles m c' = (p.1.1.f m).hom (D.iCycles m u) :=
        congrArg (fun f => f.hom u) (HomologicalComplex.cyclesMap_i p.1.1 m)
      exact h1.trans h2
  have conj_fixes_coeffChange : ∀ {k : Type} [CommRing k] (φ : k →+* ℂ),
      (∀ x : k, starRingEnd ℂ (φ x) = φ x) →
      ∀ (y : X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) n),
      ((HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X).1.2 n).hom
        (((HodgeAtoms.singularCoefficientChange φ X).1.2 n).hom y) =
      ((HodgeAtoms.singularCoefficientChange φ X).1.2 n).hom y := by
    intro k _ φ hφ y
    let B := ModuleCat.of k (ULift.{0} k)
    let BC := ModuleCat.of ℂ (ULift.{0} ℂ)
    let D := X.singularCochainComplex B k B
    let DC := X.singularCochainComplex BC ℂ BC
    let pφ := HodgeAtoms.singularCoefficientChange φ X
    let pconj := HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X
    have hπD : Function.Surjective (D.homologyπ n) :=
      (ModuleCat.epi_iff_surjective _).1 inferInstance
    obtain ⟨u, rfl⟩ := hπD y
    obtain ⟨v, hv1, hv2⟩ := cycle_lift φ n u
    obtain ⟨v', hv'1, hv'2⟩ := cycle_lift (starRingEnd ℂ) n v
    have hi : DC.iCycles n v' = DC.iCycles n v := by
      rw [hv'2, hv2]
      let f := (D.iCycles n u : ((TopCat.toSSet.obj X).chainComplex B).X n ⟶ B)
      let g := ((pφ.1.1.f n).hom f : ((TopCat.toSSet.obj X).chainComplex BC).X n ⟶ BC)
      show ((pconj.1.1.f n).hom g : ((TopCat.toSSet.obj X).chainComplex BC).X n ⟶ BC) = g
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro z
      have hz : z = z.down • (ULift.up 1 : ULift.{0} ℂ) := by
        apply ULift.ext
        exact (mul_one z.down).symm
      rw [hz, map_smul, map_smul]
      congr 1
      apply ULift.ext
      rw [pconj.2.1 n g σ, pφ.2.1 n f σ, hφ]
    have hmono : Function.Injective (DC.iCycles n) :=
      (ModuleCat.mono_iff_injective _).1 inferInstance
    have hvv' : v' = v := hmono hi
    rw [hv1, hv'1, hvv']
  have hc'_eq : ∀ x : X.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n,
      ((HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X).1.2 n).hom x =
      (HodgeAtoms.complexConjugation T hfinite n).1 x := by
    let pconj := HodgeAtoms.singularCoefficientChange (starRingEnd ℂ) X
    let c' : X.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n →+
        X.singularCohomology (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n :=
      (pconj.1.2 n).hom.toAddMonoidHom
    have hfun : ⇑c' = ⇑(HodgeAtoms.complexConjugation T hfinite n).1 := by
      refine (HodgeAtoms.complexConjugation T hfinite n).2.2.2.2.2.1 c' ?_ ?_
      · intro y
        have hj := (HodgeAtoms.rationalToComplexBettiCoefficients X).2.2.1 n
        change (pconj.1.2 n).hom
          (((HodgeAtoms.rationalToComplexBettiCoefficients X).1.2.1 n).hom y) =
          ((HodgeAtoms.rationalToComplexBettiCoefficients X).1.2.1 n).hom y
        rw [hj]
        exact conj_fixes_coeffChange (algebraMap ℚ ℂ) (fun q => by
          rw [eq_ratCast]; exact map_ratCast (starRingEnd ℂ) q) y
      · intro z x
        exact (pconj.1.2 n).hom.map_smul z x
    intro x
    exact congrFun hfun x
  exact (hc'_eq _).symm.trans
    (conj_fixes_coeffChange (algebraMap ℝ ℂ) (fun r => Complex.conj_ofReal r) w)

/-- If a closed smooth complex `k`-form `ψ` is the pointwise complex conjugate of `α`, and the
de Rham class of `α` is the complexification of a real singular cohomology class `v`, then `ψ`
has the same de Rham class. -/
private theorem deRhamClass_conj_eq_real
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [T2Space M] [SigmaCompactSpace M]
    [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of M)).homology n))
    (k : ℕ)
    (v : (TopCat.of M).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k)
    (α ψ : (HodgeAtoms.closedForms E M).1 k)
    (hψ : ∀ (x : M) (u : Fin k → TangentSpace 𝓘(ℝ, E) x),
      (ψ.1.1 x) u = starRingEnd ℂ ((α.1.1 x) u))
    (hα : (HodgeAtoms.deRhamClass (E := E) M).1 k α =
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso
        (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of M)).1).hom
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of M)).1.2 k
          (((HomologicalComplex.homologyFunctor _ _ k).mapIso
            (HodgeAtoms.singularCochainULiftIso ℝ (TopCat.of M)).1).inv v))) :
    (HodgeAtoms.deRhamClass (E := E) M).1 k ψ =
      ((HomologicalComplex.homologyFunctor _ _ k).mapIso
        (HodgeAtoms.singularCochainULiftIso ℂ (TopCat.of M)).1).hom
        ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) (TopCat.of M)).1.2 k
          (((HomologicalComplex.homologyFunctor _ _ k).mapIso
            (HodgeAtoms.singularCochainULiftIso ℝ (TopCat.of M)).1).inv v)) := by
  let X := TopCat.of M
  let EU : ∀ (R : Type) [CommRing R],
      X.singularCohomology (ModuleCat.of R (ULift.{0} R)) R (ModuleCat.of R (ULift.{0} R)) k ≅
        X.singularCohomology (ModuleCat.of R R) R (ModuleCat.of R R) k :=
    fun R _ => (HomologicalComplex.homologyFunctor _ _ k).mapIso
      (HodgeAtoms.singularCochainULiftIso R X).1
  let cv : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k :=
    (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 k ((EU ℝ).inv v))
  have hcl : ∀ z : (HodgeAtoms.closedForms E M).1 k,
      (HodgeAtoms.deRhamClass (E := E) M).1 k z = HodgeAtoms.deRhamClassMap (E := E) M k z :=
    fun _ => by rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap]; rfl
  have hα' : HodgeAtoms.deRhamClassMap (E := E) M k α = cv := (hcl α).symm.trans hα
  have hfix : (HodgeAtoms.complexConjugation M hfinite k).1
      (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 k).hom ((EU ℝ).inv.hom v)) =
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 k).hom ((EU ℝ).inv.hom v) :=
    HodgeAtoms.complexConjugation_fixes_real_coeffChange M hfinite k ((EU ℝ).inv.hom v)
  have hconj : (HodgeAtoms.complexConjugation M hfinite k).1
      ((EU ℂ).inv.hom (HodgeAtoms.deRhamClassMap (E := E) M k α)) =
      (EU ℂ).inv.hom (HodgeAtoms.deRhamClassMap (E := E) M k ψ) :=
    HodgeAtoms.deRhamClassMap_conj (E := E) M hfinite k α ψ hψ
  have h1 : (EU ℂ).inv.hom cv =
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 k).hom ((EU ℝ).inv.hom v) :=
    congrArg (fun f => f.hom (((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 k).hom
      ((EU ℝ).inv.hom v))) (EU ℂ).hom_inv_id
  have h2 : (EU ℂ).inv.hom (HodgeAtoms.deRhamClassMap (E := E) M k ψ) = (EU ℂ).inv.hom cv :=
    hconj.symm.trans
      ((congrArg (fun x => (HodgeAtoms.complexConjugation M hfinite k).1
          ((EU ℂ).inv.hom x)) hα').trans
        ((congrArg (HodgeAtoms.complexConjugation M hfinite k).1 h1).trans
          (hfix.trans h1.symm)))
  have hinv : ∀ x : X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k,
      (EU ℂ).hom.hom ((EU ℂ).inv.hom x) = x := fun x =>
    congrArg (fun f => f.hom x) (EU ℂ).inv_hom_id
  exact (hcl ψ).trans ((hinv _).symm.trans ((congrArg (EU ℂ).hom.hom h2).trans (hinv cv)))

/-- Averaging a harmonic closed `(2,2)`-form `α` with its pointwise complex conjugate `ψ`
preserves type `(2,2)`, harmonicity, and the common de Rham class `b`, and yields a real-valued
representative. -/
private theorem closedForms_average_real
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M]
    [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    [IsManifold 𝓘(ℂ, E) ω M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (hg : HodgeAtoms.isHermitianMetric (Module.finrank ℂ E) rfl M g)
    (α ψ : (HodgeAtoms.closedForms E M).1 (2 + 2))
    (hψconj : ∀ (y : M) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, E) y),
      (ψ.1.1 y) u = starRingEnd ℂ ((α.1.1 y) u))
    (hαT : (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2)) α.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 2 2)
    (hψT : (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2)) ψ.1 ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 2 2)
    (hαH : α.1 ∈ (HodgeAtoms.smoothHermitianHodgeData (E := E) (X := M) g hg).2.2.1 (2 + 2))
    (hψH : ψ.1 ∈ (HodgeAtoms.smoothHermitianHodgeData (E := E) (X := M) g hg).2.2.1 (2 + 2))
    (b : (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 + 2)).obj
      (Opposite.op (TopCat.of M)))
    (hαcl : (HodgeAtoms.deRhamClass (E := E) M).1 (2 + 2) α = b)
    (hψcl : (HodgeAtoms.deRhamClass (E := E) M).1 (2 + 2) ψ = b) :
    ∃ α' : (HodgeAtoms.closedForms E M).1 (2 + 2),
      (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2)) α'.1 ∈
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeForms (F := ℂ) 2 2 ∧
      (∀ (y : M) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, E) y), (α'.1.1 y u).im = 0) ∧
      α'.1 ∈ (HodgeAtoms.smoothHermitianHodgeData (E := E) (X := M) g hg).2.2.1 (2 + 2) ∧
      (HodgeAtoms.deRhamClass (E := E) M).1 (2 + 2) α' = b := by
  let A : Submodule ℂ (∀ y : M, TangentSpace 𝓘(ℝ, E) y [⋀^Fin (2 + 2)]→L[ℝ] ℂ) :=
    (HodgeAtoms.smoothKForms (E := E) M).1 (2 + 2)
  let Z : Submodule ℂ A := (HodgeAtoms.closedForms E M).1 (2 + 2)
  let instAddA : AddCommGroup A := Submodule.addCommGroup A
  let instModA : Module ℂ A := Submodule.module A
  let instAddZ : AddCommGroup Z := Submodule.addCommGroup Z
  let instModZ : Module ℂ Z := Submodule.module Z
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := E) M (2 + 2)
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M
  let sub : Z →ₗ[ℂ] A := Z.subtype
  have h := @primitive_form_real_representative_average M
    (fun y => Fin (2 + 2) → TangentSpace 𝓘(ℝ, E) y)
    Z (TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (2 + 2)) A
    instAddZ instModZ
    inferInstance inferInstance
    instAddA instModA
    α ψ (e.toLinearMap.comp sub) sub
    (J.typeForms (F := ℂ) 2 2)
    ((HodgeAtoms.smoothHermitianHodgeData (E := E) (X := M) g hg).2.2.1 (2 + 2))
    (fun y u =>
      { toFun := fun a => a.1.1 y u
        map_add' := fun a b => by
          change ((a + b).1.1 y) u = (a.1.1 y) u + (b.1.1 y) u
          rw [Submodule.coe_add, Submodule.coe_add]
          rfl
        map_smul' := fun c a => by
          change ((c • a).1.1 y) u = c • ((a.1.1 y) u)
          rw [smul_eq_mul, Submodule.coe_smul, Submodule.coe_smul]
          rfl })
    hψconj hαT hψT hαH hψH
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 + 2)).obj
      (Opposite.op (TopCat.of M)))
    inferInstance inferInstance
    ((HodgeAtoms.deRhamClass (E := E) M).1 (2 + 2))
    b hαcl hψcl
  refine ⟨(midpoint ℂ α ψ : Z), ?_, ?_, ?_, ?_⟩
  · exact h.1
  · intro y u
    exact h.2.1 y u
  · exact h.2.2.1
  · exact h.2.2.2

/-- A harmonic closed form of type `(2,2)` representing the complexification of a real class can be chosen to be real-valued. -/
@[blueprint "primitive_form_real_representative"]
theorem primitiveHodgeRiemann_primitive_form_real_representative
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let cup22 := fun (a : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2)
        (b : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2) ↦
      (HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4).inv
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℤ (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom a) ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom b))
    let h2 := cup22 h h
    let EU : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 4 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 4).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4 ((EU ℝ).inv v))
    let h2_Z := (HodgeAtoms.cochainModelComparison ℤ X 4).hom h2
    let h2_R : H4_R :=
      (EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4 ((EU ℤ).inv h2_Z))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    let H22 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 2 2
    let pairings := Classical.choose (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
    let _q_C := pairings.1
    let q_R := pairings.2
    let EU2 : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 2 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 2 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 2).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let h_R : X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 2 :=
      (EU2 ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 2
        ((EU2 ℤ).inv ((HodgeAtoms.cochainModelComparison ℤ X 2).hom h)))
    let RR := ModuleCat.of ℝ ℝ
    let cupR : H4_R → X.singularCohomology RR ℝ RR 6 := fun v ↦
      X.singularCup ℝ (MonoidalCategory.leftUnitor RR).inv (MonoidalCategory.leftUnitor RR).hom
        2 4 6 rfl h_R v
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
    ∀ (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)) (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y))),
      ∀ v : H4_R,
      ∀ α : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2),
        ((HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2)) α.1 ∈
          (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).typeForms
            (F := ℂ) 2 2 ∧
        α.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
            (fun x v w => by
              convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
                exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin 4 → ℂ) x _).symm)).2.2.1 (2 + 2) ∧
        (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α = c v) →
        ∃ α' : (HodgeAtoms.closedForms (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2),
          (HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y) (2 + 2)) α'.1 ∈
            (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).typeForms
              (F := ℂ) 2 2 ∧
          (∀ (y : (AlgebraicGeometry.ComplexPoint Y)) (u : Fin (2 + 2) → TangentSpace 𝓘(ℝ, Fin 4 → ℂ) y), (α'.1.1 y u).im = 0) ∧
          α'.1 ∈ (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
            (fun x v w => by
              convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
                exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin 4 → ℂ) x _).symm)).2.2.1 (2 + 2) ∧
          (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) α' = c v := by
  intro _fourfold Y X _cp bundleData L hL h cup22 h2 EU H4_R H4_C c h2_Z h2_R H22
    pairings _q_C q_R EU2 h_R RR cupR σ hσ v α hα
  let : AlgebraicGeometry.Smooth Y.hom := hSmooth
  let : IsProjective Y.hom :=
    HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  let : AlgebraicGeometry.IsProper Y.hom := inferInstance
  let : AlgebraicGeometry.IsIntegral Y.left :=
    (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  let : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  let : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y)).2.1
  let : T2Space (AlgebraicGeometry.ComplexPoint Y) :=
    (HodgeAtoms.analytic_manifold_orientation_fundamental_class 4 Y).1.2.2.1
  let : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y)
  let e := HodgeAtoms.smoothKFormsToSmoothFormEquiv (E := Fin 4 → ℂ)
    (AlgebraicGeometry.ComplexPoint Y) (2 + 2)
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ)
    (AlgebraicGeometry.ComplexPoint Y)
  have hψexists :=
    HodgeAtoms.conj_closedForm_isOfType (E := Fin 4 → ℂ)
      (AlgebraicGeometry.ComplexPoint Y) (2 + 2) 2 2 α
      ((J.mem_typeForms 2 2 _).mp hα.1)
  let ψ := Classical.choose hψexists
  have hψspec := Classical.choose_spec hψexists
  have hψconj := hψspec.1
  have hψtypeMem : e ψ.1 ∈ J.typeForms (F := ℂ) 2 2 :=
    (J.mem_typeForms 2 2 _).mpr hψspec.2
  have hherm : HodgeAtoms.isHermitianMetric (Module.finrank ℂ (Fin 4 → ℂ)) rfl
      (AlgebraicGeometry.ComplexPoint Y) hσ.compatible.metric := fun x v w => by
    convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
      exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin 4 → ℂ) x _).symm
  have hψharm : ψ.1 ∈
      (HodgeAtoms.smoothHermitianHodgeData hσ.compatible.metric
            (fun x v w => by
              convert hσ.compatible.metric_inner_apply_apply x v w using 3 <;>
                exact (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin 4 → ℂ) x _).symm)).2.2.1 (2 + 2) :=
    primitive_form_real_representative_harmonic_conj
      (E := Fin 4 → ℂ) (Y := AlgebraicGeometry.ComplexPoint Y)
      (g := hσ.compatible.metric) (hg := hherm)
      (k := 2 + 2) (φ := α.1) (ψ := ψ.1) hψconj hα.2.1
  have hψclass :
      (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).1 (2 + 2) ψ =
        c v :=
    deRhamClass_conj_eq_real (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
      (HodgeAtoms.finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y)
      (2 + 2) v α ψ hψconj hα.2.2
  exact closedForms_average_real (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    hσ.compatible.metric hherm α ψ hψconj hα.1 hψtypeMem hα.2.1 hψharm (c v) hα.2.2 hψclass

end
