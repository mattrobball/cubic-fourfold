module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import TauCeti.AlgebraicGeometry.Cohomology.OpenImmersion
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective line over `Spec A`, built as `ProjectiveSpace (Fin 2)`, is isomorphic to
TauCeti's `projectiveLine A`. -/
noncomputable def p1IsoProjectiveLine (A : Type) [CommRing A] :
    ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) ≅
      TauCeti.AlgebraicGeometry.projectiveLine A :=
  (HodgeAtoms.projectiveSpaceProjIso (Fin 2) A).symm ≪≫
    HodgeAtoms.basisProjComparison A (Fin 2 → A) (Fin 2) (Pi.basisFun A (Fin 2))

/-- The isomorphism `p1IsoProjectiveLine` respects the structure morphisms to `Spec A`. -/
theorem p1IsoProjectiveLine_hom_over (A : Type) [CommRing A] :
    (p1IsoProjectiveLine A).hom ≫
        (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (CommRingCat.of A)) =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
  have key : ∀
      (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) A)
      (g : MvPolynomial.homogeneousSubmodule (Fin 2) A →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A))
      (h₁ : Function.RightInverse g f) (h₂ : Function.LeftInverse g f),
      (∀ r : A, f (algebraMap A (SymmetricAlgebra A (Fin 2 → A)) r) =
        algebraMap A (MvPolynomial (Fin 2) A) r) →
      (Proj.mapIso f g h₁ h₂).hom ≫
          Proj.toSpecZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A) 0))) =
        Proj.projToSpec (Fin 2) A := by
    intro f g h₁ h₂ hf
    rw [Proj.mapIso_hom, Proj.map_toSpecZero_assoc, ← Spec.map_comp]
    refine congrArg (fun φ => Proj.toSpecZero _ ≫ Spec.map φ) ?_
    refine CommRingCat.hom_ext (RingHom.ext fun r => Subtype.ext ?_)
    exact hf r
  have hB :
      (HodgeAtoms.basisProjComparison A (Fin 2 → A) (Fin 2) (Pi.basisFun A (Fin 2))).hom ≫
        Proj.toSpecZero (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A) 0))) =
      Proj.projToSpec (Fin 2) A :=
    key _ _ _ _ fun r =>
      AlgEquiv.commutes (SymmetricAlgebra.equivMvPolynomial (Pi.basisFun A (Fin 2))) r
  have hE : (HodgeAtoms.projectiveSpaceProjIso (Fin 2) A).symm.hom ≫
      Proj.projToSpec (Fin 2) A =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
    rw [Iso.symm_hom]
    rw [← HodgeAtoms.projectiveSpaceProjIso_hom_toBase (Fin 2) A]
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [TauCeti.SymmetricAlgebra.over_eq_projToSpec,
    TauCeti.SymmetricAlgebra.projToSpec_def]
  dsimp only [p1IsoProjectiveLine]
  rw [Iso.trans_hom, Category.assoc, hB, hE]

/-- The projective line over `Spec A` is proper over `Spec A`. -/
theorem p1_isProper (A : Type) [CommRing A] :
    IsProper (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) :=
  inferInstance

/-- The projective line over `Spec A` is smooth of relative dimension one over `Spec A`. -/
theorem p1_smoothOfRelativeDimension_one (A : Type) [CommRing A] :
    SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
  letI : (ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))).Over
      (Spec (CommRingCat.of A)) :=
    ⟨ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))⟩
  haveI : (p1IsoProjectiveLine A).hom.IsOver (Spec (CommRingCat.of A)) :=
    ⟨p1IsoProjectiveLine_hom_over A⟩
  exact CategoryTheory.Iso.smoothOfRelativeDimension_one_of_projectiveLine
    (p1IsoProjectiveLine A)

/-- The projective line over `Spec A` is geometrically connected over `Spec A`. -/
theorem p1_geometricallyConnected (A : Type) [CommRing A] :
    GeometricallyConnected (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
  letI : (ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))).Over
      (Spec (CommRingCat.of A)) :=
    ⟨ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))⟩
  haveI : (p1IsoProjectiveLine A).hom.IsOver (Spec (CommRingCat.of A)) :=
    ⟨p1IsoProjectiveLine_hom_over A⟩
  exact CategoryTheory.Iso.geometricallyConnected_of_projectiveLine
    (p1IsoProjectiveLine A)

/-- The projective line over `Spec A` has genus zero. -/
theorem p1_genusZero (A : Type) [CommRing A] :
    HodgeAtoms.Stack.GenusZero
      (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) := by
  intro K _ _ s
  obtain ⟨φ, rfl⟩ : ∃ φ : A →+* K, Spec.map (CommRingCat.ofHom φ) = s :=
    ⟨(Spec.preimage (show Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A) from s)).hom,
      by simp⟩
  letI : Algebra A K := φ.toAlgebra
  let e := p1IsoProjectiveLine A
  let g : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (algebraMap A K))
  change Subsingleton (Cohomology (SheafOfModules.unit
    (pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) g).ringCatSheaf) 1)
  have hbase : e.hom ≫
      (TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (CommRingCat.of A)) =
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) :=
    p1IsoProjectiveLine_hom_over A
  have hbase_inv : e.inv ≫
      ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      TauCeti.AlgebraicGeometry.projectiveLine A ↘ Spec (CommRingCat.of A) := by
    rw [← hbase, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hsq0 :=
    TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection A K
  have hsq : IsPullback
      (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection A K ≫ e.inv)
      (TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (CommRingCat.of K))
      (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
      (Spec.map (CommRingCat.ofHom (algebraMap A K))) := by
    refine hsq0.of_iso
      (P' := TauCeti.AlgebraicGeometry.projectiveLine K)
      (X' := ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)))
      (Y' := Spec (CommRingCat.of K))
      (Z' := Spec (CommRingCat.of A))
      (fst' := TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection A K ≫ e.inv)
      (snd' := TauCeti.AlgebraicGeometry.projectiveLine K ↘ Spec (CommRingCat.of K))
      (f' := ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
      (g' := Spec.map (CommRingCat.ofHom (algebraMap A K)))
      (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · rfl
    · rfl
    · exact hbase_inv.symm
    · rfl
  have e_fibre : pullback (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) g ≅
      TauCeti.AlgebraicGeometry.projectiveLine K := hsq.isoPullback.symm
  have hK : Subsingleton
      (Cohomology (SheafOfModules.unit
        (TauCeti.AlgebraicGeometry.projectiveLine K).ringCatSheaf) 1) := by
    let eunit :
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial
          (TauCeti.AlgebraicGeometry.projectiveLine K)).obj ≅
          SheafOfModules.unit (TauCeti.AlgebraicGeometry.projectiveLine K).ringCatSheaf := by
      rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj]
      exact TauCeti.SheafOfModules.freePUnitIsoUnit _
    have hsub : Subsingleton
        (Cohomology (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial
          (TauCeti.AlgebraicGeometry.projectiveLine K)).obj 1) :=
      TauCeti.AlgebraicGeometry.projectiveLine.subsingleton_cohomology_one_trivial K
    exact ⟨fun a b =>
      (ConcreteCategory.bijective_of_isIso
        ((Scheme.Modules.cohomologyFunctor _ 1).mapIso eunit.symm).hom).injective
        (hsub.elim _ _)⟩
  have key : ∀ {Y Y' : Scheme.{0}} (e : Y ≅ Y'),
      Subsingleton (Cohomology (SheafOfModules.unit Y'.ringCatSheaf) 1) →
        Subsingleton (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) := by
    intro Y Y' e hY'
    have htop : e.hom.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso e.hom
    have h1 : Subsingleton (cohomologyOn (SheafOfModules.unit Y'.ringCatSheaf) 1
        e.hom.opensRange) := by
      rw [htop]
      let i := cohomologyOnTopIso (SheafOfModules.unit Y'.ringCatSheaf) 1
      exact i.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr hY'
    let i2 := Scheme.Modules.cohomologyOnOpensRangeIso e.hom
      (SheafOfModules.unit Y'.ringCatSheaf) 1
    have h2 : Subsingleton (Cohomology
        (Scheme.Modules.restrict (SheafOfModules.unit Y'.ringCatSheaf) e.hom) 1) :=
      i2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h1
    let i3 := (Scheme.Modules.cohomologyFunctor Y 1).mapIso
      (Scheme.Modules.restrictUnitIso e.hom)
    exact i3.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mp h2
  exact key e_fibre hK

/-- Two disjoint sections on the projective line over `Spec A` given by coordinate vectors
`[1 : xj]` and `[yi : yj]` with `d = yj - xj * yi` a unit, packaged as a pointed prestable
family over `Spec A`. -/
noncomputable def p1TwoMarkedFamily
    {A : Type} [CommRing A] (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    TauCeti.AlgebraicGeometry.PointedPrestableFamily (Spec (CommRingCat.of A)) 2 :=
  letI : IsProper (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) :=
    p1_isProper A
  letI : SmoothOfRelativeDimension 1
      (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) :=
    p1_smoothOfRelativeDimension_one A
  letI : GeometricallyConnected
      (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A))) :=
    p1_geometricallyConnected A
  have hspan0 : Ideal.span (Set.range (![1, xj] : Fin 2 → A)) = ⊤ := by
    have h1 : (1 : A) ∈ Ideal.span (Set.range (![1, xj] : Fin 2 → A)) :=
      Ideal.subset_span ⟨0, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hspan1 : Ideal.span (Set.range (![yi, yj] : Fin 2 → A)) = ⊤ := by
    have hyj : yj ∈ Ideal.span (Set.range (![yi, yj] : Fin 2 → A)) :=
      Ideal.subset_span ⟨1, by simp⟩
    have hyi : yi ∈ Ideal.span (Set.range (![yi, yj] : Fin 2 → A)) :=
      Ideal.subset_span ⟨0, by simp⟩
    have hdmem : (d : A) ∈ Ideal.span (Set.range (![yi, yj] : Fin 2 → A)) := by
      have h : (d : A) = (-xj) * yi + yj := by rw [hd]; ring
      rw [h]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ (-xj) hyi) hyj
    exact Ideal.eq_top_of_isUnit_mem _ hdmem (Units.isUnit d)
  let σ0 : Spec (CommRingCat.of A) ⟶
      ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) :=
    projectiveCoordinatePoint (R := A) (![1, xj] : Fin 2 → A) hspan0
  let σ1 : Spec (CommRingCat.of A) ⟶
      ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) :=
    projectiveCoordinatePoint (R := A) (![yi, yj] : Fin 2 → A) hspan1
  have hmapid : CommRingCat.ofHom (algebraMap A A) = 𝟙 (CommRingCat.of A) := by
    ext a
    simp
  have hs0 : σ0 ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      𝟙 (Spec (CommRingCat.of A)) := by
    rw [projectiveCoordinatePoint_toBase, hmapid, Spec.map_id]
  have hs1 : σ1 ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) =
      𝟙 (Spec (CommRingCat.of A)) := by
    rw [projectiveCoordinatePoint_toBase, hmapid, Spec.map_id]
  have hσ0_chart :
      σ0 = Spec.map (CommRingCat.ofHom
          (Polynomial.aeval xj : Polynomial A →ₐ[A] A).toRingHom) ≫ p1Chart0 A := by
    dsimp only [σ0]
    rw [p1Chart0_eq A]
    have h := HodgeAtoms.projectiveCoordinatePoint_map (R := A)
      (f := (Polynomial.aeval xj : Polynomial A →ₐ[A] A))
      (x := (![1, Polynomial.X] : Fin 2 → Polynomial A))
      (by
        have h1 : (1 : Polynomial A) ∈
            Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
          Ideal.subset_span ⟨0, by simp⟩
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      (by
        have h1 : (1 : A) ∈ Ideal.span (Set.range fun i =>
            (Polynomial.aeval xj : Polynomial A →ₐ[A] A)
              ((![1, Polynomial.X] : Fin 2 → Polynomial A) i)) :=
          Ideal.subset_span ⟨0, by simp⟩
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    refine Eq.trans ?_ h.symm
    congr 2
    funext i
    fin_cases i <;> simp [Polynomial.aeval_X]
  haveI hU0 : Unique {i : Fin 2 // i ≠ 0} :=
    { default := ⟨1, by decide⟩
      uniq := fun i => by
        apply Subtype.ext
        exact Fin.eq_one_of_ne_zero i.1 i.2 }
  let g0 : MvPolynomial {i : Fin 2 // i ≠ 0} A →ₐ[A] Polynomial A :=
    MvPolynomial.uniqueAlgEquiv A {i : Fin 2 // i ≠ 0}
  have hp1Chart0_std : p1Chart0 A =
      Spec.map (CommRingCat.ofHom g0.toRingHom) ≫
        projectiveStandardChart (Fin 2) A 0 := by
    rw [p1Chart0_eq A]
    have hg0 : ∀ i : {i : Fin 2 // i ≠ 0},
        g0 (MvPolynomial.X i) *
          (![1, Polynomial.X] : Fin 2 → Polynomial A) 0 =
            (![1, Polynomial.X] : Fin 2 → Polynomial A) i.1 := by
      intro i
      have hi : i.1 = 1 := Fin.eq_one_of_ne_zero i.1 i.2
      rw [hi]
      have hX : g0 (MvPolynomial.X i) = Polynomial.X := by
        change (MvPolynomial.uniqueAlgEquiv A {i : Fin 2 // i ≠ 0})
          (MvPolynomial.X i) = Polynomial.X
        rw [MvPolynomial.uniqueAlgEquiv_apply]
        simp
      simp [hX]
    exact (HodgeAtoms.projectiveCoordinatePoint_stdChart (R := A)
      (![1, Polynomial.X] : Fin 2 → Polynomial A)
      (by
        have h1 : (1 : Polynomial A) ∈
            Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
          Ideal.subset_span ⟨0, by simp⟩
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      0).1 isUnit_one g0 hg0
  have hdisj01 : Disjoint (Set.range σ0) (Set.range σ1) := by
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨w0, hw0⟩ ⟨w1, hw1⟩
    have heq : σ0 w0 = σ1 w1 := by rw [hw0, hw1]
    have hw_eq : w0 = w1 := by
      calc
        w0 = (σ0 ≫ ProjectiveSpace.toBase (Fin 2)
              (Spec (CommRingCat.of A))) w0 := by
            rw [hs0]; rfl
        _ = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) (σ0 w0) := by
            rw [Scheme.Hom.comp_apply]
        _ = ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) (σ1 w1) := by
            rw [heq]
        _ = (σ1 ≫ ProjectiveSpace.toBase (Fin 2)
              (Spec (CommRingCat.of A))) w1 := by
            rw [Scheme.Hom.comp_apply]
        _ = w1 := by rw [hs1]; rfl
    subst w1
    have hmemStd0 : σ0 w0 ∈ Set.range (projectiveStandardChart (Fin 2) A 0).base := by
      have hσ0_fac : σ0 =
          Spec.map (CommRingCat.ofHom
              (Polynomial.aeval xj : Polynomial A →ₐ[A] A).toRingHom) ≫
            (Spec.map (CommRingCat.ofHom g0.toRingHom) ≫
              projectiveStandardChart (Fin 2) A 0) := by
        rw [hσ0_chart, hp1Chart0_std]
      refine ⟨(Spec.map (CommRingCat.ofHom g0.toRingHom))
          ((Spec.map (CommRingCat.ofHom
            (Polynomial.aeval xj : Polynomial A →ₐ[A] A).toRingHom)) w0), ?_⟩
      have hcomp : (projectiveStandardChart (Fin 2) A 0)
          ((Spec.map (CommRingCat.ofHom g0.toRingHom))
            ((Spec.map (CommRingCat.ofHom
              (Polynomial.aeval xj : Polynomial A →ₐ[A] A).toRingHom)) w0)) =
          σ0 w0 := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← hσ0_fac]
      exact hcomp
    have hmemChart : σ1 w0 ∈
        Set.range (projectiveStandardChart (Fin 2) A 0).base := by
      rw [← heq]
      exact hmemStd0
    have hyi_notmem : yi ∉ w0.asIdeal :=
      (HodgeAtoms.projectiveCoordinatePoint_stdChart (R := A) (A := A)
        (![yi, yj] : Fin 2 → A) hspan1 0).2 w0 hmemChart
    let B := Localization.Away yi
    let fA : A →ₐ[A] B := Algebra.ofId A B
    let loc : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A B))
    have hw_range : w0 ∈ Set.range (PrimeSpectrum.comap (algebraMap A B)) := by
      rw [PrimeSpectrum.localization_away_comap_range (R := A) (S := B) (r := yi)]
      exact hyi_notmem
    obtain ⟨w', hw'⟩ := hw_range
    let wS : Spec (CommRingCat.of B) := w'
    have hloc : loc wS = w0 := by
      dsimp only [loc]
      rw [Spec.map_apply]
      exact hw'
    have hloc_fA : loc = Spec.map (CommRingCat.ofHom fA.toRingHom) := rfl
    have hσ0_loc : loc ≫ σ0 =
        Spec.map (CommRingCat.ofHom
          (Polynomial.aeval (algebraMap A B xj) : Polynomial A →ₐ[A] B).toRingHom) ≫
          p1Chart0 A := by
      have hSpec : Spec.map (CommRingCat.ofHom fA.toRingHom) ≫
          Spec.map (CommRingCat.ofHom
            (Polynomial.aeval xj : Polynomial A →ₐ[A] A).toRingHom) =
          Spec.map (CommRingCat.ofHom
            (Polynomial.aeval (algebraMap A B xj) : Polynomial A →ₐ[A] B).toRingHom) := by
        have hAlg : (Polynomial.aeval (fA xj) : Polynomial A →ₐ[A] B) =
            fA.comp (Polynomial.aeval xj : Polynomial A →ₐ[A] A) :=
          Polynomial.aeval_algHom fA xj
        have hAlg' : (Polynomial.aeval (algebraMap A B xj) : Polynomial A →ₐ[A] B) =
            fA.comp (Polynomial.aeval xj : Polynomial A →ₐ[A] A) := by
          simpa [fA] using hAlg
        rw [← Spec.map_comp]
        apply congrArg Spec.map
        apply CommRingCat.hom_ext
        change fA.toRingHom.comp
            (Polynomial.aeval xj : Polynomial A →ₐ[A] A).toRingHom =
          (Polynomial.aeval (algebraMap A B xj) : Polynomial A →ₐ[A] B).toRingHom
        rw [hAlg']
        rfl
      rw [hσ0_chart, ← Category.assoc, hloc_fA, hSpec]
    let u : Bˣ := (IsLocalization.Away.algebraMap_isUnit (S := B) (x := yi)).unit
    have hu : (u : B) = algebraMap A B yi :=
      IsUnit.unit_spec (IsLocalization.Away.algebraMap_isUnit (S := B) (x := yi))
    have huu_inv : (u : B) * ((u⁻¹ : Bˣ) : B) = 1 :=
      Units.mul_inv u
    let uvec : Fin 2 → B := fun i => fA (![yi, yj] i)
    let v : B := algebraMap A B yj * ((u⁻¹ : Bˣ) : B)
    let vvec : Fin 2 → B := ![1, v]
    have hspan_uvec : Ideal.span (Set.range uvec) = ⊤ := by
      have h := HodgeAtoms.ideal_span_range_algHom_eq_top (R := A) (f := fA) hspan1
      simpa [uvec] using h
    have hspan_v : Ideal.span (Set.range vvec) = ⊤ := by
      have h1 : (1 : B) ∈ Ideal.span (Set.range vvec) :=
        Ideal.subset_span ⟨0, by simp [vvec]⟩
      exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
    have hσ1_pre : loc ≫ σ1 =
        projectiveCoordinatePoint (R := A) uvec hspan_uvec := by
      dsimp only [σ1]
      rw [hloc_fA]
      have h := HodgeAtoms.projectiveCoordinatePoint_map (R := A) (f := fA)
        (x := (![yi, yj] : Fin 2 → A)) hspan1 hspan_uvec
      simpa [uvec] using h
    have hkoord : ∀ k : Fin 2, uvec k = (u : B) * vvec k := by
      intro k
      fin_cases k
      · change algebraMap A B yi = (u : B) * 1
        rw [mul_one]
        exact hu.symm
      · change algebraMap A B yj = (u : B) * (algebraMap A B yj * ((u⁻¹ : Bˣ) : B))
        have h1 : (u : B) * (algebraMap A B yj * ((u⁻¹ : Bˣ) : B)) =
            algebraMap A B yj * ((u : B) * ((u⁻¹ : Bˣ) : B)) := by ring
        rw [h1, huu_inv, mul_one]
    have hpt1_rescale : projectiveCoordinatePoint (R := A) uvec hspan_uvec =
        projectiveCoordinatePoint (R := A) vvec hspan_v :=
      HodgeAtoms.projectiveCoordinatePoint_eq_of_unit_rescaling (R := A)
        uvec vvec hspan_uvec hspan_v u hkoord
    have hpt1_chart : projectiveCoordinatePoint (R := A) vvec hspan_v =
        Spec.map (CommRingCat.ofHom (Polynomial.aeval v : Polynomial A →ₐ[A] B).toRingHom) ≫
          p1Chart0 A := by
      rw [p1Chart0_eq A]
      have h := HodgeAtoms.projectiveCoordinatePoint_map (R := A)
        (f := (Polynomial.aeval v : Polynomial A →ₐ[A] B))
        (x := (![1, Polynomial.X] : Fin 2 → Polynomial A))
        (by
          have h1 : (1 : Polynomial A) ∈
              Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
            Ideal.subset_span ⟨0, by simp⟩
          exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        (by
          have h1 : (1 : B) ∈ Ideal.span (Set.range fun i =>
              (Polynomial.aeval v : Polynomial A →ₐ[A] B)
                ((![1, Polynomial.X] : Fin 2 → Polynomial A) i)) :=
            Ideal.subset_span ⟨0, by simp⟩
          exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      refine Eq.trans ?_ h.symm
      congr 2
      funext i
      fin_cases i <;> simp [vvec, v, Polynomial.aeval_X]
    have hσ1_loc : loc ≫ σ1 =
        Spec.map (CommRingCat.ofHom (Polynomial.aeval v : Polynomial A →ₐ[A] B).toRingHom) ≫
          p1Chart0 A :=
      hσ1_pre.trans (hpt1_rescale.trans hpt1_chart)
    have hloc_eq : (loc ≫ σ0) wS = (loc ≫ σ1) wS := by
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hloc, heq]
    have hpoint0 : (loc ≫ σ0) wS =
        (p1Chart0 A) (Spec.map (CommRingCat.ofHom
          (Polynomial.aeval (algebraMap A B xj) : Polynomial A →ₐ[A] B).toRingHom) wS) := by
      rw [hσ0_loc, Scheme.Hom.comp_apply]
    have hpoint1 : (loc ≫ σ1) wS =
        (p1Chart0 A) (Spec.map (CommRingCat.ofHom
          (Polynomial.aeval v : Polynomial A →ₐ[A] B).toRingHom) wS) := by
      rw [hσ1_loc, Scheme.Hom.comp_apply]
    haveI : IsOpenImmersion (p1Chart0 A) := (p1Charts_props A).1
    have hp : Spec.map (CommRingCat.ofHom
          (Polynomial.aeval (algebraMap A B xj) : Polynomial A →ₐ[A] B).toRingHom) wS =
        Spec.map (CommRingCat.ofHom
          (Polynomial.aeval v : Polynomial A →ₐ[A] B).toRingHom) wS := by
      apply (p1Chart0 A).isOpenEmbedding.injective
      rw [← hpoint0, ← hpoint1]
      exact hloc_eq
    have hp' : PrimeSpectrum.comap
          (Polynomial.aeval (algebraMap A B xj) : Polynomial A →ₐ[A] B).toRingHom wS =
        PrimeSpectrum.comap
          (Polynomial.aeval v : Polynomial A →ₐ[A] B).toRingHom wS := by
      rw [Spec.map_apply] at hp
      rw [Spec.map_apply] at hp
      exact hp
    let q : Polynomial A := Polynomial.X - Polynomial.C xj
    have hq_ker0 : Polynomial.aeval (algebraMap A B xj) q = 0 := by
      simp [q]
    have hq_p0 : q ∈ (PrimeSpectrum.comap
        (Polynomial.aeval (algebraMap A B xj) : Polynomial A →ₐ[A] B).toRingHom wS).asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
      change Polynomial.aeval (algebraMap A B xj) q ∈ wS.asIdeal
      rw [hq_ker0]
      exact wS.asIdeal.zero_mem
    have hq_p1 : q ∈ (PrimeSpectrum.comap
        (Polynomial.aeval v : Polynomial A →ₐ[A] B).toRingHom wS).asIdeal := by
      rwa [hp'] at hq_p0
    have hmemv : v - algebraMap A B xj ∈ wS.asIdeal := by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] at hq_p1
      simpa [q, v, Polynomial.aeval_X] using hq_p1
    have hmul : algebraMap A B yi * (v - algebraMap A B xj) ∈ wS.asIdeal :=
      wS.asIdeal.mul_mem_left _ hmemv
    have hval : algebraMap A B yi * (v - algebraMap A B xj) =
        algebraMap A B (d : A) := by
      have hyi_inv : algebraMap A B yi * ((u⁻¹ : Bˣ) : B) = 1 := by
        rw [← hu]
        exact huu_inv
      have hd' : (d : A) = yj - xj * yi := hd
      rw [hd', map_sub, map_mul]
      dsimp only [v]
      rw [mul_sub]
      have hswap : algebraMap A B yi * (algebraMap A B yj * ((u⁻¹ : Bˣ) : B)) =
          algebraMap A B yj * (algebraMap A B yi * ((u⁻¹ : Bˣ) : B)) := by ring
      rw [hswap, hyi_inv, mul_one, mul_comm (algebraMap A B yi) (algebraMap A B xj)]
    have hd_mem : algebraMap A B (d : A) ∈ wS.asIdeal := by
      rw [← hval]
      exact hmul
    have hd_unit : IsUnit (algebraMap A B (d : A)) :=
      IsUnit.map (algebraMap A B) (Units.isUnit d)
    exact wS.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hd_mem hd_unit)
  let marks : Fin 2 → (Spec (CommRingCat.of A) ⟶
      ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))) := ![σ0, σ1]
  TauCeti.AlgebraicGeometry.PointedPrestableFamily.ofSmooth
    (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)))
    marks
    (by
      intro i
      fin_cases i
      · simpa [marks] using hs0
      · simpa [marks] using hs1)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [marks] using hdisj01
      · simpa [marks] using hdisj01.symm
      · exact (hij rfl).elim)

/-- The total space of `p1TwoMarkedFamily` is the projective line over `Spec A`. -/
theorem p1TwoMarkedFamily_total
    {A : Type} [CommRing A] (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1TwoMarkedFamily xj yi yj d hd).total =
      ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) := by
  rfl

/-- The structure morphism of `p1TwoMarkedFamily` is the base projection of `ProjectiveSpace`. -/
theorem p1TwoMarkedFamily_toBase
    {A : Type} [CommRing A] (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1TwoMarkedFamily xj yi yj d hd).toBase =
      (show ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) =
        (p1TwoMarkedFamily xj yi yj d hd).total from by rfl) ▸
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of A)) := by
  rfl

/-- The zeroth marking of `p1TwoMarkedFamily` is the coordinate point `[1 : xj]`. -/
theorem p1TwoMarkedFamily_marking_zero
    {A : Type} [CommRing A] (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1TwoMarkedFamily xj yi yj d hd).marking 0 =
      (show ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) =
        (p1TwoMarkedFamily xj yi yj d hd).total from by rfl) ▸
        projectiveCoordinatePoint (R := A) (![1, xj] : Fin 2 → A)
          (by
            have h1 : (1 : A) ∈ Ideal.span (Set.range (![1, xj] : Fin 2 → A)) :=
              Ideal.subset_span ⟨0, by simp⟩
            exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one) := by
  rfl

/-- The first marking of `p1TwoMarkedFamily` is the coordinate point `[yi : yj]`. -/
theorem p1TwoMarkedFamily_marking_one
    {A : Type} [CommRing A] (xj yi yj : A) (d : Aˣ) (hd : (d : A) = yj - xj * yi) :
    (p1TwoMarkedFamily xj yi yj d hd).marking 1 =
      (show ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A)) =
        (p1TwoMarkedFamily xj yi yj d hd).total from by rfl) ▸
        projectiveCoordinatePoint (R := A) (![yi, yj] : Fin 2 → A)
          (by
            have hyj : yj ∈ Ideal.span (Set.range (![yi, yj] : Fin 2 → A)) :=
              Ideal.subset_span ⟨1, by simp⟩
            have hyi : yi ∈ Ideal.span (Set.range (![yi, yj] : Fin 2 → A)) :=
              Ideal.subset_span ⟨0, by simp⟩
            have hdmem : (d : A) ∈ Ideal.span (Set.range (![yi, yj] : Fin 2 → A)) := by
              have h : (d : A) = (-xj) * yi + yj := by rw [hd]; ring
              rw [h]
              exact Ideal.add_mem _ (Ideal.mul_mem_left _ (-xj) hyi) hyj
            exact Ideal.eq_top_of_isUnit_mem _ hdmem (Units.isUnit d)) := by
  rfl

end HodgeAtoms
