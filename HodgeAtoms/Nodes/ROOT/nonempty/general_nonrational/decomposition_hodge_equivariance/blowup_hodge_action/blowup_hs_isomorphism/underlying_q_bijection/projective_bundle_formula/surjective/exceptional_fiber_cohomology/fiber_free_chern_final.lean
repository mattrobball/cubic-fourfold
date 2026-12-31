module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation2

public section

open AlgebraicGeometry CategoryTheory Bundle

namespace HodgeAtoms

/-- Any two `ℤ`-linear structures on the category of abelian groups agree. -/
private theorem intLinear_eq (i : Linear ℤ (ModuleCat.{0} ℤ)) : i = ModuleCat.Algebra.instLinear := by
  have h : ∀ i j : Linear ℤ (ModuleCat.{0} ℤ), i = j := by
    rintro ⟨h, _, _⟩ ⟨h', _, _⟩
    have : h = h' := by
      funext M N
      exact Subsingleton.elim _ _
    subst this
    rfl
  exact h _ _

/-- Degree-two cohomology with lifted integral coefficients, formed with a given `ℤ`-linear
structure on the category of abelian groups. -/
private noncomputable abbrev liftedIntegralH2 (i : Linear ℤ (ModuleCat.{0} ℤ)) (X : TopCat.{0}) : ModuleCat ℤ :=
  @TopCat.singularCohomology (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift ℤ)) ℤ _ i
    (ModuleCat.of ℤ (ULift ℤ)) X 2

/-- The rational class of a lifted integral class of degree two, for a given `ℤ`-linear structure
on the category of abelian groups. -/
private noncomputable def rationalizeLifted (i : Linear ℤ (ModuleCat.{0} ℤ)) (X : TopCat.{0})
    (c : liftedIntegralH2 i X) :
    X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
    (singularCochainULiftIso ℚ X).1).hom
    ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 2
      (cast (congrArg (fun j => (liftedIntegralH2 j X : Type)) (intLinear_eq i)) c))

private theorem rationalizeLifted_instLinear (X : TopCat.{0})
    (c : liftedIntegralH2 ModuleCat.Algebra.instLinear X) :
    rationalizeLifted ModuleCat.Algebra.instLinear X c =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ X).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 2 c) :=
  congrArg (fun a : liftedIntegralH2 ModuleCat.Algebra.instLinear X =>
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℚ X).1).hom
      ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 2 a)) (cast_eq _ c)

private theorem rationalizeLifted_natural (i : Linear ℤ (ModuleCat.{0} ℤ)) {X Y : TopCat.{0}}
    (g : X ⟶ Y) (c : liftedIntegralH2 i Y) (e : liftedIntegralH2 i X)
    (he : e = (@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift ℤ)) ℤ _
      i (ModuleCat.of ℤ (ULift ℤ)) _ _ g 2).hom c) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ) (M := ModuleCat.of ℚ ℚ)
      g 2).hom (rationalizeLifted i Y c) = rationalizeLifted i X e := by
  obtain rfl := intLinear_eq i
  subst he
  have hnat : (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
        (M := ModuleCat.of ℚ ℚ) g 2).hom
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ Y).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ) Y).1.2 2 c)) =
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℚ X).1).hom
      ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 2
        ((@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _
          (ModuleCat.of ℤ (ULift ℤ)) ℤ _ ModuleCat.Algebra.instLinear
          (ModuleCat.of ℤ (ULift ℤ)) _ _ g 2).hom c)) :=
    ConcreteCategory.congr_hom (exceptionalFiberRationalPullback_morphEq g 2) c
  exact (congrArg (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) g 2).hom (rationalizeLifted_instLinear Y c)).trans
    (hnat.trans (rationalizeLifted_instLinear X _).symm)

private theorem rationalizeLifted_of_heq (i : Linear ℤ (ModuleCat.{0} ℤ)) (X : TopCat.{0})
    (c : liftedIntegralH2 i X) (c' : liftedIntegralH2 ModuleCat.Algebra.instLinear X)
    (h : HEq c' c) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℚ X).1).hom
      ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 2 c') = rationalizeLifted i X c := by
  obtain rfl := intLinear_eq i
  obtain rfl := eq_of_heq h
  exact (rationalizeLifted_instLinear X _).symm

private theorem rationalizeLifted_eq (X : TopCat.{0})
    (c : liftedIntegralH2 Linear.preadditiveIntLinear X) :
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℚ X).1).hom
      ((singularCoefficientChange (Int.castRingHom ℚ) X).1.2 2 c) =
      rationalizeLifted Linear.preadditiveIntLinear X c :=
  rationalizeLifted_of_heq Linear.preadditiveIntLinear X c c HEq.rfl

private theorem projectiveSpaceRationalHyperplane_eq_rationalizeLifted (k : ℕ) :
    rationalizeLifted Linear.preadditiveIntLinear
        (TopCat.of (TauCeti.ComplexProjectiveSpace (k + 1)))
        (TauCeti.complexEulerClass (r := 0) ℂ (HodgeAtoms.weightOneLineBundle (k + 1)).Fiber
          (Module.finrank_self ℂ)) =
      projectiveSpaceRationalHyperplane (k + 1) :=
  ((exceptionalFiberRationalHyperplane_eq k).trans (rationalizeLifted_eq _ _)).symm

/-- The rationalized Euler class of the standard twist on linear projectivization,
pulled back along the sphere-model homeomorphism, is the standard rational hyperplane
class of complex projective space. -/
theorem exceptionalFiberFreeChernFinal (k : ℕ) :
    (TopCat.singularCohomologyMap (TopCat.ofHom
        (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization (k + 1)).toContinuousMap) 2).hom
      (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ (TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ)))).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ)
          (TopCat.of (Projectivization ℂ (Fin (k + 2) → ℂ)))).1.2 2
          (TauCeti.complexEulerClass (r := 0) ℂ
            (Projectivization.twistCore (𝕜 := ℂ) (n := k + 1) 1).Fiber
            (Module.finrank_self ℂ)))) =
      projectiveSpaceRationalHyperplane (k + 1) :=
  (congrArg _ (rationalizeLifted_eq _ _)).trans
    ((rationalizeLifted_natural Linear.preadditiveIntLinear _ _ _
      (exceptionalFiberWeightEuler_eq_pullback k)).trans
      (projectiveSpaceRationalHyperplane_eq_rationalizeLifted k))

end HodgeAtoms
