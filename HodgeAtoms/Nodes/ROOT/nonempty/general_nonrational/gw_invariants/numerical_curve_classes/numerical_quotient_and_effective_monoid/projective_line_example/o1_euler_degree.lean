module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Cohomology
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Power
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] ULift.algebra'

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

/-- Projective space over a scheme `S`, with homogeneous coordinates indexed by `n`, lies over the
base `S`: its structure morphism is the projective-space structure map `ProjectiveSpace.toBase n S`,
the projection from the base change of the spectrum `Proj` of the graded ring of homogeneous
polynomials in the variables indexed by `n` over the integers, to `S`. -/
instance projectiveSpaceOverBase (n : Type*) (S : Scheme) :
    OverClass (ProjectiveSpace n S) S :=
  ⟨ProjectiveSpace.toBase n S⟩

universe u in
/-- The basis comparison of `Proj` of a polynomial ring with `Proj` of a symmetric algebra pulls
each twisting sheaf back to the twisting sheaf. -/
theorem basisProjComparison_pullback_twistingSheaf (R M ι : Type u) [CommRing R] [AddCommGroup M]
    [Module R M] (b : Module.Basis ι R M) (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback (HodgeAtoms.basisProjComparison R M ι b).hom).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) n) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι R) n) := by
  have key : ∀ (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule R M →+*ᵍ
        MvPolynomial.homogeneousSubmodule ι R)
      (g : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R M)
      (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f),
      Nonempty ((Scheme.Modules.pullback (Proj.mapIso f g hfg hgf).hom).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M) n) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule ι R) n) := by
    intro f g hfg hgf
    rw [Proj.mapIso_hom]
    exact ⟨asIso (Proj.pullbackTwistingSheafMap f _ n)⟩
  exact key _ _ _ _

universe u in
/-- The base-change projection of projective lines pulls each twisting sheaf back to the twisting
sheaf. -/
theorem baseChangeProjection_pullback_twistingSheaf (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback
        (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection R S)).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n) ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)) n) := by
  rw [TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection_eq_map]
  exact ⟨asIso (Proj.pullbackTwistingSheafMap _ _ n)⟩

/-- The projective line over a ring `S`, with its structure morphism and its coefficient
projection to `Proj` of the integral polynomial ring in two variables, is the fibre product of
`Spec S` and that `Proj` over the terminal scheme. -/
theorem isPullback_projectiveLine_terminal (S : Type) [CommRing S] [Algebra (ULift.{0} ℤ) S] :
    IsPullback
      (TauCeti.AlgebraicGeometry.projectiveLine S ↘ Spec (CommRingCat.of S))
      (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection (ULift.{0} ℤ) S ≫
        (HodgeAtoms.basisProjComparison (ULift.{0} ℤ) (Fin 2 → ULift.{0} ℤ) (Fin 2)
          (Pi.basisFun (ULift.{0} ℤ) (Fin 2))).inv)
      (terminal.from (Spec (CommRingCat.of S)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))) :=
  (TauCeti.AlgebraicGeometry.projectiveLine.isPullback_baseChangeProjection
    (ULift.{0} ℤ) S).flip.of_iso (Iso.refl _) (Iso.refl _)
    (HodgeAtoms.basisProjComparison (ULift.{0} ℤ) (Fin 2 → ULift.{0} ℤ) (Fin 2)
      (Pi.basisFun (ULift.{0} ℤ) (Fin 2))).symm
    (specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal)
    (by simp) (by simp) (terminalIsTerminal.hom_ext _ _) (terminalIsTerminal.hom_ext _ _)

universe u in
/-- The coefficient projection from the projective line over `S` to `Proj` of the polynomial
ring in two variables over `R` pulls each twisting sheaf back to the twisting sheaf. -/
theorem coefficientProjection_pullback_twistingSheaf (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] (n : ℤ) :
    Nonempty ((Scheme.Modules.pullback
        (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection R S ≫
          (HodgeAtoms.basisProjComparison R (Fin 2 → R) (Fin 2)
            (Pi.basisFun R (Fin 2))).inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) R) n) ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)) n) := by
  have key : ∀ (f : TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R) →+*ᵍ
        MvPolynomial.homogeneousSubmodule (Fin 2) R)
      (g : MvPolynomial.homogeneousSubmodule (Fin 2) R →+*ᵍ
        TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R))
      (hfg : Function.RightInverse g f) (hgf : Function.LeftInverse g f),
      Nonempty ((Scheme.Modules.pullback (Proj.mapIso f g hfg hgf).hom).obj
          (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n) ≅
        Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) R) n) := by
    intro f g hfg hgf
    rw [Proj.mapIso_hom]
    exact ⟨asIso (Proj.pullbackTwistingSheafMap f _ n)⟩
  obtain ⟨i⟩ : Nonempty ((Scheme.Modules.pullback
      (HodgeAtoms.basisProjComparison R (Fin 2 → R) (Fin 2) (Pi.basisFun R (Fin 2))).hom).obj
        (Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n) ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) R) n) := key _ _ _ _
  obtain ⟨j⟩ := baseChangeProjection_pullback_twistingSheaf R S n
  have w : (TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection R S ≫
      (HodgeAtoms.basisProjComparison R (Fin 2 → R) (Fin 2)
        (Pi.basisFun R (Fin 2))).inv) ≫
      (HodgeAtoms.basisProjComparison R (Fin 2 → R) (Fin 2)
        (Pi.basisFun R (Fin 2))).hom =
      TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection R S := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact ⟨(Scheme.Modules.pullback _).mapIso i.symm ≪≫
    (Scheme.Modules.pullbackComp _ _).app _ ≪≫
    eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj _) w) ≪≫ j⟩

/-- The Euler-characteristic degree of the degree-one twisting sheaf, pulled back to the complex
projective line along the second projection of its defining pullback, is one. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree"]
theorem projectiveLineCanonicalO1EulerDegree
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf
      (ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ))))
    (_hL : Nonempty
      (L.obj ≅
        (Scheme.Modules.pullback
            (pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
              (terminal.from
                (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)))))).obj
          (Proj.twistingSheaf
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) 1))) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ L = 1 := by
  have hP := isPullback_projectiveLine_terminal ℂ
  let e : TauCeti.AlgebraicGeometry.projectiveLine ℂ ⟶
      ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) := hP.isoPullback.hom
  let q : ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) :=
    pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))))
  have : IsIso e := inferInstanceAs (IsIso hP.isoPullback.hom)
  have he : e ≫ (ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)) ↘ Spec (CommRingCat.of ℂ)) =
      TauCeti.AlgebraicGeometry.projectiveLine ℂ ↘ Spec (CommRingCat.of ℂ) :=
    hP.isoPullback_hom_fst
  have hq : e ≫ q =
      TauCeti.AlgebraicGeometry.projectiveLine.baseChangeProjection (ULift.{0} ℤ) ℂ ≫
        (HodgeAtoms.basisProjComparison (ULift.{0} ℤ) (Fin 2 → ULift.{0} ℤ) (Fin 2)
          (Pi.basisFun (ULift.{0} ℤ) (Fin 2))).inv :=
    hP.isoPullback_hom_snd
  obtain ⟨i⟩ := _hL
  obtain ⟨j⟩ := coefficientProjection_pullback_twistingSheaf (ULift.{0} ℤ) ℂ 1
  have hL' : Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e).obj L).obj ≅
      Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Fin 2 → ℂ)) 1) :=
    ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj e L) ≪≫
      (Scheme.Modules.pullback e).mapIso i ≪≫
      (Scheme.Modules.pullbackComp e q).app _ ≪≫
      eqToIso (congrArg (fun φ ↦ (Scheme.Modules.pullback φ).obj _) hq) ≪≫ j⟩
  have h1 := (TauCeti.AlgebraicGeometry.projectiveLine.nonempty_iso_twistingSheaf_iff ℂ
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e).obj L) 1).1 hL'
  have h2 := TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_pullback_of_isIso (k := ℂ) e he
    (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
  rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk,
    TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk] at h2
  exact h2.symm.trans h1

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid

end
