module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Oka.Analytification.GAGA.ProjectiveGAGA
import Hironaka.Algebra.Proj.BaseChange

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HodgeAtoms
open ComplexAnalytic
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Projectivity transports from the structure morphism over `Spec ℂ` to the
predicate `IsProjectiveℂ` on Oka's category of schemes locally of finite type over
`Spec (ULift ℂ)`. If the structure morphism is projective and locally of finite type,
the scheme viewed through `schemeLFTOfOverComplex` admits a closed immersion over
`Spec (ULift ℂ)` into some Oka projective space. -/
@[blueprint "scheme_lft_projective"]
theorem scheme_lft_projective
    (X : Over (Spec (CommRingCat.of ℂ))) [IsProjective X.hom]
    (hLFT : LocallyOfFiniteType X.hom) :
    ComplexAnalytic.IsProjectiveℂ (schemeLFTOfOverComplex X hLFT) := by
  obtain ⟨P⟩ := (inferInstance : IsProjective X.hom).nonempty_presentation
  let n := P.ambientDimension
  let T₀ := Spec (CommRingCat.of ℂ)
  let T₁ := Spec (CommRingCat.of (ULift.{0} ℂ))
  let baseMap : T₀ ⟶ T₁ := Spec.map (CommRingCat.ofHom
    (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom)
  have hbaseMap : IsIso baseMap := by
    dsimp [baseMap]
    exact (Scheme.Spec.mapIso
      ((ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toCommRingCatIso).op).isIso_hom
  letI : IsIso baseMap := hbaseMap
  let Q₀ := _root_.ProjectiveSpace (Fin (n + 1)) T₀
  let Q₁ := _root_.ProjectiveSpace (Fin (n + 1)) T₁
  let changeBase : Q₀ ⟶ Q₁ := Limits.pullback.map
    (terminal.from T₀)
    (terminal.from (Proj (fun k => MvPolynomial.homogeneousSubmodule
      (Fin (n + 1)) (ULift.{0} ℤ) k)))
    (terminal.from T₁)
    (terminal.from (Proj (fun k => MvPolynomial.homogeneousSubmodule
      (Fin (n + 1)) (ULift.{0} ℤ) k)))
    baseMap (𝟙 _) (𝟙 _)
    (by apply terminalIsTerminal.hom_ext)
    (by simp)
  have hchangeBase : changeBase ≫ ProjectiveSpace.toBase (Fin (n + 1)) T₁ =
      ProjectiveSpace.toBase (Fin (n + 1)) T₀ ≫ baseMap := by
    dsimp [changeBase, ProjectiveSpace.toBase, Limits.pullback.map]
    exact Limits.pullback.lift_fst _ _ _
  letI : IsIso changeBase := by
    dsimp [changeBase]
    exact Limits.pullback.map_isIso
      (terminal.from T₀)
      (terminal.from (Proj (fun k => MvPolynomial.homogeneousSubmodule
        (Fin (n + 1)) (ULift.{0} ℤ) k)))
      (terminal.from T₁)
      (terminal.from (Proj (fun k => MvPolynomial.homogeneousSubmodule
        (Fin (n + 1)) (ULift.{0} ℤ) k)))
      baseMap (𝟙 _) (𝟙 _)
      (by apply terminalIsTerminal.hom_ext)
      (by simp)

  let A₀ : ℕ → Submodule (ULift.{0} ℤ)
      (MvPolynomial (Fin (n + 1)) (ULift.{0} ℤ)) := fun k =>
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℤ) k
  let A₁ : ℕ → Submodule (ULift.{0} ℂ)
      (MvPolynomial (Fin (n + 1)) (ULift.{0} ℂ)) := fun k =>
    MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0} ℂ) k
  letI : GradedAlgebra A₀ := MvPolynomial.gradedAlgebra
  letI : GradedAlgebra A₁ := MvPolynomial.gradedAlgebra
  let coeff : ULift.{0} ℤ →+* ULift.{0} ℂ :=
    (Int.castRingHom (ULift.{0} ℂ)).comp (ULift.ringEquiv.toRingHom)
  let coeffMap : A₀ →+*ᵍ A₁ := {
    __ := MvPolynomial.map coeff
    map_mem := by
      intro k p hp
      change (MvPolynomial.map coeff p).IsHomogeneous k
      exact (MvPolynomial.mem_homogeneousSubmodule k p).mp hp |>.map coeff
  }
  have hCoeffMap : HomogeneousIdeal.irrelevant A₁ ≤
      HomogeneousIdeal.map coeffMap (HomogeneousIdeal.irrelevant A₀) := by
    let J : Ideal (MvPolynomial (Fin (n + 1)) (ULift.{0} ℂ)) :=
      (HomogeneousIdeal.irrelevant A₀).toIdeal.map coeffMap
    have hX : Ideal.span (Set.range (MvPolynomial.X : Fin (n + 1) →
        MvPolynomial (Fin (n + 1)) (ULift.{0} ℂ))) ≤ J := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hx : MvPolynomial.X i ∈ HomogeneousIdeal.irrelevant A₀ :=
        HomogeneousIdeal.mem_irrelevant_of_mem A₀ (by decide)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
            (MvPolynomial.isHomogeneous_X (R := ULift.{0} ℤ) i))
      simpa [J, coeffMap, MvPolynomial.map_X] using
        (Ideal.mem_map_of_mem coeffMap hx)
    have hvars : MvPolynomial.idealOfVars (Fin (n + 1)) (ULift.{0} ℂ) ≤ J := by
      simpa [MvPolynomial.idealOfVars] using hX
    apply (HomogeneousIdeal.irrelevant_le
      (𝒜 := A₁)
      (P := HomogeneousIdeal.map coeffMap (HomogeneousIdeal.irrelevant A₀))).mpr
    intro k hk
    change (A₁ k).toAddSubmonoid ≤ J.toAddSubmonoid
    intro p hp
    apply hvars
    rw [MvPolynomial.idealOfVars, ← Set.image_univ,
      MvPolynomial.mem_ideal_span_X_image]
    intro d hd
    have hdegree : d.degree = k := by
      have hhom : p.IsHomogeneous k :=
        (MvPolynomial.mem_homogeneousSubmodule k p).mp hp
      have hcoeff : p.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
      have h := hhom hcoeff
      rw [Finsupp.degree_eq_weight_one]
      change Finsupp.weight 1 d = k
      exact h
    have hdne : d ≠ 0 := by
      intro hzero
      subst d
      have : k = 0 := by simpa using hdegree.symm
      omega
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hdne
    exact ⟨i, Set.mem_univ i, Finsupp.mem_support_iff.mp hi⟩

  let deg0 : A₁ 0 ≃+* ULift.{0} ℂ :=
    ProjectiveSpace.degreeZeroEquiv (Fin (n + 1)) (ULift.{0} ℂ)
  let b : Proj A₁ ⟶ T₁ :=
    Proj.toSpecZero A₁ ≫ Scheme.Spec.map
      (deg0.symm.toCommRingCatIso.hom.op)
  let nativeToRelative : Proj A₁ ⟶ Q₁ :=
    Limits.pullback.lift b (Proj.map coeffMap hCoeffMap) (by
      apply terminalIsTerminal.hom_ext)
  have hnativeBase : nativeToRelative ≫ ProjectiveSpace.toBase
      (Fin (n + 1)) T₁ = b := by
    dsimp [nativeToRelative, ProjectiveSpace.toBase]
    exact Limits.pullback.lift_fst _ _ _

  letI : Algebra (ULift.{0} ℤ) (ULift.{0} ℂ) := coeff.toAlgebra
  have hSquare : IsPullback
      (Proj.projToSpec (Fin (n + 1)) (ULift.{0} ℂ))
      (Proj.projMap (Fin (n + 1)) (ULift.{0} ℤ) (ULift.{0} ℂ))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (ULift.{0} ℤ) (ULift.{0} ℂ))))
      (Proj.projToSpec (Fin (n + 1)) (ULift.{0} ℤ)) :=
    Proj.isPullback_projMap (Fin (n + 1)) (ULift.{0} ℤ) (ULift.{0} ℂ)
  have hTerm : IsTerminal (Spec (CommRingCat.of (ULift.{0} ℤ))) :=
    specULiftZIsTerminal
  let eZ : Spec (CommRingCat.of (ULift.{0} ℤ)) ≅ ⊤_ Scheme :=
    hTerm.uniqueUpToIso terminalIsTerminal
  have hto : ProjectiveSpace.toBase (Fin (n + 1)) T₁ =
      Limits.pullback.fst (terminal.from T₁)
        (terminal.from (Proj A₀)) := rfl
  have hfst : nativeToRelative ≫ Limits.pullback.fst (terminal.from T₁)
      (terminal.from (Proj A₀)) = Proj.projToSpec (Fin (n + 1)) (ULift.{0} ℂ) := by
    rw [← hto, hnativeBase, Proj.projToSpec]
    congr 1
  have hsnd : nativeToRelative ≫ Limits.pullback.snd (terminal.from T₁)
      (terminal.from (Proj A₀)) =
      Proj.projMap (Fin (n + 1)) (ULift.{0} ℤ) (ULift.{0} ℂ) := by
    dsimp [nativeToRelative]
    erw [Limits.pullback.lift_snd]
    rfl
  have hpb : IsPullback
      (nativeToRelative ≫ Limits.pullback.fst (terminal.from T₁) (terminal.from (Proj A₀)))
      (nativeToRelative ≫ Limits.pullback.snd (terminal.from T₁) (terminal.from (Proj A₀)))
      (terminal.from T₁) (terminal.from (Proj A₀)) := by
    refine IsPullback.of_iso hSquare (Iso.refl _) (Iso.refl _) (Iso.refl _) eZ ?_ ?_ ?_ ?_
    · simpa using hfst.symm
    · simpa using hsnd.symm
    · exact terminalIsTerminal.hom_ext _ _
    · exact terminalIsTerminal.hom_ext _ _
  have hhom : hpb.isoPullback.hom = nativeToRelative := by
    apply Limits.pullback.hom_ext
    · exact hpb.isoPullback_hom_fst
    · exact hpb.isoPullback_hom_snd
  have hnativeIso : IsIso nativeToRelative := by
    have hIso : IsIso hpb.isoPullback.hom := hpb.isoPullback.isIso_hom
    rw [hhom] at hIso
    exact hIso
  let nativeIso : Proj A₁ ≅ Q₁ := asIso nativeToRelative
  have hSpec : ProjectiveSpace.toSpec n (ULift.{0} ℂ) = b := by
    dsimp [ProjectiveSpace.toSpec, b]
    congr 1

  have hClosedP : IsClosedImmersion P.immersion := P.isClosedImmersion
  letI : IsClosedImmersion P.immersion := hClosedP
  let i : schemeLFTOfOverComplex X hLFT ⟶ ComplexAnalytic.projectiveSpace n :=
    ObjectProperty.homMk (Over.homMk
      (P.immersion ≫ changeBase ≫ nativeIso.inv) (by
        change P.immersion ≫ changeBase ≫ nativeIso.inv ≫
          (ComplexAnalytic.projectiveSpace n).obj.hom = X.hom ≫ baseMap
        have hinv : nativeIso.inv ≫ b = ProjectiveSpace.toBase (Fin (n + 1)) T₁ := by
          calc
            nativeIso.inv ≫ b =
                nativeIso.inv ≫ (nativeToRelative ≫
                  ProjectiveSpace.toBase (Fin (n + 1)) T₁) := by rw [← hnativeBase]
            _ = (nativeIso.inv ≫ nativeIso.hom) ≫
                  ProjectiveSpace.toBase (Fin (n + 1)) T₁ := by
                dsimp [nativeIso]
                rw [← Category.assoc]
            _ = ProjectiveSpace.toBase (Fin (n + 1)) T₁ := by simp
        rw [ComplexAnalytic.projectiveSpace_obj_hom]
        rw [hSpec]
        have hPbase : P.immersion ≫ ProjectiveSpace.toBase (Fin (n + 1)) T₀ = X.hom := by
          simpa [n, T₀] using P.immersion_toBase
        calc
          P.immersion ≫ changeBase ≫ nativeIso.inv ≫ b =
              P.immersion ≫ changeBase ≫ ProjectiveSpace.toBase (Fin (n + 1)) T₁ :=
                congrArg (fun f => P.immersion ≫ changeBase ≫ f) hinv
          _ = P.immersion ≫ ProjectiveSpace.toBase (Fin (n + 1)) T₀ ≫ baseMap := by
                exact congrArg (fun f => P.immersion ≫ f) hchangeBase
          _ = (P.immersion ≫ ProjectiveSpace.toBase (Fin (n + 1)) T₀) ≫ baseMap := by
                rw [← Category.assoc]
          _ = X.hom ≫ baseMap := by rw [hPbase]))
  have hClosed : IsClosedImmersion i.hom.left := by
    change IsClosedImmersion (P.immersion ≫ changeBase ≫ nativeIso.inv)
    have hClosedChange : IsClosedImmersion changeBase := by infer_instance
    have hClosedNative : IsClosedImmersion nativeIso.inv := by infer_instance
    letI : IsClosedImmersion changeBase := hClosedChange
    letI : IsClosedImmersion nativeIso.inv := hClosedNative
    exact IsClosedImmersion.comp P.immersion (changeBase ≫ nativeIso.inv)
  exact ⟨n, i, hClosed⟩

end HodgeAtoms
