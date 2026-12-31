module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.framed_cube
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false
local notation "QuotAt" t:arg => Ideal.Quotient.mk (Ideal.span ({t} : Set _))
local notation "DivAt" t:arg => Spec (.of (_ ⧸ Ideal.span ({t} : Set _)))
local notation "IncAt" t:arg => Spec.map (CommRingCat.ofHom (QuotAt t))

open CategoryTheory.Sheaf Functor.Monoidal
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X

set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- On a common refinement of a square of principal quotients, the
comparison of the two normalized frames is the pullback of the residue
of the multiplier relating their defining equations. -/
theorem bigJFixed_quotient_cube {R R' : Type} [CommRing R] [CommRing R']
    (t : R) (t' u : R') (φ : R →+* R') (hφ : φ t = u * t')
    (h : DivAt t' ⟶ DivAt t) :
    let U := DivAt t
    let U' := DivAt t'
    let j := IncAt t
    let i' := IncAt t'
    let P := Spec (.of R)
    let P' := Spec (.of R')
    let r := Spec.map (CommRingCat.ofHom φ)
    let V' := IdAt U'
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let D' := DifferentialStackModules (schemeStack U')

    let M₁ := schemeStack U
    let M₂ := schemeStack U'
    let B₁ := schemeStack P
    let B₂ := schemeStack P'
    let p₁ : St M₁ ⟶ St B₁ := schemeStackMap j
    let p₂ : St M₂ ⟶ St B₂ := schemeStackMap i'
    let τ : St M₂ ⟶ St M₁ := schemeStackMap h
    let i : St B₂ ⟶ St B₁ := schemeStackMap r
    ∀ (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
      (c : τ ≫ p₁ ≅ p₂ ≫ i)
      (w₁ : BigJFixedPrincipalFrame t P₁) (w₂ : BigJFixedPrincipalFrame t' P₂)
      {C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St B₂)
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π₂ ≫ p₂ ≅ ρ₂ ≫ q₂)
    (iC : St C₂ ⟶ St C₁) (θ : St U₂ ⟶ St U₁) (eC : iC ≫ q₁ ≅ q₂ ≫ i)
    (cell : θ ≫ π₁ ≅ π₂ ≫ τ) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (_hpt : ∀ T x,
      (p₁.app T).toFunctor.map ((cell.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂)
    (hK : (R₁.cotangentObject hU₁ hC₁).IsLE (-1)),
    let hM₁ : IsDeligneMumford M₁ := hU
    let hM₂ : IsDeligneMumford M₂ := hU'
    let hB₁ : IsAlgebraicStack B₁ := hP.isAlgebraicStack
    let hB₂ : IsAlgebraicStack B₂ := hP'.isAlgebraicStack
    let M := comparisonIdeal j
    let M' := comparisonIdeal i'
    let e : (DerivedCategory.TStructure.t.truncGE (-1)).obj (P₁.cotangentObject hM₁ hB₁) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧ := w₁.closed
    let e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (P₂.cotangentObject hM₂ hB₂) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M')⟦(1 : ℤ)⟧ := w₂.closed
    let hL := isLE_of_conormalTruncation e
    let hJ := isLE_of_conormalTruncation e'
    let a := inducedEtaleRingedToposMorphism π₂ hM₂ hU₂
    let m := inducedEtaleRingedToposMorphism π₁ hM₁ hU₁
    let s := inducedEtaleRingedToposMorphism θ hU₁ hU₂
    let d := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val
    let v := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ P₂ R₂).val
    let w := (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ R₁ R₂).val
    let A := modulePullback.{1} _ _ a
    let L := modulePullback.{1} _ _ m
    let S := modulePullback.{1} _ _ s
    letI := modulePullbackMonoidal _ _ a
    letI := modulePullbackMonoidal _ _ m
    letI := modulePullbackMonoidal _ _ s
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules U₂) (-1)
    let H₁ := DerivedCategory.homologyFunctor (DifferentialStackModules U₁) (-1)
    let F := (derivedPullbackTopHomologyIso m _ (-1) hL).inv ≫ H₁.map d
    let G := (derivedPullbackTopHomologyIso a _ (-1) hJ).inv ≫ H.map v
    let z := (derivedPullbackTopHomologyIso s _ (-1) hK).inv ≫ H.map w
    let y := homologyToSingleAddEquiv _ (-1) hL _ (conormalTruncationMap e)
    let y' := homologyToSingleAddEquiv _ (-1) hJ _ (conormalTruncationMap e')
    ∀ (N : DifferentialStackModules U₁) (E : N ⟶ H₁.obj (R₁.cotangentObject hU₁ hC₁))
      [IsIso E] [IsIso F] [IsIso G] (k : N ≅ L.obj M)
      (_ : F ≫ inv E ≫ k.hom = L.map y),
      ∃ δ : 𝟙_ D' ⟶ 𝟙_ D',
        δ.val.app (op V') (1 : (structureSheafCommRing (schemeStack U').toSchPseudofunctor).obj.obj (op V')) =
          (toSheafify (etaleTopology (schemeStack U').toSchPseudofunctor)
            (structurePresheaf (schemeStack U').toSchPseudofunctor)).app (op V')
            ((representedGlobalSectionsEvaluation U').symm
              ((Scheme.ΓSpecIso (.of (R' ⧸ Ideal.span ({t'} : Set R')))).inv ((QuotAt t') u))) ∧
        (εIso S).hom ≫ S.map ((εIso L).hom ≫ L.map w₁.f.hom ≫ k.inv) ≫
          S.map E ≫ z ≫ inv G ≫ A.map y' =
        ((εIso A).hom ≫ A.map δ ≫ (εIso A).inv) ≫ (εIso A).hom ≫ A.map w₂.f.hom := by
  intro U U' j i' P P' r V' hP hU hP' hU' D' M₁ M₂ B₁ B₂ p₁ p₂ τ i P₁ P₂ c w₁ w₂
    C₁ C₂ U₁ U₂ hU₁ hU₂ hC₁ hC₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ iC θ eC cell eρ hpt R₁ R₂ hK
    hM₁ hM₂ hB₁ hB₂ M M' e e' hL hJ a m s d v w A L S H H₁ F G z y y' N E hE hF hG k hk
  obtain ⟨C, δ, eq, hf, hd⟩ := bigJFixed_quotient_scalar t t' u φ hφ h P₁ P₂ c w₁ w₂
  refine ⟨δ, hd, ?_⟩
  with_reducible_and_instances
    refine @bigJFixed_framed_cube M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂
      hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂ p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC cell eρ
      hpt P₁ P₂ R₁ R₂ M M' e e' hK N E hE hF hG k hk C w₁.f w₂.f δ ?_ ?_

  · exact eq
  · exact hf
end HodgeAtoms
