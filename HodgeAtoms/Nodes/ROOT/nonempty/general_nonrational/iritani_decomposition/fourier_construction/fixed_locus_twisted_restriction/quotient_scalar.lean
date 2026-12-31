module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_test
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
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

seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- Between fixed normalized frames on principal quotients, the derived
conormal comparison acts by the residue of the equation multiplier. -/
theorem bigJFixed_quotient_scalar {R R' : Type} [CommRing R] [CommRing R']
    (t : R) (t' u : R') (φ : R →+* R') (hφ : φ t = u * t')
    (h : DivAt t' ⟶ DivAt t) :
    let U := DivAt t
    let U' := DivAt t'
    let i := IncAt t
    let i' := IncAt t'
    let P := Spec (.of R)
    let P' := Spec (.of R')
    let r := Spec.map (CommRingCat.ofHom φ)
    let V' := IdAt U'
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
    let hU' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U')
    let gh := inducedEtaleRingedToposMorphism (schemeStackMap h) hU hU'
    let D' := DifferentialStackModules (schemeStack U')
    let Q := comparisonIdeal i
    let Q' := comparisonIdeal i'
    let F := Sheaf.modulePullback.{1} _ _ gh
    letI := Sheaf.modulePullbackMonoidal _ _ gh
    ∀ (I : RelativeDmCotangentPresentation (schemeStackMap i))
      (I' : RelativeDmCotangentPresentation (schemeStackMap i'))
    (γ : (show (schemeStack U').toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from schemeStackMap h) ≫
        (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap i) ≅
      (show (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor from schemeStackMap i') ≫
        (show (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap r))
      (a : BigJFixedPrincipalFrame t I) (a' : BigJFixedPrincipalFrame t' I'),
      ∃ (c : F.obj Q ⟶ Q') (d : 𝟙_ D' ⟶ 𝟙_ D'),
        (RelativeDmCotangentDescent hU hU' hP.isAlgebraicStack hP'.isAlgebraicStack
          (schemeStackMap i) (schemeStackMap i') (schemeStackMap h) (schemeStackMap r) γ I I').val ≫
          conormalTruncationMap a'.closed =
          (dmStackDerivedPullback (schemeStackMap h) hU hU').map (conormalTruncationMap a.closed) ≫
            ringedToposSinglePullbackComparison gh (-1) Q ≫ (DerivedCategory.singleFunctor D' (-1)).map c ∧
        (Functor.Monoidal.εIso F).hom ≫ F.map a.f.hom ≫ c = d ≫ a'.f.hom ∧
        d.val.app (op V') (1 : (structureSheafCommRing (schemeStack U').toSchPseudofunctor).obj.obj (op V')) =
          (toSheafify (etaleTopology (schemeStack U').toSchPseudofunctor)
            (structurePresheaf (schemeStack U').toSchPseudofunctor)).app (op V')
            ((representedGlobalSectionsEvaluation U').symm
              ((Scheme.ΓSpecIso (.of (R' ⧸ Ideal.span ({t'} : Set R')))).inv ((QuotAt t') u))) := by
  intro U U' i i' P P' r V' hP hU hP' hU' gh D' Q Q' F I I' γ a a'
  obtain ⟨c, d, hc, hf, hd⟩ := bigJFixed_principal_change t t' u φ hφ i i' h I I' γ
    a.closed a'.closed a.e a'.e a.he a'.he a.hclosed a'.hclosed
    a.b a'.b a.f a'.f a.s a'.s a.hs a'.hs a.hf a'.hf
  exact ⟨c, d, hc, hf, hd.trans (bigJFixed_principal_scalar (QuotAt t') u a'.b)⟩

end HodgeAtoms
