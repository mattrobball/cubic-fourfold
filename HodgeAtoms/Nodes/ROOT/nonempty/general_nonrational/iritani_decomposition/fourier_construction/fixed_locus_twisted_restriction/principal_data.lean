module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_end
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_frame
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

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
variable {R : Type} [CommRing R] (t : R)
local notation "J₀" => Ideal.span ({t} : Set R)
local notation "P₀" => Spec (.of R)
local notation "U₀" => Spec (.of (R ⧸ J₀))
local notation "i₀" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₀))
local notation "V₀" => IdAt U₀
local notation "hP₀" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P₀)
local notation "hU₀" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U₀)
local notation "g₀" => inducedEtaleRingedToposMorphism (schemeStackMap i₀) hP₀ hU₀
local notation "D₀" => DifferentialStackModules (schemeStack U₀)
local notation "τ₀" => DerivedCategory.TStructure.t (C := D₀)
local notation "S₀" => DerivedCategory.singleFunctor D₀ 0
local notation "Q₀" => comparisonIdeal i₀

/-- A normalized conormal endpoint and a frame given by the defining
equation, chosen once for all squares involving this principal quotient. -/
structure BigJFixedPrincipalFrame (I : RelativeDmCotangentPresentation (schemeStackMap i₀)) where
  closed : ((τ₀).truncGE (-1)).obj (I.cotangentObject hU₀ (hP₀).isAlgebraicStack) ≅ ((S₀).obj Q₀)⟦(1 : ℤ)⟧
  f : 𝟙_ D₀ ≅ Q₀
  e : ((τ₀).truncGE (-1)).obj (DerivedCategory.Q.obj
    (cotangentCochainComplexOfSheafMap.{1} (g₀).structureMap)) ≅ ((S₀).obj Q₀)⟦(1 : ℤ)⟧
  he : isCotangentConormalTruncation.{1} (g₀).structureMap e
  hclosed : closed.hom = ((τ₀).truncGE (-1)).map (schemeCotangentPresentationIso i₀ I).inv ≫
    e.hom ≫ ((S₀).map (𝟙 Q₀))⟦(1 : ℤ)⟧'
  b : ((g₀).geometric.L.obj ((presheafToSheaf
    (etaleTopology (schemeStack P₀).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P₀ ⊤)))).obj.obj (op V₀)
  s : (cotangentKernelInSourceRing.{1} (g₀).structureMap).val.obj (op V₀)
  hs : cotangentKernelSectionValue (g₀).structureMap s =
    cotangentPulledBackRingSections (g₀).geometric (𝟙 _) b
      (((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P₀)).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : (P₀).Opens)))).hom
        (ULift.up ((Scheme.ΓSpecIso (.of R)).inv t)))
  hf : f.hom.val.app (op V₀)
    (1 : (structureSheafCommRing (schemeStack U₀).toSchPseudofunctor).obj.obj (op V₀)) =
      cotangentKernelSectionClass (g₀).structureMap s

/-- A regular equation provides a normalized frame on its quotient. -/
theorem bigJFixed_principal_data (ht : IsSMulRegular R t)
    (I : RelativeDmCotangentPresentation (schemeStackMap i₀)) :
    Nonempty (BigJFixedPrincipalFrame t I) := by
  have : AlgebraicGeometry.IsClosedImmersion i₀ :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective
      (CommRingCat.ofHom (Ideal.Quotient.mk J₀)) Ideal.Quotient.mk_surjective
  obtain ⟨closed, e, he, hc⟩ := bigJFixed_principal_end i₀ I
  obtain ⟨⟨b⟩, f, s, hf, hs⟩ := bigJFixed_principal_frame t ht
  exact ⟨⟨closed, f, e, he, hc, b, s, hs b, hf⟩⟩

end HodgeAtoms
