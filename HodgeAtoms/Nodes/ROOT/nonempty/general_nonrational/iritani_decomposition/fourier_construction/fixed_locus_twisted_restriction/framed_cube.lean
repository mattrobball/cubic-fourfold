module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.principal_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_square
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X

open Functor.Monoidal MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- A comparison of conormal maps in unit frames induces the corresponding
framed comparison on a common refinement of the two presentations. -/
theorem bigJFixed_framed_cube
    {M₁ M₂ B₁ B₂ C₁ C₂ U₁ U₂ : StackInGroupoids.{0}}
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack B₂)
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : St M₁ ⟶ St B₁) (p₂ : St M₂ ⟶ St B₂)
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St B₂)
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (e₂ : π₂ ≫ p₂ ≅ ρ₂ ≫ q₂)
    (τ : St M₂ ⟶ St M₁) (i : St B₂ ⟶ St B₁) (iC : St C₂ ⟶ St C₁) (θ : St U₂ ⟶ St U₁)
    (c : τ ≫ p₁ ≅ p₂ ≫ i) (eC : iC ≫ q₁ ≅ q₂ ≫ i)
    (cell : θ ≫ π₁ ≅ π₂ ≫ τ) (eρ : θ ≫ ρ₁ ≅ ρ₂ ≫ iC)
    (hpt : ∀ T x,
      (p₁.app T).toFunctor.map ((cell.hom.as.app T).toNatTrans.app x) ≫
          (c.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫
          (i.app T).toFunctor.map ((e₂.hom.as.app T).toNatTrans.app x) =
        (e₁.hom.as.app T).toNatTrans.app ((θ.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ.hom.as.app T).toNatTrans.app x) ≫
          (eC.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂)
    (M : DifferentialStackModules M₁) (M' : DifferentialStackModules M₂)
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj (P₁.cotangentObject hM₁ hB₁) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj (P₂.cotangentObject hM₂ hB₂) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M')⟦(1 : ℤ)⟧)
    (hK : (R₁.cotangentObject hU₁ hC₁).IsLE (-1)) :
    let hL := isLE_of_conormalTruncation e
    let hJ := isLE_of_conormalTruncation e'
    let t := inducedEtaleRingedToposMorphism τ hM₁ hM₂
    let a := inducedEtaleRingedToposMorphism π₂ hM₂ hU₂
    let m := inducedEtaleRingedToposMorphism π₁ hM₁ hU₁
    let s := inducedEtaleRingedToposMorphism θ hU₁ hU₂
    let b := (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ i c P₁ P₂).val
    let d := (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val
    let v := (RelativeDmCotangentDescent hM₂ hU₂ hB₂ hC₂ p₂ ρ₂ π₂ q₂ e₂ P₂ R₂).val
    let w := (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ iC eρ R₁ R₂).val
    let T := modulePullback.{1} _ _ t
    let A := modulePullback.{1} _ _ a
    let L := modulePullback.{1} _ _ m
    let S := modulePullback.{1} _ _ s
    letI := modulePullbackMonoidal _ _ t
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
      (_ : F ≫ inv E ≫ k.hom = L.map y)
      (C : T.obj M ⟶ M')
      (f : 𝟙_ (DifferentialStackModules M₁) ≅ M) (f' : 𝟙_ (DifferentialStackModules M₂) ≅ M')
      (δ : 𝟙_ (DifferentialStackModules M₂) ⟶ 𝟙_ _),
      b ≫ conormalTruncationMap e' =
        (dmStackDerivedPullback τ hM₁ hM₂).map (conormalTruncationMap e) ≫
          ringedToposSinglePullbackComparison t (-1) M ≫ (DerivedCategory.singleFunctor _ (-1)).map C →
      (εIso T).hom ≫ T.map f.hom ≫ C = δ ≫ f'.hom →
        (εIso S).hom ≫ S.map ((εIso L).hom ≫ L.map f.hom ≫ k.inv) ≫
          S.map E ≫ z ≫ inv G ≫ A.map y' =
        ((εIso A).hom ≫ A.map δ ≫ (εIso A).inv) ≫ (εIso A).hom ≫ A.map f'.hom := by
  intro hL hJ t a m s b d v w T A L S H H₁ F G z y y' N E _ _ _ k hk C f f' δ eq hf
  let := modulePullbackMonoidal _ _ t
  let := modulePullbackMonoidal _ _ a
  let := modulePullbackMonoidal _ _ m
  let := modulePullbackMonoidal _ _ s
  let κ := (etaleModuleCompIso τ π₂ hM₁ hM₂ hU₂).symm ≪≫
    (etaleModuleTwoIso cell hM₁ hU₂).symm ≪≫ etaleModuleCompIso π₁ θ hM₁ hU₁ hU₂
  let r := (derivedPullbackTopHomologyIso t _ (-1) hL).inv ≫
    (DerivedCategory.homologyFunctor _ (-1)).map b
  have : IsIso y' := isIso_conormalTruncationClass e' hJ
  refine bigJFixed_frame_square L T S A κ ?_ E F G k y y' hk r C ?_ z ?_ f f' δ hf
  · exact bigJFixed_frame_unit hM₁ hM₂ hU₁ hU₂ τ π₂ π₁ θ cell
  · exact bigJFixed_conormal_change t e e' b C eq
  · exact bigJFixed_homology_cube hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
      p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ i iC θ c eC cell eρ hpt P₁ P₂ R₁ R₂ (-1) hL hJ hK
end HodgeAtoms.Stack
