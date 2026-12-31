module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_section_image
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X

open Functor.Monoidal MonoidalCategory
seal modulePullback inducedEtaleRingedToposMorphism in
theorem bigJFixed_loop_residue {Z W T C : StackInGroupoids.{0}} {B : AlgebraicGeometry.Scheme.{0}}
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) (hT : IsDeligneMumford T)
    (hB : IsAlgebraicStack (schemeStack B)) (hC : IsAlgebraicStack C)
    {p : St Z ⟶ St (schemeStack B)} {q : St W ⟶ St C} {s : St T ⟶ St C}
    (a : St T ⟶ St Z) (v : St T ⟶ St W) (e : v ≫ q ≅ s ≫ 𝟙 _)
    (P : RelativeDmCotangentPresentation p) (J : RelativeDmCotangentPresentation q)
    (R : RelativeDmCotangentPresentation s)
    (hp : (P.cotangentObject hZ hB).IsLE (-1)) (hj : (J.cotangentObject hW hC).IsLE (-1))
    (f : 𝟙_ _ ≅ (DerivedCategory.homologyFunctor _ (-1)).obj (P.cotangentObject hZ hB))
    (θ₁ θ₂ : St W ⟶ St Z) (u₁ u₂ : St C ⟶ St (schemeStack B))
    (d₁ : θ₁ ≫ p ≅ q ≫ u₁) (d₂ : θ₂ ≫ p ≅ q ≫ u₂)
    (c₁ : a ≫ p ≅ s ≫ u₁) (c₂ : a ≫ p ≅ s ≫ u₂)
    (r₁ : v ≫ θ₁ ≅ a) (r₂ : v ≫ θ₂ ≅ a)
    (δ : 𝟙_ (DifferentialStackModules W) ⟶ 𝟙_ _) :
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules T) (-1)
    let V := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism v hW hT)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism v hW hT)
    let M₁ := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism θ₁ hZ hW)
    let M₂ := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism θ₂ hZ hW)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ₁ hZ hW)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ₂ hZ hW)
    let z₁ := (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism θ₁ hZ hW) _ (-1) hp).inv ≫
      (DerivedCategory.homologyFunctor _ (-1)).map
        (RelativeDmCotangentDescent hZ hW hB hC _ _ θ₁ u₁ d₁ P J).val
    let z₂ := (derivedPullbackTopHomologyIso (inducedEtaleRingedToposMorphism θ₂ hZ hW) _ (-1) hp).inv ≫
      (DerivedCategory.homologyFunctor _ (-1)).map
        (RelativeDmCotangentDescent hZ hW hB hC _ _ θ₂ u₂ d₂ P J).val
    (εIso M₂).hom ≫ M₂.map f.hom ≫ z₂ = δ ≫ (εIso M₁).hom ≫ M₁.map f.hom ≫ z₁ →
    ∃ F : 𝟙_ _ ≅ H.obj ((dmStackDerivedPullback a hZ hT).obj (P.cotangentObject hZ hB)),
      F.hom ≫ H.map (RelativeDmCotangentDescent hZ hT hB hC _ _ a u₂ c₂ P R).val =
        ((εIso V).hom ≫ V.map δ ≫ (εIso V).inv) ≫
          F.hom ≫ H.map (RelativeDmCotangentDescent hZ hT hB hC _ _ a u₁ c₁ P R).val := by
  intro H V M₁ M₂ z₁ z₂ hd
  obtain ⟨F,hF⟩ := bigJFixed_loop_section_image hZ hW hT hB hC a v e P J R hp hj f
  refine ⟨F,?_⟩
  have h₁ := hF θ₁ u₁ d₁ c₁ r₁
  have h₂ := hF θ₂ u₂ d₂ c₂ r₂
  dsimp only at h₁ h₂
  rw [h₂,h₁]
  erw [hd,V.map_comp δ]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc]

end HodgeAtoms
