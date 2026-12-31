module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_transport_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_face
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
theorem bigJFixed_loop_apply {N S Q Z Y T R : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hQ : IsDeligneMumford Q) (hZ : IsDeligneMumford Z)
    (hT : IsDeligneMumford T) (hS : IsAlgebraicStack S) (hY : IsAlgebraicStack Y)
    (hR : IsAlgebraicStack R)
    {v : St N ⟶ St S} {p : St Q ⟶ St S} {w : St Z ⟶ St Y} {s : St T ⟶ St R}
    {n : St Z ⟶ St N} {b : St Y ⟶ St S} {r : St Q ⟶ St N} {t : St T ⟶ St Q}
    {j : St T ⟶ St Z} {φ₁ φ₂ : St R ⟶ St Y}
    (ρ : r ≫ v ≅ p ≫ 𝟙 _) (e : n ≫ v ≅ w ≫ b) (ν : t ≫ r ≅ j ≫ n)
    (c₁ : j ≫ w ≅ s ≫ φ₁) (c₂ : j ≫ w ≅ s ≫ φ₂)
    (E : RelativeDmCotangentPresentation v) (B : RelativeDmCotangentPresentation p)
    (P : RelativeDmCotangentPresentation w) (J : RelativeDmCotangentPresentation s)
    {K : DerivedCategory (DifferentialStackModules Q)} (k k' : K ⟶ B.cotangentObject hQ hS)
    (hr : ∃ a, k = a ≫ (RelativeDmCotangentDescent hN hQ hS hS v p r (𝟙 _) ρ E B).val)
    (δ : 𝟙_ (DifferentialStackModules T) ⟶ 𝟙_ _) :
    let L := dmStackDerivedPullback t hQ hT
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules T) (-1)
    let u := (RelativeDmCotangentDescent hQ hT hS hR p s t (φ₁ ≫ b) (bigJFixed_loop_leg ρ e ν c₁) B J).val
    let a := (RelativeDmCotangentDescent hQ hT hS hR p s t (φ₂ ≫ b) (bigJFixed_loop_leg ρ e ν c₂) B J).val
    Mono (H.map u) → L.map k' ≫ u = L.map k ≫ a →
    ∀ F : 𝟙_ _ ≅ H.obj ((dmStackDerivedPullback j hZ hT).obj (P.cotangentObject hZ hY)),
      F.hom ≫ H.map (RelativeDmCotangentDescent hZ hT hY hR w s j φ₂ c₂ P J).val =
        δ ≫ F.hom ≫ H.map (RelativeDmCotangentDescent hZ hT hY hR w s j φ₁ c₁ P J).val →
      H.map (L.map k') = H.map (derivedUnitAction (Z := T) δ (L.obj K) ≫ L.map k) := by
  intro L H u a hu ha F hF
  have h₁ := bigJFixed_loop_face hN hQ hZ hT hS hY hR ρ e ν c₁ E B P J
  have h₂ := bigJFixed_loop_face hN hQ hZ hT hS hY hR ρ e ν c₂ E B P J
  rw [← Category.assoc ((dmEtaleDerivedTwoMorphism hN hT ν).hom.app _),
    ← Category.assoc (_ ≫ _)] at h₁ h₂
  refine bigJFixed_loop_transport_scalar _ _ _ ((dmDerivedPullbackCompIso r t hN hQ hT).app _)
    _ _ _ _ _ δ ?_ ha h₁ h₂ hu F hF
  obtain ⟨r,hr⟩ := hr
  exact ⟨L.map r, by rw [hr,L.map_comp]⟩
end HodgeAtoms.Stack
