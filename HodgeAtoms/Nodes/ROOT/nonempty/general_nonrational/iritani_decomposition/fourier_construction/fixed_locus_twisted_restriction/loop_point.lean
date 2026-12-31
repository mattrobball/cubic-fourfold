module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_apply
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_intertwine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_detect
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
theorem bigJFixed_loop_point {N S Q Z Y T R C : StackInGroupoids.{0}}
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
    (hC : IsAlgebraicStack C) {q : St Q ⟶ St C} {g : St S ⟶ St C}
    (η : q ≅ q) (d : q ≅ p ≫ g) (β : (φ₁ ≫ b) ≫ g ≅ (φ₂ ≫ b) ≫ g)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hb : IsRepresentableWith (HoldsViaSome @Smooth) (φ₁ ≫ b))
    (G : RelativeDmCotangentPresentation q)
    {K : DerivedCategory (DifferentialStackModules Q)} (k : K ⟶ G.cotangentObject hQ hC)
    (σ : K ⟶ K) (δ : 𝟙_ (DifferentialStackModules T) ⟶ 𝟙_ _) :
    let L := dmStackDerivedPullback t hQ hT
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules T) (-1)
    let a := bigJFixed_loop_map hQ hC hC (𝟙 _) ((Bicategory.leftUnitor q) ≪≫ η ≪≫ (Bicategory.rightUnitor q).symm) G G
    let f := bigJFixed_loop_map hQ hC hS g ((Bicategory.leftUnitor q) ≪≫ d) G B
    let d₁ := whiskerLeftIso t d ≪≫ (α_ t p g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg ρ e ν c₁) g ≪≫ α_ s (φ₁ ≫ b) g
    let d₂ := whiskerLeftIso t d ≪≫ (α_ t p g).symm ≪≫
      whiskerRightIso (bigJFixed_loop_leg ρ e ν c₂) g ≪≫ α_ s (φ₂ ≫ b) g
    (∃ x, k ≫ f = x ≫ (RelativeDmCotangentDescent hN hQ hS hS v p r (𝟙 _) ρ E B).val) →
    whiskerLeftIso t η ≪≫ d₁ ≪≫ whiskerLeftIso s β = d₂ →
    L.map σ = derivedUnitAction (Z := T) δ (L.obj K) →
    ∀ F : 𝟙_ _ ≅ H.obj ((dmStackDerivedPullback j hZ hT).obj (P.cotangentObject hZ hY)),
      F.hom ≫ H.map (RelativeDmCotangentDescent hZ hT hY hR w s j φ₂ c₂ P J).val =
        δ ≫ F.hom ≫ H.map (RelativeDmCotangentDescent hZ hT hY hR w s j φ₁ c₁ P J).val →
      H.map (L.map (k ≫ a ≫ f)) = H.map (L.map (σ ≫ k ≫ f)) := by
  intro L H a f d₁ d₂ hr hd hσ F hF
  have hu := bigJFixed_loop_detect hQ hT hS hR t ht p s _ hb (bigJFixed_loop_leg ρ e ν c₁) B J
  have ha := bigJFixed_loop_intertwine hQ hT hC hS hR η d (bigJFixed_loop_leg ρ e ν c₁)
    (bigJFixed_loop_leg ρ e ν c₂) β G B J hd
  rw [L.map_comp σ,hσ]
  refine bigJFixed_loop_apply hN hQ hZ hT hS hY hR ρ e ν c₁ c₂ E B P J
    (k ≫ f) (k ≫ a ≫ f) hr δ hu ?_ F hF
  rw [L.map_comp k,L.map_comp k,L.map_comp a,Category.assoc,Category.assoc,Category.assoc]
  exact congrArg (fun x => L.map k ≫ x) ha
end HodgeAtoms.Stack
