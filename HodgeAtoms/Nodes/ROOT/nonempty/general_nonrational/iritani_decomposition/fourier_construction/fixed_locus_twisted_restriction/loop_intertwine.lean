module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_evaluate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

theorem bigJFixed_loop_intertwine {Q T C S R : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hT : IsDeligneMumford T)
    (hC : IsAlgebraicStack C) (hS : IsAlgebraicStack S) (hR : IsAlgebraicStack R)
    {p : St Q ⟶ St C} {q : St Q ⟶ St S} {s : St T ⟶ St R}
    {h : St S ⟶ St C} {b₁ b₂ : St R ⟶ St S} {t : St T ⟶ St Q}
    (η : p ≅ p) (c : p ≅ q ≫ h)
    (e₁ : t ≫ q ≅ s ≫ b₁) (e₂ : t ≫ q ≅ s ≫ b₂) (β : b₁ ≫ h ≅ b₂ ≫ h)
    (G : RelativeDmCotangentPresentation p) (B : RelativeDmCotangentPresentation q)
    (J : RelativeDmCotangentPresentation s) :
    let d₁ := whiskerLeftIso t c ≪≫ (α_ t q h).symm ≪≫ whiskerRightIso e₁ h ≪≫ α_ s b₁ h
    let d₂ := whiskerLeftIso t c ≪≫ (α_ t q h).symm ≪≫ whiskerRightIso e₂ h ≪≫ α_ s b₂ h
    let L := dmStackDerivedPullback t hQ hT
    let a := bigJFixed_loop_map hQ hC hC (𝟙 _) ((λ_ p) ≪≫ η ≪≫ (ρ_ p).symm) G G
    let f := bigJFixed_loop_map hQ hC hS h ((λ_ p) ≪≫ c) G B
    whiskerLeftIso t η ≪≫ d₁ ≪≫ whiskerLeftIso s β = d₂ →
    L.map a ≫ L.map f ≫ (RelativeDmCotangentDescent hQ hT hS hR q s t b₁ e₁ B J).val =
      L.map f ≫ (RelativeDmCotangentDescent hQ hT hS hR q s t b₂ e₂ B J).val := by
  intro d₁ d₂ L a f he
  unfold L a f
  rw [bigJFixed_loop_evaluate hQ hT hC hS hR c e₁,
    bigJFixed_loop_evaluate hQ hT hC hS hR c e₂,
    bigJFixed_loop_evaluate hQ hT hC hC hR (η ≪≫ (ρ_ p).symm)]
  refine relativeDmCotangentDescent_val_congr_bottom _ _ _ G J hQ hT hC hR
    (β := (ρ_ (b₁ ≫ h)) ≪≫ β) ?_
  change _ = d₂
  rw [← he]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    whiskerLeft_comp, Category.assoc]
  rw [← rightUnitor_comp_assoc, rightUnitor_naturality_assoc, rightUnitor_comp,
    Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc t (ρ_ p).inv,
    Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  simp only [d₁,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
end HodgeAtoms.Stack
