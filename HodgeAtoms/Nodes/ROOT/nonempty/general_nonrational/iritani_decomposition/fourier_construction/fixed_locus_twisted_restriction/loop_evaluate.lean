module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A normalized base change followed by restriction to a test is the
cotangent map of the composite square. -/
theorem bigJFixed_loop_evaluate {Q T C S R : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hT : IsDeligneMumford T)
    (hC : IsAlgebraicStack C) (hS : IsAlgebraicStack S) (hR : IsAlgebraicStack R)
    {p : St Q ⟶ St C} {q : St Q ⟶ St S} {s : St T ⟶ St R}
    {h : St S ⟶ St C} {b : St R ⟶ St S} {t : St T ⟶ St Q}
    (η : p ≅ q ≫ h) (e : t ≫ q ≅ s ≫ b)
    (G : RelativeDmCotangentPresentation p) (B : RelativeDmCotangentPresentation q)
    (J : RelativeDmCotangentPresentation s) :
    (dmStackDerivedPullback t hQ hT).map (bigJFixed_loop_map hQ hC hS h ((λ_ p) ≪≫ η) G B) ≫
      (RelativeDmCotangentDescent hQ hT hS hR q s t b e B J).val =
    (RelativeDmCotangentDescent hQ hT hC hR p s t (b ≫ h)
      (whiskerLeftIso t η ≪≫ (α_ t q h).symm ≪≫ whiskerRightIso e h ≪≫ α_ s b h) G J).val := by
  let j := 𝟙 (St Q)
  let a := (λ_ p) ≪≫ (ρ_ p).symm
  let d := whiskerLeftIso t η ≪≫ (α_ t q h).symm ≪≫ whiskerRightIso e h ≪≫ α_ s b h
  have he : bigJFixed_loop_map hQ hC hC (𝟙 _) a G G = 𝟙 _ := by
    have hi := (relativeDmCotangent_pasting hQ hQ hQ hC hC hC j (𝟙 _) j (𝟙 _) a a G G G).1
    rw [bigJFixed_loop_map_eq]
    exact (congrArg (fun m => (dmDerivedPullbackIdentityIso Q hQ).inv.app
      (G.cotangentObject hQ hC) ≫ m) hi).trans
      ((dmDerivedPullbackIdentityIso Q hQ).inv_hom_id_app (G.cotangentObject hQ hC))
  have ht := relativeDmCotangentDescent_comp_eq_comp hQ hQ hQ hT hC hS hC hR
    (e₁ := (λ_ p) ≪≫ η) (e₁' := e) (e₂ := a) (e₂' := d)
    (Iso.refl (t ≫ j)) (ρ_ (b ≫ h)).symm (by
      apply Iso.ext
      simp only [a,d,j,Iso.trans_hom,Iso.symm_hom,Iso.refl_hom,whiskerLeftIso_hom,
        whiskerRightIso_hom,comp_whiskerRight,whiskerLeft_comp]
      bicategory) G B G J
  rw [dmEtaleDerivedTwoMorphism_refl_app,Category.id_comp] at ht
  have hh := (cancel_epi ((dmDerivedPullbackCompIso j t hQ hQ hT).hom.app
    (G.cotangentObject hQ hC))).mp ht
  rw [bigJFixed_loop_map_eq,Functor.map_comp,Category.assoc,hh,← Category.assoc,← Functor.map_comp,
    ← bigJFixed_loop_map_eq,he,CategoryTheory.Functor.map_id,Category.id_comp]
end HodgeAtoms.Stack
