module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Relative cotangent comparison over a change of base with unchanged source. -/
noncomputable def bigJFixed_loop_map {X C D : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St C} {q : St X ⟶ St D} (γ : St D ⟶ St C) (e : 𝟙 _ ≫ p ≅ q ≫ γ)
    (G : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation q) :
    G.cotangentObject hX hC ⟶ R.cotangentObject hX hD :=
  (dmDerivedPullbackIdentityIso X hX).inv.app (G.cotangentObject hX hC) ≫
    (RelativeDmCotangentDescent hX hX hC hD p q (𝟙 _) γ e G R).val

/-- Insert the identity source comparisons into a pasted square. -/
theorem bigJFixed_loop_unit {A : Type*} [Bicategory A] {X C D S T : A}
    {p : X ⟶ C} {q : X ⟶ D} {r : X ⟶ S} {s : X ⟶ T}
    {a : D ⟶ C} {b : T ⟶ D} {c : S ⟶ C} {d : T ⟶ S}
    (e : 𝟙 _ ≫ p ≅ q ≫ a) (f : 𝟙 _ ≫ q ≅ s ≫ b)
    (g : 𝟙 _ ≫ p ≅ r ≫ c) (h : 𝟙 _ ≫ r ≅ s ≫ d)
    (β : b ≫ a ≅ d ≫ c)
    (hc : g ≪≫ whiskerRightIso ((λ_ r).symm ≪≫ h) c ≪≫ (α_ s d c) =
      e ≪≫ whiskerRightIso ((λ_ q).symm ≪≫ f) a ≪≫ (α_ s b a) ≪≫ whiskerLeftIso s β)
    :
    let i := 𝟙 X
    whiskerRightIso (Iso.refl (i ≫ i)) p ≪≫
      ((α_ i i p) ≪≫ whiskerLeftIso i g ≪≫ (α_ i r c).symm ≪≫
        whiskerRightIso h c ≪≫ α_ s d c) =
      ((α_ i i p) ≪≫ whiskerLeftIso i e ≪≫ (α_ i q a).symm ≪≫
        whiskerRightIso f a ≪≫ α_ s b a) ≪≫ whiskerLeftIso s β := by
  intro j
  apply Iso.ext
  have he := congrArg Iso.hom hc
  simp only [j, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc] at he ⊢
  calc
    _ = ((λ_ (𝟙 X)).hom ▷ p) ≫ (g.hom ≫ ((λ_ r).inv ▷ c) ≫ h.hom ▷ c ≫
         (α_ s d c).hom) := by bicategory
    _ = _ := by rw [he]; bicategory

/-- Two paths of base change with compatible cells induce the same map. -/
theorem bigJFixed_loop_square {X C D S T : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack S) (hT : IsAlgebraicStack T)
    {p : St X ⟶ St C} {q : St X ⟶ St D} {r : St X ⟶ St S} {s : St X ⟶ St T}
    {a : St D ⟶ St C} {b : St T ⟶ St D} {c : St S ⟶ St C} {d : St T ⟶ St S}
    (e : 𝟙 _ ≫ p ≅ q ≫ a) (f : 𝟙 _ ≫ q ≅ s ≫ b)
    (g : 𝟙 _ ≫ p ≅ r ≫ c) (h : 𝟙 _ ≫ r ≅ s ≫ d)
    (β : b ≫ a ≅ d ≫ c)
    (hc : g ≪≫ whiskerRightIso ((λ_ r).symm ≪≫ h) c ≪≫ (α_ s d c) =
      e ≪≫ whiskerRightIso ((λ_ q).symm ≪≫ f) a ≪≫ (α_ s b a) ≪≫ whiskerLeftIso s β)
    (P : RelativeDmCotangentPresentation p) (Q : RelativeDmCotangentPresentation q)
    (R : RelativeDmCotangentPresentation r) (U : RelativeDmCotangentPresentation s) :
    bigJFixed_loop_map hX hC hD a e P Q ≫ bigJFixed_loop_map hX hD hT b f Q U =
    bigJFixed_loop_map hX hC hS c g P R ≫ bigJFixed_loop_map hX hS hT d h R U := by
  let j := 𝟙 (St X)
  let i := dmDerivedPullbackIdentityIso X hX
  have ht := relativeDmCotangentDescent_comp_eq_comp hX hX hX hX hC hD hS hT
    (e₁ := e) (e₁' := f) (e₂ := g) (e₂' := h)
    (Iso.refl (j ≫ j)) β (bigJFixed_loop_unit e f g h β hc) P Q R U
  rw [dmEtaleDerivedTwoMorphism_refl_app,Category.id_comp] at ht
  have he := (cancel_epi ((dmDerivedPullbackCompIso j j hX hX hX).hom.app
    (P.cotangentObject hX hC))).mp ht
  unfold bigJFixed_loop_map
  simp only [Category.assoc]
  have h₁ := i.inv.naturality (RelativeDmCotangentDescent hX hX hC hD _ _ (𝟙 _) a e P Q).val
  have h₂ := i.inv.naturality (RelativeDmCotangentDescent hX hX hC hS _ _ (𝟙 _) c g P R).val
  simp only [Functor.id_map] at h₁ h₂
  rw [reassoc_of% h₁,reassoc_of% h₂]
  exact congrArg (fun w => i.inv.app _ ≫ i.inv.app _ ≫ w) he

end HodgeAtoms.Stack
