module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A loop on the source commutes with a change of base followed by the trivial change. -/
theorem bigJFixed_loop_overlap_unit {A : Type*} [Bicategory A] {Q C S : A}
    {P : Q ⟶ C} {R : Q ⟶ S} {h : S ⟶ C} (θ : P ≅ P) (F : P ≅ R ≫ h) :
    (λ_ P ≪≫ θ ≪≫ F) ≪≫
        whiskerRightIso ((λ_ R).symm ≪≫ (λ_ R ≪≫ (ρ_ R).symm)) h ≪≫ α_ R (𝟙 S) h =
      (λ_ P ≪≫ θ ≪≫ (ρ_ P).symm) ≪≫
        whiskerRightIso ((λ_ P).symm ≪≫ (λ_ P ≪≫ F)) (𝟙 C) ≪≫ α_ R h (𝟙 C) ≪≫
        whiskerLeftIso R (ρ_ h ≪≫ (λ_ h).symm) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

/-- The two changes of base to the double chart differ by the given loop. -/
theorem bigJFixed_loop_overlap_cell {A : Type*} [Bicategory A] {Q X D C S X₂ S₂ : A}
    {p : X ⟶ D} {γ : D ⟶ C} {w : X ⟶ S} {h : S ⟶ C} (e : p ≫ γ ≅ w ≫ h)
    {q : Q ⟶ D} {z : Q ⟶ X} (c : z ≫ p ≅ q) (η : q ≅ q)
    {l r : X₂ ⟶ X} {u v : S₂ ⟶ S} (κ : l ≫ p ≅ r ≫ p) (μ : u ≫ h ≅ v ≫ h)
    {t : Q ⟶ X₂} (a : t ≫ l ≅ z) (b : t ≫ r ≅ z)
    (H1 : whiskerRightIso a.symm p ≪≫ α_ t l p ≪≫ whiskerLeftIso t κ ≪≫ (α_ t r p).symm ≪≫
      whiskerRightIso b p = c ≪≫ η ≪≫ c.symm)
    {w₂ : X₂ ⟶ S₂} (a' : l ≫ w ≅ w₂ ≫ u) (b' : r ≫ w ≅ w₂ ≫ v)
    (H2 : whiskerRightIso a' h ≪≫ α_ w₂ u h ≪≫ whiskerLeftIso w₂ μ ≪≫ (α_ w₂ v h).symm ≪≫
      whiskerRightIso b'.symm h =
      α_ l w h ≪≫ whiskerLeftIso l e.symm ≪≫ (α_ l p γ).symm ≪≫ whiskerRightIso κ γ ≪≫
        α_ r p γ ≪≫ whiskerLeftIso r e ≪≫ (α_ r w h).symm) :
    (λ_ (q ≫ γ) ≪≫ whiskerRightIso η γ ≪≫ whiskerRightIso c.symm γ ≪≫ α_ z p γ ≪≫
        whiskerLeftIso z e ≪≫ (α_ z w h).symm) ≪≫
      whiskerRightIso ((λ_ (z ≫ w)).symm ≪≫ (λ_ (z ≫ w) ≪≫ whiskerRightIso b.symm w ≪≫
        α_ t r w ≪≫ whiskerLeftIso t b' ≪≫ (α_ t w₂ v).symm)) h ≪≫ α_ (t ≫ w₂) v h =
    (λ_ (q ≫ γ) ≪≫ whiskerRightIso c.symm γ ≪≫ α_ z p γ ≪≫
        whiskerLeftIso z e ≪≫ (α_ z w h).symm) ≪≫
      whiskerRightIso ((λ_ (z ≫ w)).symm ≪≫ (λ_ (z ≫ w) ≪≫ whiskerRightIso a.symm w ≪≫
        α_ t l w ≪≫ whiskerLeftIso t a' ≪≫ (α_ t w₂ u).symm)) h ≪≫ α_ (t ≫ w₂) u h ≪≫
      whiskerLeftIso (t ≫ w₂) μ := by
  have h1 : a.inv ▷ p ≫ (α_ t l p).hom ≫ t ◁ κ.hom =
      c.hom ≫ η.hom ≫ c.inv ≫ b.inv ▷ p ≫ (α_ t r p).hom := by
    have hh := congrArg Iso.hom H1
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hh
    calc a.inv ▷ p ≫ (α_ t l p).hom ≫ t ◁ κ.hom
        = (a.inv ▷ p ≫ (α_ t l p).hom ≫ t ◁ κ.hom ≫ (α_ t r p).inv ≫ b.hom ▷ p) ≫
            b.inv ▷ p ≫ (α_ t r p).hom := by
          simp only [Category.assoc, Category.comp_id, Iso.inv_hom_id,
            hom_inv_whiskerRight_assoc]
      _ = _ := by rw [hh]; simp only [Category.assoc]
  have h2 : l ◁ e.hom ≫ (α_ l w h).inv ≫ a'.hom ▷ h ≫ (α_ w₂ u h).hom ≫ w₂ ◁ μ.hom =
      (α_ l p γ).inv ≫ κ.hom ▷ γ ≫ (α_ r p γ).hom ≫ r ◁ e.hom ≫ (α_ r w h).inv ≫
        b'.hom ▷ h ≫ (α_ w₂ v h).hom := by
    have hh := congrArg Iso.hom H2
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at hh
    calc l ◁ e.hom ≫ (α_ l w h).inv ≫ a'.hom ▷ h ≫ (α_ w₂ u h).hom ≫ w₂ ◁ μ.hom
        = l ◁ e.hom ≫ (α_ l w h).inv ≫ (a'.hom ▷ h ≫ (α_ w₂ u h).hom ≫ w₂ ◁ μ.hom ≫
            (α_ w₂ v h).inv ≫ b'.inv ▷ h) ≫ b'.hom ▷ h ≫ (α_ w₂ v h).hom := by
          simp only [Category.assoc, Category.comp_id, Iso.inv_hom_id,
            inv_hom_whiskerRight_assoc]
      _ = l ◁ e.hom ≫ (α_ l w h).inv ≫ ((α_ l w h).hom ≫ l ◁ e.inv ≫ (α_ l p γ).inv ≫
            κ.hom ▷ γ ≫ (α_ r p γ).hom ≫ r ◁ e.hom ≫ (α_ r w h).inv) ≫
            b'.hom ▷ h ≫ (α_ w₂ v h).hom := by rw [hh]
      _ = _ := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_hom_inv_assoc]
  have key : z ◁ e.hom ≫ (α_ z w h).inv ≫ a.inv ▷ w ▷ h ≫ (α_ t l w).hom ▷ h ≫
        (t ◁ a'.hom) ▷ h ≫ (α_ t w₂ u).inv ▷ h ≫ (α_ (t ≫ w₂) u h).hom ≫ (t ≫ w₂) ◁ μ.hom =
      (α_ z p γ).inv ≫ c.hom ▷ γ ≫ η.hom ▷ γ ≫ c.inv ▷ γ ≫ (α_ z p γ).hom ≫ z ◁ e.hom ≫
        (α_ z w h).inv ≫ b.inv ▷ w ▷ h ≫ (α_ t r w).hom ▷ h ≫ (t ◁ b'.hom) ▷ h ≫
        (α_ t w₂ v).inv ▷ h ≫ (α_ (t ≫ w₂) v h).hom := by
    calc z ◁ e.hom ≫ (α_ z w h).inv ≫ a.inv ▷ w ▷ h ≫ (α_ t l w).hom ▷ h ≫
          (t ◁ a'.hom) ▷ h ≫ (α_ t w₂ u).inv ▷ h ≫ (α_ (t ≫ w₂) u h).hom ≫ (t ≫ w₂) ◁ μ.hom
        = (z ◁ e.hom ≫ a.inv ▷ (w ≫ h)) ≫ (α_ t l (w ≫ h)).hom ≫
            t ◁ ((α_ l w h).inv ≫ a'.hom ▷ h ≫ (α_ w₂ u h).hom ≫ w₂ ◁ μ.hom) ≫
            (α_ t w₂ (v ≫ h)).inv := by bicategory
      _ = (a.inv ▷ (p ≫ γ) ≫ (t ≫ l) ◁ e.hom) ≫ (α_ t l (w ≫ h)).hom ≫
            t ◁ ((α_ l w h).inv ≫ a'.hom ▷ h ≫ (α_ w₂ u h).hom ≫ w₂ ◁ μ.hom) ≫
            (α_ t w₂ (v ≫ h)).inv := by rw [whisker_exchange a.inv e.hom]
      _ = a.inv ▷ (p ≫ γ) ≫ (α_ t l (p ≫ γ)).hom ≫
            t ◁ (l ◁ e.hom ≫ (α_ l w h).inv ≫ a'.hom ▷ h ≫ (α_ w₂ u h).hom ≫ w₂ ◁ μ.hom) ≫
            (α_ t w₂ (v ≫ h)).inv := by bicategory
      _ = a.inv ▷ (p ≫ γ) ≫ (α_ t l (p ≫ γ)).hom ≫
            t ◁ ((α_ l p γ).inv ≫ κ.hom ▷ γ ≫ (α_ r p γ).hom ≫ r ◁ e.hom ≫ (α_ r w h).inv ≫
              b'.hom ▷ h ≫ (α_ w₂ v h).hom) ≫
            (α_ t w₂ (v ≫ h)).inv := by rw [h2]
      _ = (α_ z p γ).inv ≫ (a.inv ▷ p ≫ (α_ t l p).hom ≫ t ◁ κ.hom) ▷ γ ≫
            (α_ t (r ≫ p) γ).hom ≫
            t ◁ ((α_ r p γ).hom ≫ r ◁ e.hom ≫ (α_ r w h).inv ≫
              b'.hom ▷ h ≫ (α_ w₂ v h).hom) ≫
            (α_ t w₂ (v ≫ h)).inv := by bicategory
      _ = (α_ z p γ).inv ≫ (c.hom ≫ η.hom ≫ c.inv ≫ b.inv ▷ p ≫ (α_ t r p).hom) ▷ γ ≫
            (α_ t (r ≫ p) γ).hom ≫
            t ◁ ((α_ r p γ).hom ≫ r ◁ e.hom ≫ (α_ r w h).inv ≫
              b'.hom ▷ h ≫ (α_ w₂ v h).hom) ≫
            (α_ t w₂ (v ≫ h)).inv := by rw [h1]
      _ = (α_ z p γ).inv ≫ c.hom ▷ γ ≫ η.hom ▷ γ ≫ c.inv ▷ γ ≫ (α_ z p γ).hom ≫
            (b.inv ▷ (p ≫ γ) ≫ (t ≫ r) ◁ e.hom) ≫ (α_ t r (w ≫ h)).hom ≫
            t ◁ ((α_ r w h).inv ≫ b'.hom ▷ h ≫ (α_ w₂ v h).hom) ≫
            (α_ t w₂ (v ≫ h)).inv := by bicategory
      _ = (α_ z p γ).inv ≫ c.hom ▷ γ ≫ η.hom ▷ γ ≫ c.inv ▷ γ ≫ (α_ z p γ).hom ≫
            (z ◁ e.hom ≫ b.inv ▷ (w ≫ h)) ≫ (α_ t r (w ≫ h)).hom ≫
            t ◁ ((α_ r w h).inv ≫ b'.hom ▷ h ≫ (α_ w₂ v h).hom) ≫
            (α_ t w₂ (v ≫ h)).inv := by rw [← whisker_exchange b.inv e.hom]
      _ = _ := by bicategory
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  symm
  calc _ = (λ_ (q ≫ γ)).hom ≫ c.inv ▷ γ ≫ (α_ z p γ).hom ≫
          (z ◁ e.hom ≫ (α_ z w h).inv ≫ a.inv ▷ w ▷ h ≫ (α_ t l w).hom ▷ h ≫
            (t ◁ a'.hom) ▷ h ≫ (α_ t w₂ u).inv ▷ h ≫ (α_ (t ≫ w₂) u h).hom ≫
            (t ≫ w₂) ◁ μ.hom) := by bicategory
    _ = (λ_ (q ≫ γ)).hom ≫ c.inv ▷ γ ≫ (α_ z p γ).hom ≫
          ((α_ z p γ).inv ≫ c.hom ▷ γ ≫ η.hom ▷ γ ≫ c.inv ▷ γ ≫ (α_ z p γ).hom ≫ z ◁ e.hom ≫
            (α_ z w h).inv ≫ b.inv ▷ w ▷ h ≫ (α_ t r w).hom ▷ h ≫ (t ◁ b'.hom) ▷ h ≫
            (α_ t w₂ v).inv ▷ h ≫ (α_ (t ≫ w₂) v h).hom) := by rw [key]
    _ = (λ_ (q ≫ γ)).hom ≫ η.hom ▷ γ ≫ c.inv ▷ γ ≫ (α_ z p γ).hom ≫ z ◁ e.hom ≫
          (α_ z w h).inv ≫ b.inv ▷ w ▷ h ≫ (α_ t r w).hom ▷ h ≫ (t ◁ b'.hom) ▷ h ≫
          (α_ t w₂ v).inv ▷ h ≫ (α_ (t ≫ w₂) v h).hom := by
        simp only [Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc]
    _ = _ := by bicategory

/-- The comparison over the identity with the unit cell is the identity. -/
theorem bigJFixed_loop_identity {X C : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) {p : St X ⟶ St C}
    (G : RelativeDmCotangentPresentation p) :
    bigJFixed_loop_map hX hC hC (𝟙 _) (λ_ p ≪≫ (ρ_ p).symm) G G = 𝟙 _ := by
  have h := (relativeDmCotangent_pasting hX hX hX hC hC hC (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
    (λ_ p ≪≫ (ρ_ p).symm) (λ_ p ≪≫ (ρ_ p).symm) G G G).1
  rw [bigJFixed_loop_map_eq]
  exact (congrArg (fun m => (dmDerivedPullbackIdentityIso X hX).inv.app
      (G.cotangentObject hX hC) ≫ m) h).trans
    ((dmDerivedPullbackIdentityIso X hX).inv_hom_id_app (G.cotangentObject hX hC))

/-- On the double chart, the loop followed by the second change of base is the first
change of base. -/
theorem bigJFixed_loop_overlap {Q X D C S X₂ S₂ : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hC : IsAlgebraicStack C) (hS : IsAlgebraicStack S)
    (hS₂ : IsAlgebraicStack S₂)
    {p : St X ⟶ St D} {γ : St D ⟶ St C} {w : St X ⟶ St S} {h : St S ⟶ St C}
    (e : p ≫ γ ≅ w ≫ h)
    {q : St Q ⟶ St D} {z : St Q ⟶ St X} (c : z ≫ p ≅ q) (η : q ≅ q)
    {l r : St X₂ ⟶ St X} {u v : St S₂ ⟶ St S} (κ : l ≫ p ≅ r ≫ p) (μ : u ≫ h ≅ v ≫ h)
    {t : St Q ⟶ St X₂} (a : t ≫ l ≅ z) (b : t ≫ r ≅ z)
    (H1 : whiskerRightIso a.symm p ≪≫ α_ t l p ≪≫ whiskerLeftIso t κ ≪≫ (α_ t r p).symm ≪≫
      whiskerRightIso b p = c ≪≫ η ≪≫ c.symm)
    {w₂ : St X₂ ⟶ St S₂} (a' : l ≫ w ≅ w₂ ≫ u) (b' : r ≫ w ≅ w₂ ≫ v)
    (H2 : whiskerRightIso a' h ≪≫ α_ w₂ u h ≪≫ whiskerLeftIso w₂ μ ≪≫ (α_ w₂ v h).symm ≪≫
      whiskerRightIso b'.symm h =
      α_ l w h ≪≫ whiskerLeftIso l e.symm ≪≫ (α_ l p γ).symm ≪≫ whiskerRightIso κ γ ≪≫
        α_ r p γ ≪≫ whiskerLeftIso r e ≪≫ (α_ r w h).symm)
    (G : RelativeDmCotangentPresentation (q ≫ γ))
    (B : RelativeDmCotangentPresentation (z ≫ w))
    (B₂ : RelativeDmCotangentPresentation (t ≫ w₂)) :
    bigJFixed_loop_map hQ hC hC (𝟙 _)
        (λ_ (q ≫ γ) ≪≫ whiskerRightIso η γ ≪≫ (ρ_ (q ≫ γ)).symm) G G ≫
      bigJFixed_loop_map hQ hC hS h
        (λ_ (q ≫ γ) ≪≫ whiskerRightIso c.symm γ ≪≫ α_ z p γ ≪≫
          whiskerLeftIso z e ≪≫ (α_ z w h).symm) G B ≫
      bigJFixed_loop_map hQ hS hS₂ v
        (λ_ (z ≫ w) ≪≫ whiskerRightIso b.symm w ≪≫ α_ t r w ≪≫
          whiskerLeftIso t b' ≪≫ (α_ t w₂ v).symm) B B₂ =
    bigJFixed_loop_map hQ hC hS h
        (λ_ (q ≫ γ) ≪≫ whiskerRightIso c.symm γ ≪≫ α_ z p γ ≪≫
          whiskerLeftIso z e ≪≫ (α_ z w h).symm) G B ≫
      bigJFixed_loop_map hQ hS hS₂ u
        (λ_ (z ≫ w) ≪≫ whiskerRightIso a.symm w ≪≫ α_ t l w ≪≫
          whiskerLeftIso t a' ≪≫ (α_ t w₂ u).symm) B B₂ := by
  have h1 := bigJFixed_loop_square hQ hC hC hS hS _ _ _ _ _
    (bigJFixed_loop_overlap_unit (whiskerRightIso η γ)
      (whiskerRightIso c.symm γ ≪≫ α_ z p γ ≪≫ whiskerLeftIso z e ≪≫ (α_ z w h).symm))
    G G B B
  have h2 := bigJFixed_loop_square hQ hC hS hS hS₂ _ _ _ _ _
    (bigJFixed_loop_overlap_cell e c η κ μ a b H1 a' b' H2) G B B B₂
  rw [bigJFixed_loop_identity, Category.comp_id] at h1
  rw [← Category.assoc, h1]
  exact h2.symm

end HodgeAtoms.Stack
