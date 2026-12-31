module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X S X' S' : StackInGroupoids.{u}}
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
variable (e : g ≫ f ≅ f' ≫ h)
variable (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
variable (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
variable (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
  (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
  (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]

set_option quotPrecheck false in
local notation "IdCell" => (Bicategory.leftUnitor (a := X'.toSchPseudofunctor)
  (b := S'.toSchPseudofunctor) f').trans (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').symm

/-- For every presentation `B` refining `A` and `A'` over the square, the descended
comparison, transported back along the identity-square refinement and then mapped
through `Q`, equals the polynomial cotangent map of `P`. -/
@[blueprint "relative_dm_cotangent_descent_refinement"]
theorem relativeDmCotangentDescent_refinement :
    ∀ (B : RelativeDmCotangentPresentation f')
      (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S') A B g h e)
      (Q : RelativeDmCotangentPresentationMap (X := X') (S := S') (X' := X') (S' := S') A' B
        (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) IdCell),
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val ≫
        (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
          Q.cotangentMap hX' hX' hS' hS' = P.cotangentMap hX hX' hS hS' := by
  intro B P Q
  have hLeftCompat :
      ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑] {X₀ S₀ X₁ S₁ : 𝓑}
        {f₀ : X₀ ⟶ S₀} {f₁ : X₁ ⟶ S₁} (g₀ : X₁ ⟶ X₀) (h₀ : S₁ ⟶ S₀)
        (e₀ : g₀ ≫ f₀ ≅ f₁ ≫ h₀),
        Bicategory.whiskerRightIso (Bicategory.leftUnitor g₀) f₀ ≪≫ e₀ =
          ((Bicategory.associator (𝟙 X₁) g₀ f₀).trans
            ((Bicategory.whiskerLeftIso (𝟙 X₁) e₀).trans
              ((Bicategory.associator (𝟙 X₁) f₁ h₀).symm.trans
                ((Bicategory.whiskerRightIso
                  ((Bicategory.leftUnitor f₁).trans (Bicategory.rightUnitor f₁).symm) h₀).trans
                  (Bicategory.associator f₁ (𝟙 S₁) h₀))))) ≪≫
            Bicategory.whiskerLeftIso f₁ (Bicategory.leftUnitor h₀) := by
    intro 𝓑 _ X₀ S₀ X₁ S₁ f₀ f₁ g₀ h₀ e₀
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
    have htri : (ρ_ f₁).inv ▷ h₀ ≫ (α_ f₁ (𝟙 S₁) h₀).hom ≫ f₁ ◁ (λ_ h₀).hom = 𝟙 _ := by
      rw [Bicategory.triangle, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
        Bicategory.id_whiskerRight]
    rw [htri, Category.comp_id, ← Bicategory.leftUnitor_comp f₁ h₀,
      Bicategory.leftUnitor_naturality, Bicategory.leftUnitor_comp g₀ f₀,
      Category.assoc, Iso.hom_inv_id_assoc]
  let H := relativeDmCotangentCommonRefinement A A' g h e
  let B₀ := H.choose
  let P₀ := H.choose_spec.1.some
  let Q₀ := H.choose_spec.2.choose
  letI : AlgebraicGeometry.Flat Q₀.baseMap := H.choose_spec.2.choose_spec.1
  let rQ₀ := (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
    Q₀.cotangentMap hX' hX' hS' hS'
  let rQ₁ := (dmDerivedPullbackIdentityIso X' hX').inv.app (A'.cotangentObject hX' hS') ≫
    Q.cotangentMap hX' hX' hS' hS'
  have hBase : (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
      hX hX' hS hS' f f' g h e A A').val ≫ rQ₀ =
      P₀.cotangentMap hX hX' hS hS' := by
    dsimp only [RelativeDmCotangentDescent, rQ₀, Q₀, P₀, B₀, H]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let idCell₁ :=
    (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').trans
      (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor) f').symm
  obtain ⟨B₂, ⟨R₀⟩, R₁, hR₁Flat, hR₁Etale⟩ :=
    relativeDmCotangentCommonRefinement B₀ B (𝟙 X'.toSchPseudofunctor)
      (𝟙 S'.toSchPseudofunctor) idCell₁
  letI : AlgebraicGeometry.Flat R₁.baseMap := hR₁Flat
  have : IsIso (R₁.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso R₁ hR₁Etale hX' hS'
  let rR₀ := (dmDerivedPullbackIdentityIso X' hX').inv.app (B₀.cotangentObject hX' hS') ≫
    R₀.cotangentMap hX' hX' hS' hS'
  let rR₁ := (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS') ≫
    R₁.cotangentMap hX' hX' hS' hS'
  have : IsIso rR₁ := by dsimp only [rR₁]; infer_instance
  have hPeq : P₀.cotangentMap hX hX' hS hS' ≫ rR₀ =
      P.cotangentMap hX hX' hS hS' ≫ rR₁ := by
    have h0 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
      (X := X) (S := S) (X' := X') (S' := S') hX hX' hS hS' (e := e)).1
      P₀ R₀ (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g h e)
    have h1 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
      (X := X) (S := S) (X' := X') (S' := S') hX hX' hS hS' (e := e)).1
      P R₁ (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g h e)
    have hu := RelativeDmCotangentPresentationMap.cotangentMap_unique hX hX' hS hS'
      ((R₀.comp P₀).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g h e))
      ((R₁.comp P).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
        e (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g h e))
    simpa only [rR₀, rR₁, Category.assoc] using h0.symm.trans (hu.trans h1)
  have hQeq : rQ₀ ≫ rR₀ = rQ₁ ≫ rR₁ := by
    have h0 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
      (X := X') (S := S') (X' := X') (S' := S') hX' hX' hS' hS' (e := idCell₁)).1
      Q₀ R₀ (hLeftCompat (𝓑 := SchPseudofunctor.{u})
        (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) idCell₁)
    have h1 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
      (X := X') (S := S') (X' := X') (S' := S') hX' hX' hS' hS' (e := idCell₁)).1
      Q R₁ (hLeftCompat (𝓑 := SchPseudofunctor.{u})
        (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) idCell₁)
    have hu := RelativeDmCotangentPresentationMap.cotangentMap_unique hX' hX' hS' hS'
      ((R₀.comp Q₀).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X'.toSchPseudofunctor)
          (𝟙 X'.toSchPseudofunctor))
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S'.toSchPseudofunctor)
          (𝟙 S'.toSchPseudofunctor))
        idCell₁ (hLeftCompat (𝓑 := SchPseudofunctor.{u})
          (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) idCell₁))
      ((R₁.comp Q).transport
        (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X'.toSchPseudofunctor)
          (𝟙 X'.toSchPseudofunctor))
        (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S'.toSchPseudofunctor)
          (𝟙 S'.toSchPseudofunctor))
        idCell₁ (hLeftCompat (𝓑 := SchPseudofunctor.{u})
          (𝟙 X'.toSchPseudofunctor) (𝟙 S'.toSchPseudofunctor) idCell₁))
    have hQ01 : Q₀.cotangentMap hX' hX' hS' hS' ≫ rR₀ =
        Q.cotangentMap hX' hX' hS' hS' ≫ rR₁ := by
      simpa only [rR₀, rR₁, Category.assoc] using h0.symm.trans (hu.trans h1)
    dsimp only [rQ₀, rQ₁]
    rw [Category.assoc, Category.assoc, hQ01]
  apply (cancel_mono rR₁).mp
  calc
    ((RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
        hX hX' hS hS' f f' g h e A A').val ≫ rQ₁) ≫ rR₁
      = (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
          hX hX' hS hS' f f' g h e A A').val ≫ (rQ₁ ≫ rR₁) := Category.assoc _ _ _
    _ = (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
          hX hX' hS hS' f f' g h e A A').val ≫ (rQ₀ ≫ rR₀) := by rw [← hQeq]
    _ = ((RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
          hX hX' hS hS' f f' g h e A A').val ≫ rQ₀) ≫ rR₀ := (Category.assoc _ _ _).symm
    _ = P₀.cotangentMap hX hX' hS hS' ≫ rR₀ := by rw [hBase]
    _ = P.cotangentMap hX hX' hS hS' ≫ rR₁ := hPeq

variable {h' : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
variable {e' : g ≫ f ≅ f' ≫ h'}

/-- Changing the bottom arrow of the square by an isomorphic arrow, compatibly
with the invertible cell, does not change the descended cotangent comparison. -/
theorem relativeDmCotangentDescent_val_congr_bottom {β : h ≅ h'}
    (hcompat : e ≪≫ Bicategory.whiskerLeftIso f' β = e') :
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val =
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h' e' A A').val := by
  obtain ⟨C, ⟨P⟩, Q, hflat, het⟩ := relativeDmCotangentCommonRefinement A A' g h e
  letI : AlgebraicGeometry.Flat Q.baseMap := hflat
  letI : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q het hX' hS'
  have c₀ : Bicategory.whiskerRightIso (Iso.refl g) f ≪≫ e =
      e ≪≫ Bicategory.whiskerLeftIso f' (Iso.refl h) := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id,
      Category.id_comp, Category.comp_id]
  have c₁ : Bicategory.whiskerRightIso (Iso.refl g) f ≪≫ e' =
      e ≪≫ Bicategory.whiskerLeftIso f' β := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.refl_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.id_whiskerRight, Category.id_comp]
    exact (congrArg Iso.hom hcompat).symm
  have href₀ := relativeDmCotangentDescent_refinement (hX := hX) (hX' := hX')
    (hS := hS) (hS' := hS') (g := g) (h := h) (e := e) (A := A) (A' := A')
    C (P.transport (Iso.refl g) (Iso.refl h) e c₀) Q
  have href₁ := relativeDmCotangentDescent_refinement (hX := hX) (hX' := hX')
    (hS := hS) (hS' := hS') (g := g) (h := h') (e := e') (A := A) (A' := A')
    C (P.transport (Iso.refl g) β e' c₁) Q
  have htrans₀ := RelativeDmCotangentPresentationMap.cotangentMap_transport
    hX hX' hS hS' P (Iso.refl g) (Iso.refl h) e c₀
  have htrans₁ := RelativeDmCotangentPresentationMap.cotangentMap_transport
    hX hX' hS hS' P (Iso.refl g) β e' c₁
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X' hX').inv.app
    (A'.cotangentObject hX' hS') ≫ Q.cotangentMap hX' hX' hS' hS')).mp
  exact href₀.trans (htrans₀.trans (htrans₁.symm.trans href₁.symm))

end HodgeAtoms.Stack
