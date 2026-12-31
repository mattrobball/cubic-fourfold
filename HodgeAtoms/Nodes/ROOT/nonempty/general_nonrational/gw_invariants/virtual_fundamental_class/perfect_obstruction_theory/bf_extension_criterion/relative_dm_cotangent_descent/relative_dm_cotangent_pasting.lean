module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

local notation "StackIso" Z:max W:max p:max q:max =>
  @Iso (StackInGroupoids.toSchPseudofunctor Z ⟶ StackInGroupoids.toSchPseudofunctor W)
    (Bicategory.homCategory
      (StackInGroupoids.toSchPseudofunctor Z) (StackInGroupoids.toSchPseudofunctor W)) p q

/-- The descended comparisons respect identity squares and pasting, including
when the presentation of the same stack morphism is changed. -/
@[blueprint "relative_dm_cotangent_pasting"]
theorem relativeDmCotangent_pasting
    {X S X' S' X'' S'' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (hX'' : IsDeligneMumford X'')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') (hS'' : IsAlgebraicStack S'')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X''.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g' : X''.toSchPseudofunctor ⟶ X'.toSchPseudofunctor) (h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (e : StackIso X' S (g.vcomp f) (f'.vcomp h))
    (e' : StackIso X'' S' (g'.vcomp f') (f''.vcomp h'))
    (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation f')
    (C : RelativeDmCotangentPresentation f'')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X''))] :
    let i := RelativeDmCotangentDescent (X := X) (S := S) (X' := X) (S' := S)
      hX hX hS hS f f (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm) A A
    let u := RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
      hX hX' hS hS' f f' g h e A B
    let v := RelativeDmCotangentDescent (X := X') (S := S') (X' := X'') (S' := S'')
      hX' hX'' hS' hS'' f' f'' g' h' e' B C
    let cell : StackIso X'' S ((g'.vcomp g).vcomp f) (f''.vcomp (h'.vcomp h)) :=
      let X₀ := X.toSchPseudofunctor
      let X₁ := X'.toSchPseudofunctor
      let X₂ := X''.toSchPseudofunctor
      let S₀ := S.toSchPseudofunctor
      let S₁ := S'.toSchPseudofunctor
      let S₂ := S''.toSchPseudofunctor
      let a := Bicategory.associator (a := X₂) (b := X₁) (c := X₀) (d := S₀) g' g f
      let b := Bicategory.whiskerLeftIso (a := X₂) (b := X₁) (c := S₀) g' e
      let c := Bicategory.associator (a := X₂) (b := X₁) (c := S₁) (d := S₀) g' f' h
      let d := Bicategory.whiskerRightIso (a := X₂) (b := S₁) (c := S₀) e' h
      let q := Bicategory.associator (a := X₂) (b := S₂) (c := S₁) (d := S₀) f'' h' h
      a.trans (b.trans (c.symm.trans (d.trans q)))
    let w := RelativeDmCotangentDescent (X := X) (S := S) (X' := X'') (S' := S'')
      hX hX'' hS hS'' f f'' (g'.vcomp g) (h'.vcomp h) cell A C
    let L := RelativeDmCotangentPresentation.cotangentObject (X := X) (S := S) hX hS A
    i.val = (dmDerivedPullbackIdentityIso X hX).hom.app L ∧
      w.val = (dmDerivedPullbackCompIso (X := X) (Y := X') (Z := X'') g g' hX hX' hX'').hom.app L ≫
        (dmStackDerivedPullback (X := X') (X' := X'') g' hX' hX'').map u.val ≫ v.val ∧
      ∀ P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X') (S' := S') A B g h e,
        u.val = RelativeDmCotangentPresentationMap.cotangentMap
          (X := X) (S := S) (X' := X') (S' := S') P hX hX' hS hS' := by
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
  have hRightCompat :
      ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑] {X₀ S₀ X₁ S₁ : 𝓑}
        {f₀ : X₀ ⟶ S₀} {f₁ : X₁ ⟶ S₁} (g₀ : X₁ ⟶ X₀) (h₀ : S₁ ⟶ S₀)
        (e₀ : g₀ ≫ f₀ ≅ f₁ ≫ h₀),
        Bicategory.whiskerRightIso (Bicategory.rightUnitor g₀) f₀ ≪≫ e₀ =
          ((Bicategory.associator g₀ (𝟙 X₀) f₀).trans
            ((Bicategory.whiskerLeftIso g₀
              ((Bicategory.leftUnitor f₀).trans (Bicategory.rightUnitor f₀).symm)).trans
              ((Bicategory.associator g₀ f₀ (𝟙 S₀)).symm.trans
                ((Bicategory.whiskerRightIso e₀ (𝟙 S₀)).trans
                  (Bicategory.associator f₁ h₀ (𝟙 S₀)))))) ≪≫
            Bicategory.whiskerLeftIso f₁ (Bicategory.rightUnitor h₀) := by
    intro 𝓑 _ X₀ S₀ X₁ S₁ f₀ f₁ g₀ h₀ e₀
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]
    have htri : (α_ g₀ (𝟙 X₀) f₀).hom ≫ g₀ ◁ (λ_ f₀).hom = (ρ_ g₀).hom ▷ f₀ :=
      Bicategory.triangle g₀ f₀
    rw [reassoc_of% htri]
    congr 1
    have h1 : g₀ ◁ (ρ_ f₀).inv ≫ (α_ g₀ f₀ (𝟙 S₀)).inv = (ρ_ (g₀ ≫ f₀)).inv := by
      rw [← Bicategory.rightUnitor_comp_inv]
    have h2 : (α_ f₁ h₀ (𝟙 S₀)).hom ≫ f₁ ◁ (ρ_ h₀).hom = (ρ_ (f₁ ≫ h₀)).hom := by
      rw [← Bicategory.rightUnitor_comp]
    rw [reassoc_of% h1, h2, Bicategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hDescentChar :
      ∀ {X₀ S₀ X₁ S₁ : StackInGroupoids.{u}}
        (hX₀ : IsDeligneMumford X₀) (hX₁ : IsDeligneMumford X₁)
        (hS₀ : IsAlgebraicStack S₀) (hS₁ : IsAlgebraicStack S₁)
        {f₀ : X₀.toSchPseudofunctor ⟶ S₀.toSchPseudofunctor}
        {f₁ : X₁.toSchPseudofunctor ⟶ S₁.toSchPseudofunctor}
        (g₀ : X₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor)
        (h₀ : S₁.toSchPseudofunctor ⟶ S₀.toSchPseudofunctor)
        (e₀ : StackIso X₁ S₀ (g₀.vcomp f₀) (f₁.vcomp h₀))
        (A₀ : RelativeDmCotangentPresentation f₀) (A₁ : RelativeDmCotangentPresentation f₁)
        [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X₀))]
        [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X₁))]
        (B₁ : RelativeDmCotangentPresentation f₁)
        (P₁ : RelativeDmCotangentPresentationMap (X := X₀) (S := S₀) (X' := X₁) (S' := S₁)
          A₀ B₁ g₀ h₀ e₀)
        (Q₁ : RelativeDmCotangentPresentationMap (X := X₁) (S := S₁) (X' := X₁) (S' := S₁)
          A₁ B₁ (𝟙 X₁.toSchPseudofunctor) (𝟙 S₁.toSchPseudofunctor)
          ((Bicategory.leftUnitor (a := X₁.toSchPseudofunctor) (b := S₁.toSchPseudofunctor) f₁).trans
            (Bicategory.rightUnitor (a := X₁.toSchPseudofunctor) (b := S₁.toSchPseudofunctor) f₁).symm)),
        (RelativeDmCotangentDescent (X := X₀) (S := S₀) (X' := X₁) (S' := S₁)
          hX₀ hX₁ hS₀ hS₁ f₀ f₁ g₀ h₀ e₀ A₀ A₁).val ≫
          (dmDerivedPullbackIdentityIso X₁ hX₁).inv.app (A₁.cotangentObject hX₁ hS₁) ≫
          Q₁.cotangentMap hX₁ hX₁ hS₁ hS₁ =
          P₁.cotangentMap hX₀ hX₁ hS₀ hS₁ := by
    intro X₀ S₀ X₁ S₁ hX₀ hX₁ hS₀ hS₁ f₀ f₁ g₀ h₀ e₀ A₀ A₁ _ _ B₁ P₁ Q₁
    let H := relativeDmCotangentCommonRefinement A₀ A₁ g₀ h₀ e₀
    let B₀ := H.choose
    let P₀ := H.choose_spec.1.some
    let Q₀ := H.choose_spec.2.choose
    letI : AlgebraicGeometry.Flat Q₀.baseMap := H.choose_spec.2.choose_spec.1
    let rQ₀ := (dmDerivedPullbackIdentityIso X₁ hX₁).inv.app (A₁.cotangentObject hX₁ hS₁) ≫
      Q₀.cotangentMap hX₁ hX₁ hS₁ hS₁
    let rQ₁ := (dmDerivedPullbackIdentityIso X₁ hX₁).inv.app (A₁.cotangentObject hX₁ hS₁) ≫
      Q₁.cotangentMap hX₁ hX₁ hS₁ hS₁
    have hBase : (RelativeDmCotangentDescent (X := X₀) (S := S₀) (X' := X₁) (S' := S₁)
        hX₀ hX₁ hS₀ hS₁ f₀ f₁ g₀ h₀ e₀ A₀ A₁).val ≫ rQ₀ =
        P₀.cotangentMap hX₀ hX₁ hS₀ hS₁ := by
      dsimp only [RelativeDmCotangentDescent, rQ₀, Q₀, P₀, B₀, H]
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    let idCell₁ :=
      (Bicategory.leftUnitor (a := X₁.toSchPseudofunctor) (b := S₁.toSchPseudofunctor) f₁).trans
        (Bicategory.rightUnitor (a := X₁.toSchPseudofunctor) (b := S₁.toSchPseudofunctor) f₁).symm
    obtain ⟨B₂, ⟨R₀⟩, R₁, hR₁Flat, hR₁Etale⟩ :=
      relativeDmCotangentCommonRefinement B₀ B₁ (𝟙 X₁.toSchPseudofunctor)
        (𝟙 S₁.toSchPseudofunctor) idCell₁
    letI : AlgebraicGeometry.Flat R₁.baseMap := hR₁Flat
    have : IsIso (R₁.cotangentMap hX₁ hX₁ hS₁ hS₁) :=
      relativeDmCotangentRefinement_isIso R₁ hR₁Etale hX₁ hS₁
    let rR₀ := (dmDerivedPullbackIdentityIso X₁ hX₁).inv.app (B₀.cotangentObject hX₁ hS₁) ≫
      R₀.cotangentMap hX₁ hX₁ hS₁ hS₁
    let rR₁ := (dmDerivedPullbackIdentityIso X₁ hX₁).inv.app (B₁.cotangentObject hX₁ hS₁) ≫
      R₁.cotangentMap hX₁ hX₁ hS₁ hS₁
    have : IsIso rR₁ := by dsimp only [rR₁]; infer_instance
    have hPeq : P₀.cotangentMap hX₀ hX₁ hS₀ hS₁ ≫ rR₀ =
        P₁.cotangentMap hX₀ hX₁ hS₀ hS₁ ≫ rR₁ := by
      have h0 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
        (X := X₀) (S := S₀) (X' := X₁) (S' := S₁) hX₀ hX₁ hS₀ hS₁ (e := e₀)).1
        P₀ R₀ (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g₀ h₀ e₀)
      have h1 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
        (X := X₀) (S := S₀) (X' := X₁) (S' := S₁) hX₀ hX₁ hS₀ hS₁ (e := e₀)).1
        P₁ R₁ (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g₀ h₀ e₀)
      have hu := RelativeDmCotangentPresentationMap.cotangentMap_unique hX₀ hX₁ hS₀ hS₁
        ((R₀.comp P₀).transport
          (Bicategory.leftUnitor (a := X₁.toSchPseudofunctor) (b := X₀.toSchPseudofunctor) g₀)
          (Bicategory.leftUnitor (a := S₁.toSchPseudofunctor) (b := S₀.toSchPseudofunctor) h₀)
          e₀ (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g₀ h₀ e₀))
        ((R₁.comp P₁).transport
          (Bicategory.leftUnitor (a := X₁.toSchPseudofunctor) (b := X₀.toSchPseudofunctor) g₀)
          (Bicategory.leftUnitor (a := S₁.toSchPseudofunctor) (b := S₀.toSchPseudofunctor) h₀)
          e₀ (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g₀ h₀ e₀))
      simpa only [rR₀, rR₁, Category.assoc] using h0.symm.trans (hu.trans h1)
    have hQeq : rQ₀ ≫ rR₀ = rQ₁ ≫ rR₁ := by
      have h0 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
        (X := X₁) (S := S₁) (X' := X₁) (S' := S₁) hX₁ hX₁ hS₁ hS₁ (e := idCell₁)).1
        Q₀ R₀ (hLeftCompat (𝓑 := SchPseudofunctor.{u})
          (𝟙 X₁.toSchPseudofunctor) (𝟙 S₁.toSchPseudofunctor) idCell₁)
      have h1 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
        (X := X₁) (S := S₁) (X' := X₁) (S' := S₁) hX₁ hX₁ hS₁ hS₁ (e := idCell₁)).1
        Q₁ R₁ (hLeftCompat (𝓑 := SchPseudofunctor.{u})
          (𝟙 X₁.toSchPseudofunctor) (𝟙 S₁.toSchPseudofunctor) idCell₁)
      have hu := RelativeDmCotangentPresentationMap.cotangentMap_unique hX₁ hX₁ hS₁ hS₁
        ((R₀.comp Q₀).transport
          (Bicategory.leftUnitor (a := X₁.toSchPseudofunctor) (b := X₁.toSchPseudofunctor)
            (𝟙 X₁.toSchPseudofunctor))
          (Bicategory.leftUnitor (a := S₁.toSchPseudofunctor) (b := S₁.toSchPseudofunctor)
            (𝟙 S₁.toSchPseudofunctor))
          idCell₁ (hLeftCompat (𝓑 := SchPseudofunctor.{u})
            (𝟙 X₁.toSchPseudofunctor) (𝟙 S₁.toSchPseudofunctor) idCell₁))
        ((R₁.comp Q₁).transport
          (Bicategory.leftUnitor (a := X₁.toSchPseudofunctor) (b := X₁.toSchPseudofunctor)
            (𝟙 X₁.toSchPseudofunctor))
          (Bicategory.leftUnitor (a := S₁.toSchPseudofunctor) (b := S₁.toSchPseudofunctor)
            (𝟙 S₁.toSchPseudofunctor))
          idCell₁ (hLeftCompat (𝓑 := SchPseudofunctor.{u})
            (𝟙 X₁.toSchPseudofunctor) (𝟙 S₁.toSchPseudofunctor) idCell₁))
      have hQ01 : Q₀.cotangentMap hX₁ hX₁ hS₁ hS₁ ≫ rR₀ =
          Q₁.cotangentMap hX₁ hX₁ hS₁ hS₁ ≫ rR₁ := by
        simpa only [rR₀, rR₁, Category.assoc] using h0.symm.trans (hu.trans h1)
      dsimp only [rQ₀, rQ₁]
      rw [Category.assoc, Category.assoc, hQ01]
    apply (cancel_mono rR₁).mp
    calc
      ((RelativeDmCotangentDescent (X := X₀) (S := S₀) (X' := X₁) (S' := S₁)
          hX₀ hX₁ hS₀ hS₁ f₀ f₁ g₀ h₀ e₀ A₀ A₁).val ≫ rQ₁) ≫ rR₁
        = (RelativeDmCotangentDescent (X := X₀) (S := S₀) (X' := X₁) (S' := S₁)
            hX₀ hX₁ hS₀ hS₁ f₀ f₁ g₀ h₀ e₀ A₀ A₁).val ≫ (rQ₁ ≫ rR₁) := Category.assoc _ _ _
      _ = (RelativeDmCotangentDescent (X := X₀) (S := S₀) (X' := X₁) (S' := S₁)
            hX₀ hX₁ hS₀ hS₁ f₀ f₁ g₀ h₀ e₀ A₀ A₁).val ≫ (rQ₀ ≫ rR₀) := by rw [← hQeq]
      _ = ((RelativeDmCotangentDescent (X := X₀) (S := S₀) (X' := X₁) (S' := S₁)
            hX₀ hX₁ hS₀ hS₁ f₀ f₁ g₀ h₀ e₀ A₀ A₁).val ≫ rQ₀) ≫ rR₀ := (Category.assoc _ _ _).symm
      _ = P₀.cotangentMap hX₀ hX₁ hS₀ hS₁ ≫ rR₀ := by rw [hBase]
      _ = P₁.cotangentMap hX₀ hX₁ hS₀ hS₁ ≫ rR₁ := hPeq
  refine ⟨?_, ?_, ?_⟩
  · let idCell :=
      (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
    obtain ⟨B₀, _, Q₀, hQ₀Flat, hQ₀Etale⟩ :=
      relativeDmCotangentCommonRefinement A A (𝟙 X.toSchPseudofunctor)
        (𝟙 S.toSchPseudofunctor) idCell
    letI : AlgebraicGeometry.Flat Q₀.baseMap := hQ₀Flat
    have : IsIso (Q₀.cotangentMap hX hX hS hS) :=
      relativeDmCotangentRefinement_isIso Q₀ hQ₀Etale hX hS
    have h1 := hDescentChar hX hX hS hS (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
      idCell A A B₀ Q₀ Q₀
    have h2 :
        (RelativeDmCotangentDescent (X := X) (S := S) (X' := X) (S' := S)
          hX hX hS hS f f (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) idCell A A).val ≫
          (dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS) = 𝟙 _ := by
      apply (cancel_mono (Q₀.cotangentMap hX hX hS hS)).mp
      simpa only [Category.assoc, Category.id_comp] using h1
    calc
      (RelativeDmCotangentDescent (X := X) (S := S) (X' := X) (S' := S)
          hX hX hS hS f f (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) idCell A A).val
        = (RelativeDmCotangentDescent (X := X) (S := S) (X' := X) (S' := S)
            hX hX hS hS f f (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) idCell A A).val ≫
            ((dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS) ≫
              (dmDerivedPullbackIdentityIso X hX).hom.app (A.cotangentObject hX hS)) := by
            simp
      _ = ((RelativeDmCotangentDescent (X := X) (S := S) (X' := X) (S' := S)
            hX hX hS hS f f (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) idCell A A).val ≫
            (dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS)) ≫
            (dmDerivedPullbackIdentityIso X hX).hom.app (A.cotangentObject hX hS) := by
            rw [Category.assoc]
      _ = (dmDerivedPullbackIdentityIso X hX).hom.app (A.cotangentObject hX hS) := by
            rw [h2, Category.id_comp]
  · obtain ⟨B₁, ⟨Pu⟩, Qu, hQuFlat, hQuEtale⟩ :=
      relativeDmCotangentCommonRefinement A B g h e
    obtain ⟨C', ⟨Pv'⟩, Qv', hQv'Flat, hQv'Etale⟩ :=
      relativeDmCotangentCommonRefinement B₁ C g' h' e'
    letI : AlgebraicGeometry.Flat Qu.baseMap := hQuFlat
    letI : AlgebraicGeometry.Flat Qv'.baseMap := hQv'Flat
    have : IsIso (Qu.cotangentMap hX' hX' hS' hS') :=
      relativeDmCotangentRefinement_isIso Qu hQuEtale hX' hS'
    have : IsIso (Qv'.cotangentMap hX'' hX'' hS'' hS'') :=
      relativeDmCotangentRefinement_isIso Qv' hQv'Etale hX'' hS''
    let rQu := (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS') ≫
      Qu.cotangentMap hX' hX' hS' hS'
    let rQv' := (dmDerivedPullbackIdentityIso X'' hX'').inv.app (C.cotangentObject hX'' hS'') ≫
      Qv'.cotangentMap hX'' hX'' hS'' hS''
    have : IsIso rQv' := by dsimp only [rQv']; infer_instance
    have hu : (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
        hX hX' hS hS' f f' g h e A B).val ≫ rQu = Pu.cotangentMap hX hX' hS hS' :=
      hDescentChar hX hX' hS hS' g h e A B B₁ Pu Qu
    let cell :=
      let X₀ := X.toSchPseudofunctor
      let X₁ := X'.toSchPseudofunctor
      let X₂ := X''.toSchPseudofunctor
      let S₀ := S.toSchPseudofunctor
      let S₁ := S'.toSchPseudofunctor
      let S₂ := S''.toSchPseudofunctor
      (Bicategory.associator (a := X₂) (b := X₁) (c := X₀) (d := S₀) g' g f).trans
        ((Bicategory.whiskerLeftIso (a := X₂) (b := X₁) (c := S₀) g' e).trans
          ((Bicategory.associator (a := X₂) (b := X₁) (c := S₁) (d := S₀) g' f' h).symm.trans
            ((Bicategory.whiskerRightIso (a := X₂) (b := S₁) (c := S₀) e' h).trans
              (Bicategory.associator (a := X₂) (b := S₂) (c := S₁) (d := S₀) f'' h' h))))
    have hw : (RelativeDmCotangentDescent (X := X) (S := S) (X' := X'') (S' := S'')
        hX hX'' hS hS'' f f'' (g'.vcomp g) (h'.vcomp h) cell A C).val ≫ rQv' =
        (Pv'.comp Pu).cotangentMap hX hX'' hS hS'' :=
      hDescentChar hX hX'' hS hS'' (g'.vcomp g) (h'.vcomp h) cell A C C' (Pv'.comp Pu) Qv'
    have hcomp := RelativeDmCotangentPresentationMap.cotangentMap_comp
      hX hX' hX'' hS hS' hS'' Pv' Pu
    let PvCompQu := (Pv'.comp Qu).transport
      (Bicategory.rightUnitor (a := X''.toSchPseudofunctor) (b := X'.toSchPseudofunctor) g')
      (Bicategory.rightUnitor (a := S''.toSchPseudofunctor) (b := S'.toSchPseudofunctor) h')
      e' (hRightCompat (𝓑 := SchPseudofunctor.{u}) g' h' e')
    have hv : (RelativeDmCotangentDescent (X := X') (S := S') (X' := X'') (S' := S'')
        hX' hX'' hS' hS'' f' f'' g' h' e' B C).val ≫ rQv' =
        PvCompQu.cotangentMap hX' hX'' hS' hS'' :=
      hDescentChar hX' hX'' hS' hS'' g' h' e' B C C' PvCompQu Qv'
    have hunit := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
      (X := X') (S := S') (X' := X'') (S' := S'') hX' hX'' hS' hS'' (e := e')).2
      Qu Pv' (hRightCompat (𝓑 := SchPseudofunctor.{u}) g' h' e')
    apply (cancel_mono rQv').mp
    calc
      (RelativeDmCotangentDescent (X := X) (S := S) (X' := X'') (S' := S'')
          hX hX'' hS hS'' f f'' (g'.vcomp g) (h'.vcomp h) cell A C).val ≫ rQv'
        = (Pv'.comp Pu).cotangentMap hX hX'' hS hS'' := hw
      _ = (dmDerivedPullbackCompIso (X := X) (Y := X') (Z := X'') g g' hX hX' hX'').hom.app
            (A.cotangentObject hX hS) ≫
            (dmStackDerivedPullback (X := X') (X' := X'') g' hX' hX'').map
              (Pu.cotangentMap hX hX' hS hS') ≫
            Pv'.cotangentMap hX' hX'' hS' hS'' := hcomp
      _ = (dmDerivedPullbackCompIso (X := X) (Y := X') (Z := X'') g g' hX hX' hX'').hom.app
            (A.cotangentObject hX hS) ≫
            (dmStackDerivedPullback (X := X') (X' := X'') g' hX' hX'').map
              ((RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
                hX hX' hS hS' f f' g h e A B).val ≫ rQu) ≫
            Pv'.cotangentMap hX' hX'' hS' hS'' := by rw [hu]
      _ = (dmDerivedPullbackCompIso (X := X) (Y := X') (Z := X'') g g' hX hX' hX'').hom.app
            (A.cotangentObject hX hS) ≫
            (dmStackDerivedPullback (X := X') (X' := X'') g' hX' hX'').map
              (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
                hX hX' hS hS' f f' g h e A B).val ≫
            ((dmStackDerivedPullback (X := X') (X' := X'') g' hX' hX'').map rQu ≫
              Pv'.cotangentMap hX' hX'' hS' hS'') := by
            simp only [Functor.map_comp, Category.assoc]
      _ = (dmDerivedPullbackCompIso (X := X) (Y := X') (Z := X'') g g' hX hX' hX'').hom.app
            (A.cotangentObject hX hS) ≫
            (dmStackDerivedPullback (X := X') (X' := X'') g' hX' hX'').map
              (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
                hX hX' hS hS' f f' g h e A B).val ≫
            PvCompQu.cotangentMap hX' hX'' hS' hS'' := by
            rw [← hunit]
      _ = ((dmDerivedPullbackCompIso (X := X) (Y := X') (Z := X'') g g' hX hX' hX'').hom.app
            (A.cotangentObject hX hS) ≫
            (dmStackDerivedPullback (X := X') (X' := X'') g' hX' hX'').map
              (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
                hX hX' hS hS' f f' g h e A B).val ≫
            (RelativeDmCotangentDescent (X := X') (S := S') (X' := X'') (S' := S'')
              hX' hX'' hS' hS'' f' f'' g' h' e' B C).val) ≫ rQv' := by
            rw [← hv, Category.assoc, Category.assoc]
  · intro P
    obtain ⟨B₁, _, Qu, hQuFlat, hQuEtale⟩ :=
      relativeDmCotangentCommonRefinement A B g h e
    letI : AlgebraicGeometry.Flat Qu.baseMap := hQuFlat
    have : IsIso (Qu.cotangentMap hX' hX' hS' hS') :=
      relativeDmCotangentRefinement_isIso Qu hQuEtale hX' hS'
    let rQu := (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS') ≫
      Qu.cotangentMap hX' hX' hS' hS'
    have : IsIso rQu := by dsimp only [rQu]; infer_instance
    let QuCompP := (Qu.comp P).transport
      (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
      (Bicategory.leftUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)
      e (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g h e)
    have h1 := hDescentChar hX hX' hS hS' g h e A B B₁ QuCompP Qu
    have h2 := (RelativeDmCotangentPresentationMap.cotangentMap_unit_comp
      (X := X) (S := S) (X' := X') (S' := S') hX hX' hS hS' (e := e)).1
      P Qu (hLeftCompat (𝓑 := SchPseudofunctor.{u}) g h e)
    apply (cancel_mono rQu).mp
    exact h1.trans (by simpa only [rQu, Category.assoc] using h2)

end HodgeAtoms.Stack
