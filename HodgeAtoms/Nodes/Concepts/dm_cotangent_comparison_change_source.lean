module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Changing the source presentation of a descended cotangent comparison by the identity-square
isomorphism: for presentations `A, B` of `f` and `A'` of `f'` and a square `e : g ≫ f ≅ f' ≫ h`,
post-composing `desc(B, A')` with the derived pullback along `g` of the identity-square
isomorphism `A ≅ B` gives `desc(A, A')`. -/
@[blueprint "dm_cotangent_comparison_change_source"]
theorem dmCotangentComparisonChangeSource
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ h)
    (A B : RelativeDmCotangentPresentation f)
    (A' : RelativeDmCotangentPresentation f')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    (dmStackDerivedPullback g hX hX').map
        (dmCotangentIdentitySquareIso hX hS f A B).hom ≫
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B A').val =
    (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val := by
  -- The identity-square cell on (f : X → S).
  let e₀ : (𝟙 X.toSchPseudofunctor) ≫ f ≅ f ≫ (𝟙 S.toSchPseudofunctor) :=
    (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
  -- The pasting cell of the identity square followed by the given square.
  let cell : (g ≫ (𝟙 X.toSchPseudofunctor)) ≫ f ≅ f' ≫ (h ≫ (𝟙 S.toSchPseudofunctor)) :=
    (Bicategory.associator (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor)
        (c := X.toSchPseudofunctor) (d := S.toSchPseudofunctor) g (𝟙 X.toSchPseudofunctor) f).trans
      ((Bicategory.whiskerLeftIso (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor)
          (c := S.toSchPseudofunctor) g e₀).trans
        ((Bicategory.associator (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor)
            (c := S.toSchPseudofunctor) (d := S.toSchPseudofunctor)
              g f (𝟙 S.toSchPseudofunctor)).symm.trans
          ((Bicategory.whiskerRightIso (a := X'.toSchPseudofunctor) (b := S.toSchPseudofunctor)
              (c := S.toSchPseudofunctor) e (𝟙 S.toSchPseudofunctor)).trans
            (Bicategory.associator (a := X'.toSchPseudofunctor) (b := S'.toSchPseudofunctor)
              (c := S.toSchPseudofunctor) (d := S.toSchPseudofunctor)
                f' h (𝟙 S.toSchPseudofunctor)))))
  -- The composite descent formula of the pasting lemma.
  have hpaste := relativeDmCotangent_pasting (X := X) (S := S) (X' := X) (S' := S)
    (X'' := X') (S'' := S') hX hX hX' hS hS hS' (f := f) (f' := f) (f'' := f')
    (g := (𝟙 X.toSchPseudofunctor)) (h := (𝟙 S.toSchPseudofunctor)) (g' := g) (h' := h)
    (e := e₀) (e' := e) A B A'
  have hw : (RelativeDmCotangentDescent hX hX' hS hS' f f' (g ≫ (𝟙 X.toSchPseudofunctor))
      (h ≫ (𝟙 S.toSchPseudofunctor)) cell A A').val =
      (dmDerivedPullbackCompIso (X := X) (Y := X) (Z := X') (𝟙 X.toSchPseudofunctor) g hX hX hX').hom.app
        (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback g hX hX').map
          ((RelativeDmCotangentDescent hX hX hS hS f f (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) e₀ A B).val) ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B A').val := hpaste.2.1
  -- Right-unit compatibility in a bicategory (same computation as in the pasting lemma).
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
  -- The pasting cell equals `e` with the right unitors removed.
  have hcell : (Bicategory.whiskerRightIso
        (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm
        f) ≪≫ cell =
      e ≪≫ Bicategory.whiskerLeftIso f'
        (Bicategory.rightUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h).symm := by
    have hrc := hRightCompat (𝓑 := SchPseudofunctor.{u}) g h e
    apply Iso.ext
    have hh : (Bicategory.whiskerRightIso (Bicategory.rightUnitor (a := X'.toSchPseudofunctor)
        (b := X.toSchPseudofunctor) g) f).hom ≫ e.hom =
        cell.hom ≫ (Bicategory.whiskerLeftIso f' (Bicategory.rightUnitor
          (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)).hom := by
      have := congrArg Iso.hom hrc
      simp only [Iso.trans_hom] at this
      exact this
    simp only [Iso.trans_hom]
    have hw : (Bicategory.whiskerRightIso (Bicategory.rightUnitor (a := X'.toSchPseudofunctor)
        (b := X.toSchPseudofunctor) g).symm f).hom =
        (Bicategory.whiskerRightIso (Bicategory.rightUnitor (a := X'.toSchPseudofunctor)
          (b := X.toSchPseudofunctor) g) f).inv := rfl
    have hl : (Bicategory.whiskerLeftIso f' (Bicategory.rightUnitor (a := S'.toSchPseudofunctor)
        (b := S.toSchPseudofunctor) h).symm).hom =
        (Bicategory.whiskerLeftIso f' (Bicategory.rightUnitor (a := S'.toSchPseudofunctor)
          (b := S.toSchPseudofunctor) h)).inv := rfl
    rw [hw, hl]
    have step1 : (Bicategory.whiskerRightIso (Bicategory.rightUnitor (a := X'.toSchPseudofunctor)
          (b := X.toSchPseudofunctor) g) f).inv ≫ cell.hom =
        (Bicategory.whiskerRightIso (Bicategory.rightUnitor (a := X'.toSchPseudofunctor)
          (b := X.toSchPseudofunctor) g) f).inv ≫
          (cell.hom ≫ (Bicategory.whiskerLeftIso f' (Bicategory.rightUnitor
            (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)).hom) ≫
          (Bicategory.whiskerLeftIso f' (Bicategory.rightUnitor
            (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h)).inv := by
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [step1, ← hh]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- Step: relate the descent of `cell` to `desc e`.
  have hdesc_left :
      (dmEtaleDerivedTwoMorphism hX hX'
        (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm).hom.app
          (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' (g ≫ (𝟙 X.toSchPseudofunctor))
          (h ≫ (𝟙 S.toSchPseudofunctor)) cell A A').val =
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g (h ≫ (𝟙 S.toSchPseudofunctor))
        (e ≪≫ Bicategory.whiskerLeftIso f'
          (Bicategory.rightUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h).symm)
        A A').val := by
    exact relativeDmCotangentDescent_val_congr_left (X := X) (S := S) (X' := X') (S' := S')
      (f := f) (f' := f') (g := g) (h := h ≫ (𝟙 S.toSchPseudofunctor)) (e := _) (g' := g ≫ (𝟙 X.toSchPseudofunctor))
      (e' := cell) (A := A) (A' := A') hX hX' hS hS'
      (α := (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm)
      hcell
  have hdesc_bottom :
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val =
      (RelativeDmCotangentDescent hX hX' hS hS' f f' g (h ≫ (𝟙 S.toSchPseudofunctor))
        (e ≪≫ Bicategory.whiskerLeftIso f'
          (Bicategory.rightUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h).symm)
        A A').val := by
    exact relativeDmCotangentDescent_val_congr_bottom (X := X) (S := S) (X' := X') (S' := S')
      (f := f) (f' := f') (g := g) (h := h) (e := e) (A := A) (A' := A') hX hX' hS hS'
      (β := (Bicategory.rightUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h).symm)
      rfl
  -- Express `L.map (dmCotangentIdentitySquareIso A B).hom` via `desc e₀`.
  have hIso : (dmCotangentIdentitySquareIso hX hS f A B).hom =
      (dmDerivedPullbackIdentityIso X hX).inv.app (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX hS hS f f (𝟙 X.toSchPseudofunctor)
          (𝟙 S.toSchPseudofunctor) e₀ A B).val := rfl
  -- Coherence: the unit/counit combination is the identity.
  have hcoh :
      (dmEtaleDerivedTwoMorphism hX hX'
        (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm).hom.app
          (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso (X := X) (Y := X) (Z := X') (𝟙 X.toSchPseudofunctor) g
          hX hX hX').hom.app (A.cotangentObject hX hS) ≫
        (Functor.isoWhiskerRight (dmDerivedPullbackIdentityIso X hX)
          (dmStackDerivedPullback g hX hX')).hom.app (A.cotangentObject hX hS) = 𝟙 _ := by
    have hru := dmEtaleDerivedPullbackRightUnit hX hX' g
    have hru' : (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.rightUnitor
          (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)).hom.app
          (A.cotangentObject hX hS) =
        (dmDerivedPullbackCompIso (X := X) (Y := X) (Z := X') (𝟙 X.toSchPseudofunctor) g hX hX hX').hom.app
            (A.cotangentObject hX hS) ≫
          (Functor.isoWhiskerRight (dmDerivedPullbackIdentityIso X hX)
            (dmStackDerivedPullback g hX hX')).hom.app (A.cotangentObject hX hS) ≫
          (Functor.leftUnitor (dmStackDerivedPullback g hX hX')).hom.app
            (A.cotangentObject hX hS) := by
      rw [hru]
      simp only [Iso.trans_hom, NatTrans.comp_app]
    -- left unitor evaluation is the identity
    have hlu : (Functor.leftUnitor (dmStackDerivedPullback g hX hX')).hom.app
        (A.cotangentObject hX hS) = 𝟙 _ := rfl
    rw [hlu, Category.comp_id] at hru'
    -- dmTwoMorphism of the symmetric iso is the inverse
    have htr := dmEtaleDerivedTwoMorphism_trans_app hX hX'
      (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm
      (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)
      (A.cotangentObject hX hS)
    have hrefl : (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm
        ≪≫ (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g) =
        Iso.refl _ := Iso.ext (by simp)
    rw [hrefl, dmEtaleDerivedTwoMorphism_refl_app hX hX'] at htr
    calc
      (dmEtaleDerivedTwoMorphism hX hX'
        (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm).hom.app
          (A.cotangentObject hX hS) ≫
        (dmDerivedPullbackCompIso (X := X) (Y := X) (Z := X') (𝟙 X.toSchPseudofunctor) g
          hX hX hX').hom.app (A.cotangentObject hX hS) ≫
        (Functor.isoWhiskerRight (dmDerivedPullbackIdentityIso X hX)
          (dmStackDerivedPullback g hX hX')).hom.app (A.cotangentObject hX hS)
        = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm).hom.app
            (A.cotangentObject hX hS) ≫
          (dmEtaleDerivedTwoMorphism hX hX'
            (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)).hom.app
            (A.cotangentObject hX hS) := by
          rw [← hru']
      _ = 𝟙 _ := htr.symm
  -- Assembly.
  have hu : (RelativeDmCotangentDescent hX hX hS hS f f (𝟙 X.toSchPseudofunctor)
      (𝟙 S.toSchPseudofunctor) e₀ A B).val =
      (dmDerivedPullbackIdentityIso X hX).hom.app (A.cotangentObject hX hS) ≫
        (dmCotangentIdentitySquareIso hX hS f A B).hom := by
    rw [hIso, ← Category.assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
      Category.id_comp]
  have hmaps : (dmStackDerivedPullback g hX hX').map
      ((RelativeDmCotangentDescent hX hX hS hS f f (𝟙 X.toSchPseudofunctor)
        (𝟙 S.toSchPseudofunctor) e₀ A B).val) =
      (Functor.isoWhiskerRight (dmDerivedPullbackIdentityIso X hX)
          (dmStackDerivedPullback g hX hX')).hom.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback g hX hX').map (dmCotangentIdentitySquareIso hX hS f A B).hom := by
    rw [hu, Functor.map_comp]
    rfl
  calc
    (dmStackDerivedPullback g hX hX').map (dmCotangentIdentitySquareIso hX hS f A B).hom ≫
        (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B A').val
      = ((dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm).hom.app
            (A.cotangentObject hX hS) ≫
          (dmDerivedPullbackCompIso (X := X) (Y := X) (Z := X') (𝟙 X.toSchPseudofunctor) g
            hX hX hX').hom.app (A.cotangentObject hX hS) ≫
          (Functor.isoWhiskerRight (dmDerivedPullbackIdentityIso X hX)
            (dmStackDerivedPullback g hX hX')).hom.app (A.cotangentObject hX hS)) ≫
          ((dmStackDerivedPullback g hX hX').map (dmCotangentIdentitySquareIso hX hS f A B).hom ≫
            (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B A').val) := by
        rw [hcoh, Category.id_comp]
    _ = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm).hom.app
            (A.cotangentObject hX hS) ≫
          ((dmDerivedPullbackCompIso (X := X) (Y := X) (Z := X') (𝟙 X.toSchPseudofunctor) g
            hX hX hX').hom.app (A.cotangentObject hX hS) ≫
          ((Functor.isoWhiskerRight (dmDerivedPullbackIdentityIso X hX)
            (dmStackDerivedPullback g hX hX')).hom.app (A.cotangentObject hX hS) ≫
            (dmStackDerivedPullback g hX hX').map (dmCotangentIdentitySquareIso hX hS f A B).hom) ≫
            (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e B A').val) := by
        simp only [Category.assoc]
    _ = (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.rightUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g).symm).hom.app
            (A.cotangentObject hX hS) ≫
          ((RelativeDmCotangentDescent hX hX' hS hS' f f' (g ≫ (𝟙 X.toSchPseudofunctor))
            (h ≫ (𝟙 S.toSchPseudofunctor)) cell A A').val) := by
        rw [← hmaps]
        congr 1
        rw [hw]
    _ = (RelativeDmCotangentDescent hX hX' hS hS' f f' g (h ≫ (𝟙 S.toSchPseudofunctor))
          (e ≪≫ Bicategory.whiskerLeftIso f'
            (Bicategory.rightUnitor (a := S'.toSchPseudofunctor) (b := S.toSchPseudofunctor) h).symm)
          A A').val := hdesc_left
    _ = (RelativeDmCotangentDescent hX hX' hS hS' f f' g h e A A').val := hdesc_bottom.symm

end HodgeAtoms.Stack
