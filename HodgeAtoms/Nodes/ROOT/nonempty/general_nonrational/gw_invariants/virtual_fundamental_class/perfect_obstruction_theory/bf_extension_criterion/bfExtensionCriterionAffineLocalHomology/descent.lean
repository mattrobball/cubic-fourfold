module

public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedCotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroTestCotangentPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap.api

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "EtaleStructureMap" i:max =>
  (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)).structureMap

variable {X S X' S' : StackInGroupoids.{u}}
variable {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
variable {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
variable {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
  (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
  (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]

/-- Transporting the source arrow and the bottom arrow of a square along
invertible 2-cells changes the descended cotangent comparison by precomposition
with the inverse derived-pullback comparison of the source 2-cell. -/
theorem relativeDmCotangentDescent_val_transport
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {g₁ g₂ : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h₁ h₂ : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e₁ : g₁ ≫ f ≅ f' ≫ h₁} {e₂ : g₂ ≫ f ≅ f' ≫ h₂}
    (α : g₁ ≅ g₂) (β : h₁ ≅ h₂)
    (hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α f ≪≫ e₂ =
        e₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) f' β) :
    (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
      hX hX' hS hS' f f' g₂ h₂ e₂ A A').val =
      (dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
          hX hX' hS hS' f f' g₁ h₁ e₁ A A').val := by
  obtain ⟨C, ⟨P⟩, Q, hflat, het⟩ := relativeDmCotangentCommonRefinement A A' g₁ h₁ e₁
  letI : AlgebraicGeometry.Flat Q.baseMap := hflat
  letI : IsIso (Q.cotangentMap hX' hX' hS' hS') :=
    relativeDmCotangentRefinement_isIso Q het hX' hS'
  have href₁ := relativeDmCotangentDescent_refinement (hX := hX) (hX' := hX')
    (hS := hS) (hS' := hS') (g := g₁) (h := h₁) (e := e₁) (A := A) (A' := A')
    C P Q
  have href₂ := relativeDmCotangentDescent_refinement (hX := hX) (hX' := hX')
    (hS := hS) (hS' := hS') (g := g₂) (h := h₂) (e := e₂) (A := A) (A' := A')
    C (P.transport α β e₂ hcompat) Q
  have htrans := RelativeDmCotangentPresentationMap.cotangentMap_transport
    hX hX' hS hS' P α β e₂ hcompat
  apply (cancel_mono ((dmDerivedPullbackIdentityIso X' hX').inv.app
    (A'.cotangentObject hX' hS') ≫ Q.cotangentMap hX' hX' hS' hS')).mp
  calc
    (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
        hX hX' hS hS' f f' g₂ h₂ e₂ A A').val ≫
        ((dmDerivedPullbackIdentityIso X' hX').inv.app
          (A'.cotangentObject hX' hS') ≫ Q.cotangentMap hX' hX' hS' hS')
      = (P.transport α β e₂ hcompat).cotangentMap hX hX' hS hS' := href₂
    _ = (dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS) ≫
        P.cotangentMap hX hX' hS hS' := htrans
    _ = (dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS) ≫
        ((RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
          hX hX' hS hS' f f' g₁ h₁ e₁ A A').val ≫
          ((dmDerivedPullbackIdentityIso X' hX').inv.app
            (A'.cotangentObject hX' hS') ≫ Q.cotangentMap hX' hX' hS' hS')) := by
        rw [href₁]
    _ = ((dmEtaleDerivedTwoMorphism hX hX' α).inv.app (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
          hX hX' hS hS' f f' g₁ h₁ e₁ A A').val) ≫
        ((dmDerivedPullbackIdentityIso X' hX').inv.app
          (A'.cotangentObject hX' hS') ≫ Q.cotangentMap hX' hX' hS' hS') :=
        (Category.assoc _ _ _).symm

/-- Composing a descended comparison with a second one lying horizontally over
the identity inserts the inverse identity-pullback comparison and agrees with
the descent of the composable square. -/
theorem relativeDmCotangentDescent_comp_rightId
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    {S'' : StackInGroupoids.{u}} (hS'' : IsAlgebraicStack S'')
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {f'' : X'.toSchPseudofunctor ⟶ S''.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    {h' : S''.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {e' : (𝟙 X'.toSchPseudofunctor) ≫ f' ≅ f'' ≫ h'}
    {A : RelativeDmCotangentPresentation f}
    {B : RelativeDmCotangentPresentation f'}
    {C : RelativeDmCotangentPresentation f''} :
    let cell : ((𝟙 X'.toSchPseudofunctor) ≫ g) ≫ f ≅ f'' ≫ (h' ≫ h) :=
      let X₀ := X.toSchPseudofunctor
      let X₁ := X'.toSchPseudofunctor
      let S₀ := S.toSchPseudofunctor
      let S₁ := S'.toSchPseudofunctor
      let S₂ := S''.toSchPseudofunctor
      let a := Bicategory.associator (a := X₁) (b := X₁) (c := X₀) (d := S₀)
        (𝟙 X₁) g f
      let b := Bicategory.whiskerLeftIso (a := X₁) (b := X₁) (c := S₀) (𝟙 X₁) e
      let c := Bicategory.associator (a := X₁) (b := X₁) (c := S₁) (d := S₀)
        (𝟙 X₁) f' h
      let d := Bicategory.whiskerRightIso (a := X₁) (b := S₁) (c := S₀) e' h
      let q := Bicategory.associator (a := X₁) (b := S₂) (c := S₁) (d := S₀)
        f'' h' h
      a.trans (b.trans (c.symm.trans (d.trans q)))
    (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
        hX hX' hS hS' f f' g h e A B).val ≫
        (dmDerivedPullbackIdentityIso X' hX').inv.app (B.cotangentObject hX' hS') ≫
        (RelativeDmCotangentDescent (X := X') (S := S') (X' := X') (S' := S'')
          hX' hX' hS' hS'' f' f'' (𝟙 X'.toSchPseudofunctor) h' e' B C).val =
      (dmEtaleDerivedTwoMorphism hX hX' (Bicategory.leftUnitor
        (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor) g)).inv.app
          (A.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S'')
          hX hX' hS hS'' f f'' ((𝟙 X'.toSchPseudofunctor) ≫ g)
          (h' ≫ h)
          (let X₀ := X.toSchPseudofunctor
           let X₁ := X'.toSchPseudofunctor
           let S₀ := S.toSchPseudofunctor
           let S₁ := S'.toSchPseudofunctor
           let S₂ := S''.toSchPseudofunctor
           let a := Bicategory.associator (a := X₁) (b := X₁) (c := X₀) (d := S₀)
             (𝟙 X₁) g f
           let b := Bicategory.whiskerLeftIso (a := X₁) (b := X₁) (c := S₀) (𝟙 X₁) e
           let c := Bicategory.associator (a := X₁) (b := X₁) (c := S₁) (d := S₀)
             (𝟙 X₁) f' h
           let d := Bicategory.whiskerRightIso (a := X₁) (b := S₁) (c := S₀) e' h
           let q := Bicategory.associator (a := X₁) (b := S₂) (c := S₁) (d := S₀)
             f'' h' h
           a.trans (b.trans (c.symm.trans (d.trans q))))
          A C).val := by
  intro cell
  let u := RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S')
    hX hX' hS hS' f f' g h e A B
  let v := RelativeDmCotangentDescent (X := X') (S := S') (X' := X') (S' := S'')
    hX' hX' hS' hS'' f' f'' (𝟙 X'.toSchPseudofunctor) h' e' B C
  let w := RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S'')
    hX hX' hS hS'' f f'' ((𝟙 X'.toSchPseudofunctor) ≫ g) (h' ≫ h) cell A C
  let L := A.cotangentObject hX hS
  let L' := B.cotangentObject hX' hS'
  let F := dmStackDerivedPullback g hX hX'
  let Id := dmStackDerivedPullback (𝟙 X'.toSchPseudofunctor) hX' hX'
  have hpaste := (relativeDmCotangent_pasting
    (X := X) (S := S) (X' := X') (S' := S') (X'' := X') (S'' := S'')
    hX hX' hX' hS hS' hS'' (g := g) (h := h) (g' := 𝟙 X'.toSchPseudofunctor)
    (h' := h') (f := f) (f' := f') (f'' := f'') (e := e) (e' := e') (A := A) (B := B)
    (C := C)).2.1
  have hleft := dmEtaleDerivedPullbackLeftUnit hX hX' g
  have hTapp :
      (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor)
            g)).hom.app L =
        (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX').hom.app L ≫
          (dmDerivedPullbackIdentityIso X' hX').hom.app (F.obj L) := by
    have happ := congrArg (fun η => η.hom.app L) hleft
    simpa using happ
  have hTC :
      (dmEtaleDerivedTwoMorphism hX hX'
          (Bicategory.leftUnitor (a := X'.toSchPseudofunctor) (b := X.toSchPseudofunctor)
            g)).inv.app L ≫
          (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX').hom.app L =
        (dmDerivedPullbackIdentityIso X' hX').inv.app (F.obj L) := by
    rw [← cancel_mono ((dmDerivedPullbackIdentityIso X' hX').hom.app (F.obj L))]
    rw [Category.assoc, ← hTapp, Iso.inv_hom_id_app, Iso.inv_hom_id_app]
    rfl
  have hnat : (dmDerivedPullbackIdentityIso X' hX').inv.app (F.obj L) ≫
      Id.map u.val = u.val ≫ (dmDerivedPullbackIdentityIso X' hX').inv.app L' := by
    have h := (dmDerivedPullbackIdentityIso X' hX').inv.naturality u.val
    exact h.symm
  calc
    u.val ≫ (dmDerivedPullbackIdentityIso X' hX').inv.app L' ≫ v.val
      = ((dmEtaleDerivedTwoMorphism hX hX'
            (Bicategory.leftUnitor (a := X'.toSchPseudofunctor)
              (b := X.toSchPseudofunctor) g)).inv.app L ≫
          (dmDerivedPullbackCompIso g (𝟙 X'.toSchPseudofunctor) hX hX' hX').hom.app L) ≫
          Id.map u.val ≫ v.val := by
        rw [hTC]
        simp only [← Category.assoc, hnat]
    _ = (dmEtaleDerivedTwoMorphism hX hX'
            (Bicategory.leftUnitor (a := X'.toSchPseudofunctor)
              (b := X.toSchPseudofunctor) g)).inv.app L ≫ w.val := by
        dsimp only [u, v, w, cell] at hpaste ⊢
        have hw :
            (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S'')
              hX hX' hS hS'' f f'' (𝟙 X'.toSchPseudofunctor ≫ g) (h' ≫ h) cell A C).val =
            (RelativeDmCotangentDescent (X := X) (S := S) (X' := X') (S' := S'')
              hX hX' hS hS'' f f''
                (Pseudofunctor.StrongTrans.vcomp (𝟙 X'.toSchPseudofunctor) g)
                (Pseudofunctor.StrongTrans.vcomp h' h) cell A C).val := rfl
        rw [hw, hpaste, Category.assoc]

/-- The pasted cell of a compatible lifting square, with the right unitor
inserted in the cell of the base-changed point, agrees with the outer cell
after applying the inverse of the source 2-cell. -/
theorem bicategory_paste_cell_inv
    {𝓑 : Type (u + 2)} [Bicategory 𝓑]
    {a b c d e : 𝓑} {t : a ⟶ b} {r : b ⟶ c} {q : b ⟶ d}
    {p : c ⟶ e} {h : d ⟶ e} {i : a ⟶ d} {g : a ⟶ c}
    (comm : r ≫ p ≅ q ≫ h) (t21 : t ≫ r ≅ g) (t2 : t ≫ q ≅ i)
    (γ : g ≫ p ≅ i ≫ h)
    (hcomm : Bicategory.whiskerRightIso (B := 𝓑) t21 p ≪≫ γ =
      Bicategory.associator t r p ≪≫
        Bicategory.whiskerLeftIso (B := 𝓑) t comm ≪≫
        (Bicategory.associator (B := 𝓑) t q h).symm ≪≫
        Bicategory.whiskerRightIso (B := 𝓑) t2 h) :
    let cellPaste : ((t ≫ r) ≫ p) ≅ i ≫ ((𝟙 d) ≫ h) :=
      Bicategory.associator t r p ≪≫
        Bicategory.whiskerLeftIso (B := 𝓑) t comm ≪≫
        (Bicategory.associator (B := 𝓑) t q h).symm ≪≫
        Bicategory.whiskerRightIso (B := 𝓑)
          (t2 ≪≫ (Bicategory.rightUnitor (B := 𝓑) i).symm) h ≪≫
        Bicategory.associator (B := 𝓑) i (𝟙 d) h
    Bicategory.whiskerRightIso (B := 𝓑) t21.symm p ≪≫ cellPaste =
      γ ≪≫ Bicategory.whiskerLeftIso (B := 𝓑) i (Bicategory.leftUnitor (B := 𝓑) h).symm := by
  intro cellPaste
  have hPtCompat : ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑] {a b c d e' : 𝓑}
      {t₀ : a ⟶ b} {r₀ : b ⟶ c} {q₀ : b ⟶ d} {p₀ : c ⟶ e'} {h₀ : d ⟶ e'} {i₀ : a ⟶ d}
      (comm : r₀ ≫ p₀ ≅ q₀ ≫ h₀) (t2 : t₀ ≫ q₀ ≅ i₀),
      Bicategory.associator t₀ r₀ p₀ ≪≫ Bicategory.whiskerLeftIso t₀ comm ≪≫
        (Bicategory.associator t₀ q₀ h₀).symm ≪≫ Bicategory.whiskerRightIso t2 h₀ =
      ((Bicategory.associator t₀ r₀ p₀ ≪≫ Bicategory.whiskerLeftIso t₀ comm ≪≫
        (Bicategory.associator t₀ q₀ h₀).symm ≪≫
        Bicategory.whiskerRightIso (t2 ≪≫ (Bicategory.rightUnitor i₀).symm) h₀) ≪≫
        Bicategory.associator i₀ (𝟙 d) h₀) ≪≫
      Bicategory.whiskerLeftIso i₀ (Bicategory.leftUnitor h₀) := by
    intro 𝓑 _ a b c d e' t₀ r₀ q₀ p₀ h₀ i₀ comm t2
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc]
    bicategory
  have hpt := hPtCompat (𝓑 := 𝓑) (t₀ := t) (r₀ := r) (q₀ := q) (p₀ := p)
    (h₀ := h) (i₀ := i) comm t2
  have h1 : cellPaste ≪≫ Bicategory.whiskerLeftIso (B := 𝓑) i
        (Bicategory.leftUnitor (B := 𝓑) h) =
      Bicategory.associator t r p ≪≫ Bicategory.whiskerLeftIso (B := 𝓑) t comm ≪≫
        (Bicategory.associator (B := 𝓑) t q h).symm ≪≫
        Bicategory.whiskerRightIso (B := 𝓑) t2 h := by
    rw [hpt]
    simp only [cellPaste, Iso.trans_assoc]
  have hL : Bicategory.whiskerRightIso (B := 𝓑) t21.symm p =
      (Bicategory.whiskerRightIso (B := 𝓑) t21 p).symm := by
    apply Iso.ext
    simp [Bicategory.whiskerRightIso_hom]
  have hEq : cellPaste ≪≫ Bicategory.whiskerLeftIso (B := 𝓑) i
        (Bicategory.leftUnitor (B := 𝓑) h) =
      Bicategory.whiskerRightIso (B := 𝓑) t21 p ≪≫ γ := by
    rw [h1, hcomm]
  rw [hL]
  calc
    (Bicategory.whiskerRightIso (B := 𝓑) t21 p).symm ≪≫ cellPaste
      = (Bicategory.whiskerRightIso (B := 𝓑) t21 p).symm ≪≫ cellPaste ≪≫
          Bicategory.whiskerLeftIso (B := 𝓑) i (Bicategory.leftUnitor (B := 𝓑) h) ≪≫
          (Bicategory.whiskerLeftIso (B := 𝓑) i
            (Bicategory.leftUnitor (B := 𝓑) h)).symm := by simp
    _ = (Bicategory.whiskerRightIso (B := 𝓑) t21 p).symm ≪≫
          (cellPaste ≪≫ Bicategory.whiskerLeftIso (B := 𝓑) i
            (Bicategory.leftUnitor (B := 𝓑) h)) ≪≫
          (Bicategory.whiskerLeftIso (B := 𝓑) i
            (Bicategory.leftUnitor (B := 𝓑) h)).symm := by simp only [Iso.trans_assoc]
    _ = (Bicategory.whiskerRightIso (B := 𝓑) t21 p).symm ≪≫
          (Bicategory.whiskerRightIso (B := 𝓑) t21 p ≪≫ γ) ≪≫
          (Bicategory.whiskerLeftIso (B := 𝓑) i
            (Bicategory.leftUnitor (B := 𝓑) h)).symm := by rw [hEq]
    _ = γ ≪≫ Bicategory.whiskerLeftIso (B := 𝓑) i
          (Bicategory.leftUnitor (B := 𝓑) h).symm := by
      apply Iso.ext
      simp [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerLeftIso_inv]

/-- Unit coherence for pasting two comparisons over identity horizontal maps:
the cell with the right unitor inserted reduces to the left-unitor cell on the
closed scheme. -/
theorem bicategory_unit_paste_cell
    {𝓑 : Type (u + 2)} [Bicategory 𝓑] {a s d : 𝓑}
    {q₀ : a ⟶ s} {i : a ⟶ d} {h : d ⟶ s}
    (γ : q₀ ≅ i ≫ h) :
    let q₁ : a ⟶ s := (𝟙 a) ≫ q₀
    Bicategory.whiskerRightIso (B := 𝓑) (Bicategory.leftUnitor (B := 𝓑) (𝟙 a)) q₀ ≪≫
        ((Bicategory.leftUnitor (B := 𝓑) q₀) ≪≫ γ) =
      (Bicategory.associator (B := 𝓑) (𝟙 a) (𝟙 a) q₀ ≪≫
        Bicategory.whiskerLeftIso (B := 𝓑) (𝟙 a)
          ((Bicategory.rightUnitor (B := 𝓑) q₁).symm) ≪≫
        (Bicategory.associator (B := 𝓑) (𝟙 a) q₁ (𝟙 s)).symm ≪≫
        Bicategory.whiskerRightIso (B := 𝓑)
          ((Bicategory.leftUnitor (B := 𝓑) q₁) ≪≫
            ((Bicategory.leftUnitor (B := 𝓑) q₀) ≪≫ γ)) (𝟙 s) ≪≫
        Bicategory.associator (B := 𝓑) i h (𝟙 s)) ≪≫
        Bicategory.whiskerLeftIso (B := 𝓑) i (Bicategory.rightUnitor (B := 𝓑) h) := by
  intro q₁
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Category.assoc]
  bicategory

/-- Compatibility of the left unitor and right unitor with pasting a square
whose right edge is an identity. -/
theorem bicategory_leftUnitor_paste_compat
    {𝓑 : Type (u + 2)} [Bicategory 𝓑] {a b c d : 𝓑}
    {g₀ : a ⟶ b} {p₀ : b ⟶ c} {i₀ : a ⟶ d} {h₀ : d ⟶ c}
    (γ₀ : g₀ ≫ p₀ ≅ i₀ ≫ h₀) :
    Bicategory.whiskerRightIso (B := 𝓑) (Bicategory.leftUnitor (B := 𝓑) g₀) p₀ ≪≫ γ₀ =
      (Bicategory.associator (B := 𝓑) (𝟙 a) g₀ p₀ ≪≫
        Bicategory.whiskerLeftIso (B := 𝓑) (𝟙 a)
          ((Bicategory.rightUnitor (B := 𝓑) (g₀ ≫ p₀)).symm) ≪≫
        (Bicategory.associator (B := 𝓑) (𝟙 a) (g₀ ≫ p₀) (𝟙 c)).symm ≪≫
        Bicategory.whiskerRightIso (B := 𝓑)
          ((Bicategory.leftUnitor (B := 𝓑) (g₀ ≫ p₀)) ≪≫ γ₀) (𝟙 c) ≪≫
        Bicategory.associator (B := 𝓑) i₀ h₀ (𝟙 c)) ≪≫
        Bicategory.whiskerLeftIso (B := 𝓑) i₀ (Bicategory.rightUnitor (B := 𝓑) h₀) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Category.assoc]
  bicategory

/-- The model isomorphism for the base-changed cotangent objects followed by
the base-changed obstruction equals the descent of the outer square followed by
the conormal truncation. -/
theorem squareZeroBaseChangedObstruction_eq_descent
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (C : RelativeDmCotangentPresentation (X := twoFibreProductStack p h')
      (S := schemeStack T') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (C₀ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) (g ≫ p))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (Modules (twoFibreProductStack p h'))]
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))] :
    (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose.hom ≫
        squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A C B =
      (RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T)
          (S' := schemeStack T') hX (SchemeDM T) hS (SchemeDM T').isAlgebraicStack
          p (schemeStackMap i) g h' γ A B).val ≫
        (schemeCotangentPresentationIso i B).inv ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
        (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
          (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom := by
  classical
  let hT : IsDeligneMumford (schemeStack T) := SchemeDM T
  let hT' : IsDeligneMumford (schemeStack T') := SchemeDM T'
  let Y : StackInGroupoids.{u} := twoFibreProductStack p h'
  let hY : IsDeligneMumford Y :=
    (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp h').1
  let q : StackInGroupoids.Hom Y (schemeStack T') :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
  let r : StackInGroupoids.Hom Y X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h'
  let t := squareZeroBaseChangedPoint (X := X) (S := S) i p g h' γ
  let L := A.cotangentObject hX hS
  let G := dmStackDerivedPullback (X := Y) (X' := schemeStack T) t.1 hY hT
  let D := RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T) (S' := schemeStack T')
    hX hT hS hT'.isAlgebraicStack p (schemeStackMap i) g h' γ A B
  let isoB := schemeCotangentPresentationIso i B
  let tail :=
    (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) hT hT') ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
  change (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose.hom ≫
      squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A C B =
      D.val ≫ (isoB.inv ≫ tail)
  let e_bc := (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose
  have he_bc := (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose_spec
  let hid : (schemeStack T').toSchPseudofunctor ⟶ (schemeStack T').toSchPseudofunctor :=
    𝟙 (schemeStack T').toSchPseudofunctor
  let cellT : t.1 ≫ q ≅ (schemeStackMap i) ≫ hid :=
    t.2.2 ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap i)).symm
  let bc := RelativeDmCotangentDescent (X := X) (S := S) (X' := Y) (S' := schemeStack T')
      hX hY hS hT'.isAlgebraicStack p q r h'
      (twoFibreProductComm.{u, u + 1} p h') A C
  let isoC := dmCotangentPresentationIso hY hT' q C
  let DY := RelativeDmCotangentDescent (X := Y) (S := schemeStack T')
      (X' := schemeStack T) (S' := schemeStack T')
      hY hT hT'.isAlgebraicStack hT'.isAlgebraicStack q (schemeStackMap i) t.1 hid cellT C B
  have hdm : dmSquareZeroCotangentMap (X := Y) (S := schemeStack T') hY hT'
      i q t.1 hid cellT C B =
      G.map isoC.hom ≫ DY.val ≫ isoB.inv := by
    rw [dmSquareZeroCotangentMap_def]
  have hobs : squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A C B =
      (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS i p hp g h' γ A C).2 ≫
        dmSquareZeroCotangentMap (X := Y) (S := schemeStack T') hY hT'
          i q t.1 hid cellT C B ≫ tail := by
    rfl
  have hcancel : G.map (bc.val ≫ isoC.inv) ≫ G.map isoC.hom = G.map bc.val := by
    rw [Functor.map_comp, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    simp
  have hmodel : e_bc.hom ≫
      (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS i p hp g h' γ A C).2 =
      (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
        dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
          r t.1 hX hY hT).hom.app L ≫
        G.map (bc.val ≫ isoC.inv) := by
    simpa only [L, G, bc, isoC, hid, cellT, Y, hY, q, r, t] using he_bc
  have hcomm0 : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) t.2.1 p ≪≫ γ =
      Bicategory.associator t.1 r p ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t.1
          (twoFibreProductComm.{u, u + 1} p h') ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) t.1 q h').symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) t.2.2 h' := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
      Category.assoc]
    exact squareZeroBaseChangedPoint_comm i p g h' γ
  let cellY : ((t.1 ≫ r) ≫ p) ≅ (schemeStackMap i) ≫ ((𝟙 ((schemeStack T').toSchPseudofunctor)) ≫ h') :=
    Bicategory.associator t.1 r p ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t.1
        (twoFibreProductComm.{u, u + 1} p h') ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) t.1 q h').symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (t.2.2 ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap i)).symm) h' ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) (schemeStackMap i)
        (𝟙 ((schemeStack T').toSchPseudofunctor)) h'
  have hcellCompat : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) t.2.1.symm p ≪≫
        cellY =
      γ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i)
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h').symm := by
    have h := bicategory_paste_cell_inv (𝓑 := SchPseudofunctor.{u})
      (t := t.1) (r := r) (q := q) (p := p) (h := h') (i := schemeStackMap i) (g := g)
      (twoFibreProductComm.{u, u + 1} p h') t.2.1 t.2.2 γ hcomm0
    dsimp only [cellY, cellT, hid] at h ⊢
    exact h
  let wY := RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T)
    (S' := schemeStack T') hX hT hS hT'.isAlgebraicStack p (schemeStackMap i)
    (t.1.vcomp r) (hid.vcomp h') cellY A B
  have hpasteRaw := (relativeDmCotangent_pasting
    (X := X) (S := S) (X' := Y) (S' := schemeStack T')
    (X'' := schemeStack T) (S'' := schemeStack T')
    hX hY hT hS hT'.isAlgebraicStack hT'.isAlgebraicStack
    (f := p) (f' := q) (f'' := schemeStackMap i)
    (g := r) (h := h') (g' := t.1) (h' := hid)
    (e := twoFibreProductComm.{u, u + 1} p h') (e' := cellT)
    (A := A) (B := C) (C := B)).2.1
  have hpasteY : wY.val =
      (dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
        r t.1 hX hY hT).hom.app L ≫ G.map bc.val ≫ DY.val := by
    dsimp only [wY, cellY, cellT, hid, L, G, bc, DY, Y, hY, q, r, t] at hpasteRaw ⊢
    exact hpasteRaw
  have h7a := relativeDmCotangentDescent_val_transport
    (X := X) (S := S) (X' := schemeStack T) (S' := schemeStack T')
    hX hT hS hT'.isAlgebraicStack
    (f := p) (f' := schemeStackMap i) (A := A) (A' := B)
    (g₁ := g) (g₂ := t.1.vcomp r) (h₁ := h') (h₂ := hid.vcomp h')
    (e₁ := γ) (e₂ := cellY)
    t.2.1.symm
    (Bicategory.leftUnitor (a := (schemeStack T').toSchPseudofunctor)
      (b := S.toSchPseudofunctor) h').symm
    hcellCompat
  have hwYeq : wY.val =
      (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm).inv.app L ≫ D.val := by
    simpa only [wY, D, L, hid, Y, hY, q, r, t] using h7a
  have htheta : (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
      dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
        r t.1 hX hY hT).hom.app L =
      (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm).hom.app L ≫
        (dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
          r t.1 hX hY hT).hom.app L := by
    simp only [Iso.trans_hom, NatTrans.comp_app]
  have hprod : ((dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
      dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
        r t.1 hX hY hT).hom.app L) ≫ G.map bc.val ≫ DY.val = D.val := by
    rw [htheta]
    calc
      ((dmEtaleDerivedTwoMorphism hX hT t.2.1.symm).hom.app L ≫
          (dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
            r t.1 hX hY hT).hom.app L) ≫ G.map bc.val ≫ DY.val
        = (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm).hom.app L ≫
            ((dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
              r t.1 hX hY hT).hom.app L ≫ G.map bc.val ≫ DY.val) := by
            simp only [Category.assoc]
      _ = (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm).hom.app L ≫ wY.val := by
            rw [hpasteY]
      _ = D.val := by
            rw [hwYeq, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have hrewrite :
      (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
          dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
            r t.1 hX hY hT).hom.app L ≫
        G.map (bc.val ≫ isoC.inv) ≫ G.map isoC.hom ≫ DY.val ≫ isoB.inv ≫ tail =
      (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
          dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
            r t.1 hX hY hT).hom.app L ≫
        G.map bc.val ≫ DY.val ≫ isoB.inv ≫ tail := by
    let θh := (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
      dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
        r t.1 hX hY hT).hom.app L
    calc
      θh ≫ G.map (bc.val ≫ isoC.inv) ≫ G.map isoC.hom ≫ DY.val ≫ isoB.inv ≫ tail
        = θh ≫ (G.map (bc.val ≫ isoC.inv) ≫ G.map isoC.hom) ≫ DY.val ≫ isoB.inv ≫ tail := by
            simp only [Category.assoc]
      _ = θh ≫ G.map bc.val ≫ DY.val ≫ isoB.inv ≫ tail := by
            rw [hcancel]
  calc
    e_bc.hom ≫ squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A C B
      = e_bc.hom ≫ ((squareZeroBaseChangedCotangent hX.isAlgebraicStack hS i p hp g h' γ A C).2 ≫
          (dmSquareZeroCotangentMap (X := Y) (S := schemeStack T') hY hT'
            i q t.1 hid cellT C B ≫ tail)) := by rw [hobs]
    _ = (e_bc.hom ≫ (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS i p hp g h' γ A C).2) ≫
          (dmSquareZeroCotangentMap (X := Y) (S := schemeStack T') hY hT'
            i q t.1 hid cellT C B ≫ tail) := by rw [Category.assoc]
    _ = ((dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
          dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
            r t.1 hX hY hT).hom.app L ≫ G.map (bc.val ≫ isoC.inv)) ≫
          (dmSquareZeroCotangentMap (X := Y) (S := schemeStack T') hY hT'
            i q t.1 hid cellT C B ≫ tail) := by rw [hmodel]
    _ = ((dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
          dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
            r t.1 hX hY hT).hom.app L ≫ G.map (bc.val ≫ isoC.inv)) ≫
          ((G.map isoC.hom ≫ DY.val ≫ isoB.inv) ≫ tail) := by rw [hdm]
    _ = (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
          dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
            r t.1 hX hY hT).hom.app L ≫
          G.map (bc.val ≫ isoC.inv) ≫ G.map isoC.hom ≫ DY.val ≫ isoB.inv ≫ tail := by
            simp only [Category.assoc]
    _ = (dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
          dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
            r t.1 hX hY hT).hom.app L ≫
          G.map bc.val ≫ DY.val ≫ isoB.inv ≫ tail := hrewrite
    _ = ((dmEtaleDerivedTwoMorphism hX hT t.2.1.symm ≪≫
          dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T)
            r t.1 hX hY hT).hom.app L ≫
          G.map bc.val ≫ DY.val) ≫ (isoB.inv ≫ tail) := by
            simp only [Category.assoc]
    _ = D.val ≫ (isoB.inv ≫ tail) := by rw [hprod]

/-- The composite of the identity-square test comparison and the outer test
comparison collapses to the single square with horizontal identity. -/
theorem squareZeroTestComparison_comp_eq
    {S : StackInGroupoids.{u}} {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hT : IsDeligneMumford (schemeStack T)) (hT' : IsDeligneMumford (schemeStack T'))
    (hS : IsAlgebraicStack S)
    (q0 : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : q0 ≅ schemeStackMap i ≫ h')
    (C₀ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) q0)
    (C₁ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S)
      ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ q0))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))] :
    let q1 : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
      (𝟙 (schemeStack T).toSchPseudofunctor) ≫ q0
    let γ_in : (𝟙 (schemeStack T).toSchPseudofunctor) ≫ q0 ≅
        schemeStackMap i ≫ h' :=
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q0 ≪≫ γ
    let e_comp : (𝟙 (schemeStack T).toSchPseudofunctor) ≫ q0 ≅
        q1 ≫ (𝟙 S.toSchPseudofunctor) :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q1).symm
    let comp := RelativeDmCotangentDescent (X := schemeStack T) (S := S)
      (X' := schemeStack T) (S' := S) hT hT hS hS q0 q1
      (𝟙 (schemeStack T).toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) e_comp C₀ C₁
    let e_c : (𝟙 (schemeStack T).toSchPseudofunctor) ≫ q1 ≅
        schemeStackMap i ≫ h' :=
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q1) ≪≫ γ_in
    let c := RelativeDmCotangentDescent (X := schemeStack T) (S := S)
      (X' := schemeStack T) (S' := schemeStack T') hT hT hS hT'.isAlgebraicStack
      q1 (schemeStackMap i) (𝟙 (schemeStack T).toSchPseudofunctor) h' e_c C₁ B
    let V := RelativeDmCotangentDescent (X := schemeStack T) (S := S)
      (X' := schemeStack T) (S' := schemeStack T') hT hT hS hT'.isAlgebraicStack
      q0 (schemeStackMap i) (𝟙 (schemeStack T).toSchPseudofunctor) h' γ_in C₀ B
    comp.val ≫
      (dmDerivedPullbackIdentityIso (schemeStack T) hT).inv.app
        (C₁.cotangentObject hT hS) ≫ c.val = V.val := by
  intro q1 γ_in e_comp comp e_c c V
  let cell12 : ((𝟙 (schemeStack T).toSchPseudofunctor) ≫
        (𝟙 (schemeStack T).toSchPseudofunctor)) ≫ q0 ≅
      (schemeStackMap i) ≫ (h' ≫ 𝟙 S.toSchPseudofunctor) :=
    let X₀ := (schemeStack T).toSchPseudofunctor
    let X₁ := (schemeStack T).toSchPseudofunctor
    let S₀ := S.toSchPseudofunctor
    let S₁ := S.toSchPseudofunctor
    let S₂ := (schemeStack T').toSchPseudofunctor
    let a := Bicategory.associator (a := X₁) (b := X₁) (c := X₀) (d := S₀)
      (𝟙 X₁) (𝟙 X₁) q0
    let b := Bicategory.whiskerLeftIso (a := X₁) (b := X₁) (c := S₀) (𝟙 X₁) e_comp
    let c := Bicategory.associator (a := X₁) (b := X₁) (c := S₁) (d := S₀)
      (𝟙 X₁) q1 (𝟙 S.toSchPseudofunctor)
    let d := Bicategory.whiskerRightIso (a := X₁) (b := S₁) (c := S₀) e_c
      (𝟙 S.toSchPseudofunctor)
    let qcell := Bicategory.associator (a := X₁) (b := S₂) (c := S₁) (d := S₀)
      (schemeStackMap i) h' (𝟙 S.toSchPseudofunctor)
    a.trans (b.trans (c.symm.trans (d.trans qcell)))
  let w12 := RelativeDmCotangentDescent (X := schemeStack T) (S := S)
    (X' := schemeStack T) (S' := schemeStack T') hT hT hS hT'.isAlgebraicStack
    q0 (schemeStackMap i)
    ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (𝟙 (schemeStack T).toSchPseudofunctor))
    (h' ≫ 𝟙 S.toSchPseudofunctor) cell12 C₀ B
  have h7b1 := relativeDmCotangentDescent_comp_rightId
    (X := schemeStack T) (S := S) (X' := schemeStack T) (S' := S)
    hT hT hS hS (S'' := schemeStack T') (hS'' := hT'.isAlgebraicStack)
    (f := q0) (f' := q1) (f'' := schemeStackMap i)
    (g := 𝟙 (schemeStack T).toSchPseudofunctor)
    (h := 𝟙 S.toSchPseudofunctor) (e := e_comp)
    (h' := h') (e' := e_c) (A := C₀) (B := C₁) (C := B)
  have h7b1' : comp.val ≫
      (dmDerivedPullbackIdentityIso (schemeStack T) hT).inv.app
        (C₁.cotangentObject hT hS) ≫ c.val =
      (dmEtaleDerivedTwoMorphism hT hT (Bicategory.leftUnitor
        (a := (schemeStack T).toSchPseudofunctor)
        (b := (schemeStack T).toSchPseudofunctor)
        (𝟙 (schemeStack T).toSchPseudofunctor))).inv.app
        (C₀.cotangentObject hT hS) ≫ w12.val := by
    dsimp only [comp, c, w12, cell12, e_comp, e_c, γ_in] at h7b1 ⊢
    exact h7b1
  have hcell1 : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
          (a := (schemeStack T).toSchPseudofunctor)
          (b := (schemeStack T).toSchPseudofunctor)
          (𝟙 (schemeStack T).toSchPseudofunctor)) q0 ≪≫ γ_in =
      cell12 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
        (schemeStackMap i) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h') := by
    simpa only [cell12, e_comp, e_c, γ_in] using
      bicategory_unit_paste_cell (𝓑 := SchPseudofunctor.{u})
        (a := (schemeStack T).toSchPseudofunctor) (s := S.toSchPseudofunctor)
        (d := (schemeStack T').toSchPseudofunctor)
        (q₀ := q0) (i := schemeStackMap i) (h := h') γ
  have h7a1 := relativeDmCotangentDescent_val_transport
    (X := schemeStack T) (S := S) (X' := schemeStack T) (S' := schemeStack T')
    hT hT hS hT'.isAlgebraicStack
    (f := q0) (f' := schemeStackMap i) (A := C₀) (A' := B)
    (g₁ := (𝟙 (schemeStack T).toSchPseudofunctor) ≫ (𝟙 (schemeStack T).toSchPseudofunctor))
    (g₂ := 𝟙 (schemeStack T).toSchPseudofunctor)
    (h₁ := h' ≫ 𝟙 S.toSchPseudofunctor) (h₂ := h')
    (e₁ := cell12) (e₂ := γ_in)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
      (a := (schemeStack T).toSchPseudofunctor)
      (b := (schemeStack T).toSchPseudofunctor)
      (𝟙 (schemeStack T).toSchPseudofunctor))
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h') hcell1
  have h7a1' : V.val =
      (dmEtaleDerivedTwoMorphism hT hT (Bicategory.leftUnitor
        (a := (schemeStack T).toSchPseudofunctor)
        (b := (schemeStack T).toSchPseudofunctor)
        (𝟙 (schemeStack T).toSchPseudofunctor))).inv.app
        (C₀.cotangentObject hT hS) ≫ w12.val := by
    dsimp only [V, w12, cell12, γ_in, q1] at h7a1 ⊢
    exact h7a1
  exact h7b1'.trans h7a1'.symm

/-- Composing the base-changed outer square with the identity square at the
closed scheme collapses to the outer square. -/
theorem squareZeroBaseChangedOuter_comp_eq
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hT : IsDeligneMumford (schemeStack T)) (hT' : IsDeligneMumford (schemeStack T'))
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (C₀ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) (g ≫ p))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))] :
    let q0 : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor := g ≫ p
    let γ_in : (𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p) ≅
        schemeStackMap i ≫ h' :=
      Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ
    let e0 : g ≫ p ≅ q0 ≫ 𝟙 S.toSchPseudofunctor :=
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q0).symm
    let d0 := RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T) (S' := S)
      hX hT hS hS p q0 g (𝟙 S.toSchPseudofunctor) e0 A C₀
    let V := RelativeDmCotangentDescent (X := schemeStack T) (S := S)
      (X' := schemeStack T) (S' := schemeStack T') hT hT hS hT'.isAlgebraicStack
      q0 (schemeStackMap i) (𝟙 (schemeStack T).toSchPseudofunctor) h' γ_in C₀ B
    let D := RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T)
      (S' := schemeStack T') hX hT hS hT'.isAlgebraicStack p (schemeStackMap i) g h' γ A B
    d0.val ≫
      (dmDerivedPullbackIdentityIso (schemeStack T) hT).inv.app
        (C₀.cotangentObject hT hS) ≫ V.val = D.val := by
  intro q0 γ_in e0 d0 V D
  let cellB : ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ g) ≫ p ≅
      (schemeStackMap i) ≫ (h' ≫ 𝟙 S.toSchPseudofunctor) :=
    let X₀ := X.toSchPseudofunctor
    let X₁ := (schemeStack T).toSchPseudofunctor
    let S₀ := S.toSchPseudofunctor
    let S₁ := S.toSchPseudofunctor
    let S₂ := (schemeStack T').toSchPseudofunctor
    let a := Bicategory.associator (a := X₁) (b := X₁) (c := X₀) (d := S₀)
      (𝟙 X₁) g p
    let b := Bicategory.whiskerLeftIso (a := X₁) (b := X₁) (c := S₀) (𝟙 X₁) e0
    let c := Bicategory.associator (a := X₁) (b := X₁) (c := S₁) (d := S₀)
      (𝟙 X₁) q0 (𝟙 S.toSchPseudofunctor)
    let d := Bicategory.whiskerRightIso (a := X₁) (b := S₁) (c := S₀) γ_in
      (𝟙 S.toSchPseudofunctor)
    let qcell := Bicategory.associator (a := X₁) (b := S₂) (c := S₁) (d := S₀)
      (schemeStackMap i) h' (𝟙 S.toSchPseudofunctor)
    a.trans (b.trans (c.symm.trans (d.trans qcell)))
  let w := RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T)
    (S' := schemeStack T') hX hT hS hT'.isAlgebraicStack
    p (schemeStackMap i) ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ g)
    (h' ≫ 𝟙 S.toSchPseudofunctor) cellB A B
  have h7b := relativeDmCotangentDescent_comp_rightId
    (X := X) (S := S) (X' := schemeStack T) (S' := S)
    hX hT hS hS (S'' := schemeStack T') (hS'' := hT'.isAlgebraicStack)
    (f := p) (f' := q0) (f'' := schemeStackMap i)
    (g := g) (h := 𝟙 S.toSchPseudofunctor) (e := e0)
    (h' := h') (e' := γ_in) (A := A) (B := C₀) (C := B)
  have h7b' : d0.val ≫
      (dmDerivedPullbackIdentityIso (schemeStack T) hT).inv.app
        (C₀.cotangentObject hT hS) ≫ V.val =
      (dmEtaleDerivedTwoMorphism hX hT (Bicategory.leftUnitor
        (a := (schemeStack T).toSchPseudofunctor)
        (b := X.toSchPseudofunctor) g)).inv.app
        (A.cotangentObject hX hS) ≫ w.val := by
    dsimp only [d0, V, w, cellB, e0, γ_in, q0] at h7b ⊢
    exact h7b
  have hcellCompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
            (a := (schemeStack T).toSchPseudofunctor)
            (b := X.toSchPseudofunctor) g) p ≪≫ γ =
        cellB ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (schemeStackMap i) (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h') := by
    simpa only [cellB, e0, γ_in] using
      bicategory_leftUnitor_paste_compat (𝓑 := SchPseudofunctor.{u})
        (g₀ := g) (p₀ := p) (i₀ := schemeStackMap i) (h₀ := h') γ
  have h7a := relativeDmCotangentDescent_val_transport
    (X := X) (S := S) (X' := schemeStack T) (S' := schemeStack T')
    hX hT hS hT'.isAlgebraicStack
    (f := p) (f' := schemeStackMap i) (A := A) (A' := B)
    (g₁ := (𝟙 (schemeStack T).toSchPseudofunctor) ≫ g) (g₂ := g)
    (h₁ := h' ≫ 𝟙 S.toSchPseudofunctor) (h₂ := h')
    (e₁ := cellB) (e₂ := γ)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u})
      (a := (schemeStack T).toSchPseudofunctor)
      (b := X.toSchPseudofunctor) g)
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h') hcellCompat
  have h7a' : D.val =
      (dmEtaleDerivedTwoMorphism hX hT (Bicategory.leftUnitor
        (a := (schemeStack T).toSchPseudofunctor)
        (b := X.toSchPseudofunctor) g)).inv.app
        (A.cotangentObject hX hS) ≫ w.val := by
    dsimp only [D, w, cellB, γ_in, q0] at h7a ⊢
    exact h7a
  exact h7b'.trans h7a'.symm

/-- Associativity replacement of a two-factor prefix inside a composite. -/
theorem category_comp_assoc_replace_two
    {C : Type*} [Category C] {A B D E F : C}
    (a : A ⟶ B) (e : B ⟶ D) (r : D ⟶ E) (tail : E ⟶ F) {k : B ⟶ E}
    (h : e ≫ r = k) :
    a ≫ e ≫ r ≫ tail = a ≫ k ≫ tail := by
  calc
    a ≫ e ≫ r ≫ tail = a ≫ ((e ≫ r) ≫ tail) := by simp only [Category.assoc]
    _ = a ≫ (k ≫ tail) := by rw [h]
    _ = a ≫ k ≫ tail := by simp only [Category.assoc]

/-- Associativity replacement of a three-factor middle block in a seven-factor composite. -/
theorem category_comp_assoc_replace_mid
    {C : Type*} [Category C] {A B C₁ D E F G H : C}
    (a : A ⟶ B) (b : B ⟶ C₁) (e : C₁ ⟶ D) (r₁ : D ⟶ E) (r₂ : E ⟶ F)
    (t₁ : F ⟶ G) (t₂ : G ⟶ H) {k : C₁ ⟶ F}
    (h : e ≫ r₁ ≫ r₂ = k) :
    a ≫ b ≫ e ≫ r₁ ≫ r₂ ≫ t₁ ≫ t₂ = a ≫ b ≫ k ≫ t₁ ≫ t₂ := by
  calc
    a ≫ b ≫ e ≫ r₁ ≫ r₂ ≫ t₁ ≫ t₂
      = a ≫ b ≫ ((e ≫ r₁ ≫ r₂) ≫ (t₁ ≫ t₂)) := by simp only [Category.assoc]
    _ = a ≫ b ≫ (k ≫ (t₁ ≫ t₂)) := by rw [h]
    _ = a ≫ b ≫ k ≫ t₁ ≫ t₂ := by simp only [Category.assoc]

/-- Associativity replacement of a three-factor prefix inside a composite with a two-factor suffix. -/
theorem category_comp_assoc_replace_prefix
    {C : Type*} [Category C] {A B D E G H : C}
    (a : A ⟶ B) (b : B ⟶ D) (e : D ⟶ E) (t₁ : E ⟶ G) (t₂ : G ⟶ H)
    {k : A ⟶ E}
    (h : a ≫ b ≫ e = k) :
    a ≫ b ≫ e ≫ t₁ ≫ t₂ = k ≫ t₁ ≫ t₂ := by
  calc
    a ≫ b ≫ e ≫ t₁ ≫ t₂ = (a ≫ b ≫ e) ≫ (t₁ ≫ t₂) := by simp only [Category.assoc]
    _ = k ≫ (t₁ ≫ t₂) := by rw [h]
    _ = k ≫ t₁ ≫ t₂ := by simp only [Category.assoc]

/-- Final associativity rearrangement for the base-changed obstruction comparison. -/
theorem category_final_assoc
    {C : Type*} [Category C]
    {A B0 B1 B2 B3 B4 B5 B6 Y : C}
    {a : A ⟶ B0} {e : B0 ⟶ B1} {obs : B1 ⟶ B6}
    {r : B1 ⟶ B2} {u1 : B2 ⟶ B3} {cc : B3 ⟶ B4}
    {iso : B4 ⟶ B5} {tail : B5 ⟶ B6}
    {u0 : B0 ⟶ Y} {comp : Y ⟶ B2} {V : Y ⟶ B4} {D : A ⟶ B4}
    (hobs : obs = r ≫ u1 ≫ cc ≫ iso ≫ tail)
    (he : e ≫ r = u0 ≫ comp)
    (hV : comp ≫ u1 ≫ cc = V)
    (hkey2 : a ≫ u0 ≫ V = D) :
    a ≫ e ≫ obs = D ≫ iso ≫ tail := by
  calc
    a ≫ e ≫ obs = a ≫ e ≫ r ≫ u1 ≫ cc ≫ iso ≫ tail := by rw [hobs]
    _ = a ≫ (u0 ≫ comp) ≫ u1 ≫ cc ≫ iso ≫ tail := by
          exact category_comp_assoc_replace_two _ _ _ _ he
    _ = a ≫ u0 ≫ comp ≫ u1 ≫ cc ≫ iso ≫ tail := by
          exact congrArg (fun z => a ≫ z) (Category.assoc _ _ _)
    _ = a ≫ u0 ≫ V ≫ iso ≫ tail := by
          exact category_comp_assoc_replace_mid _ _ _ _ _ _ _ hV
    _ = D ≫ iso ≫ tail := by
          exact category_comp_assoc_replace_prefix _ _ _ _ _ hkey2

/-- Flatten a left-associated composite of a composite with a tail. -/
theorem category_comp_assoc_flatten
    {C : Type*} [Category C] {A B D E F : C}
    (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ E) (tail : E ⟶ F) :
    (a ≫ b ≫ c) ≫ tail = a ≫ b ≫ c ≫ tail := by
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding of the obstruction class in terms of the test comparison and the
conormal truncation. -/
theorem squareZeroObstructionClass_unfold
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : StackInGroupoids.Hom X S)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (g ≫ p))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))] :
    squareZeroObstructionClass hX hS i hi p g h' γ A C B =
      (squareZeroCotangentComparison hX hS i p g h' γ A C B).2 ≫
        (schemeCotangentPresentationIso i B).inv ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (dmEtaleCotangentComplex (schemeStackMap i)
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T'))) ≫
        (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
          (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Unfolding of the second component of the test cotangent comparison. -/
theorem squareZeroCotangentComparison_snd_eq
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (g ≫ p))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)))] :
    (squareZeroCotangentComparison hX hS i p g h' γ A C B).2 =
      (squareZeroTestCotangentPullback hX hS p g A C).2 ≫
      (dmDerivedPullbackIdentityIso (schemeStack T)
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))).inv.app
        (RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (S := S)
          (f := g ≫ p)
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS C) ≫
      (RelativeDmCotangentDescent (X := schemeStack T) (S := S)
        (X' := schemeStack T) (S' := schemeStack T')
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T')).isAlgebraicStack
        (g ≫ p) (schemeStackMap i) (𝟙 (schemeStack T).toSchPseudofunctor) h'
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ) C B).val := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Expanded form of the obstruction class as a composite of the test source
comparison, the outer descent comparison and the conormal truncation. -/
theorem squareZeroObstructionClass_component
    {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (C₀ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) (g ≫ p))
    (C₁ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S)
      ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p)))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))] :
    squareZeroObstructionClass (SchemeDM T).isAlgebraicStack hS i hi (g ≫ p)
        (𝟙 (schemeStack T).toSchPseudofunctor) h'
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ) C₀ C₁ B =
      (squareZeroTestCotangentPullback (SchemeDM T).isAlgebraicStack hS (g ≫ p)
        (𝟙 (schemeStack T).toSchPseudofunctor) C₀ C₁).2 ≫
      (dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).inv.app
        (RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (S := S)
          (f := (𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p))
          (SchemeDM T) hS C₁) ≫
      (RelativeDmCotangentDescent (X := schemeStack T) (S := S)
        (X' := schemeStack T) (S' := schemeStack T')
        (SchemeDM T) (SchemeDM T) hS (SchemeDM T').isAlgebraicStack
        ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p)) (schemeStackMap i)
        (𝟙 (schemeStack T).toSchPseudofunctor) h'
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{u})
          ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p))) ≪≫
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ))
        C₁ B).val ≫
      (schemeCotangentPresentationIso i B).inv ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom := by
  have hcmp := squareZeroCotangentComparison_snd_eq
    (X := schemeStack T) (S := S) (T := T) (T' := T')
    (hX := (SchemeDM T).isAlgebraicStack) (hS := hS) i (g ≫ p)
    (𝟙 (schemeStack T).toSchPseudofunctor) h' (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ) C₀ C₁ B
  have hcmp' := congrArg (fun z => z ≫
    ((schemeCotangentPresentationIso i B).inv ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom)) hcmp
  unfold squareZeroObstructionClass
  dsimp only
  exact hcmp'.trans (by simp only [Category.assoc])
/-- The test obstruction class equals the descent of the outer square followed by
the conormal truncation on any isomorphism compatible with the test source. -/
theorem squareZeroObstructionClass_eq_descent
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (C₀ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) (g ≫ p))
    (C₁ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S)
      ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p)))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    (e_real : RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (S := S) (f := g ≫ p) (SchemeDM T) hS C₀ ≅
      (squareZeroTestCotangentPullback (SchemeDM T).isAlgebraicStack hS
        (g ≫ p) (𝟙 (schemeStack T).toSchPseudofunctor) C₀ C₁).1)
    (he_real : e_real.hom ≫
        (squareZeroTestCotangentPullback (SchemeDM T).isAlgebraicStack hS
          (g ≫ p) (𝟙 (schemeStack T).toSchPseudofunctor) C₀ C₁).2 =
      (dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).inv.app
          (RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (S := S) (f := g ≫ p) (SchemeDM T) hS C₀) ≫
        (RelativeDmCotangentDescent (X := schemeStack T) (S := S)
          (X' := schemeStack T) (S' := S) (SchemeDM T) (SchemeDM T) hS hS (g ≫ p)
          ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p))
          (𝟙 (schemeStack T).toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
            ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p))).symm C₀ C₁).val) :
    (RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T) (S' := S)
        hX (SchemeDM T) hS hS p (g ≫ p) g (𝟙 S.toSchPseudofunctor)
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A C₀).val ≫
      e_real.hom ≫
      squareZeroObstructionClass (SchemeDM T).isAlgebraicStack hS i hi
        (g ≫ p) (𝟙 (schemeStack T).toSchPseudofunctor) h'
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ)
        C₀ C₁ B =
    (RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T)
        (S' := schemeStack T') hX (SchemeDM T) hS (SchemeDM T').isAlgebraicStack
        p (schemeStackMap i) g h' γ A B).val ≫
      (schemeCotangentPresentationIso i B).inv ≫
      (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom := by
  classical
  let q0 : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor := g ≫ p
  let q1 : (schemeStack T).toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
    (𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p)
  let γ_in : (𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p) ≅
      schemeStackMap i ≫ h' :=
    Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ
  let R := squareZeroTestCotangentPullback (SchemeDM T).isAlgebraicStack hS (g ≫ p)
    (𝟙 (schemeStack T).toSchPseudofunctor) C₀ C₁
  let e_comp : (𝟙 (schemeStack T).toSchPseudofunctor) ≫ q0 ≅
      q1 ≫ (𝟙 S.toSchPseudofunctor) :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q1).symm
  let comp := RelativeDmCotangentDescent (X := schemeStack T) (S := S)
    (X' := schemeStack T) (S' := S)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS hS q0 q1
    (𝟙 (schemeStack T).toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) e_comp C₀ C₁
  let e_c : (𝟙 (schemeStack T).toSchPseudofunctor) ≫ q1 ≅
      schemeStackMap i ≫ h' :=
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) q1) ≪≫ γ_in
  let c := RelativeDmCotangentDescent (X := schemeStack T) (S := S)
    (X' := schemeStack T) (S' := schemeStack T')
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T')).isAlgebraicStack
    ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p)) (schemeStackMap i)
    (𝟙 (schemeStack T).toSchPseudofunctor) h'
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{u})
      ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p))) ≪≫
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ))
    C₁ B
  let V := RelativeDmCotangentDescent (X := schemeStack T) (S := S)
    (X' := schemeStack T) (S' := schemeStack T')
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T')).isAlgebraicStack
    q0 (schemeStackMap i) (𝟙 (schemeStack T).toSchPseudofunctor) h' γ_in C₀ B
  let D := RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T)
    (S' := schemeStack T') hX
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T')).isAlgebraicStack
    p (schemeStackMap i) g h' γ A B
  let e0 : g ≫ p ≅ q0 ≫ 𝟙 S.toSchPseudofunctor :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q0).symm
  let d0 := RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T) (S' := S)
    hX (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS hS p q0 g
    (𝟙 S.toSchPseudofunctor) e0 A C₀
  let isoB := schemeCotangentPresentationIso i B
  let tail :=
    (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
      (cotangentSquareZeroQuotientTruncation (EtaleStructureMap i)
        (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
  let τ := isoB.inv ≫ tail
  let uC₀ := (dmDerivedPullbackIdentityIso (schemeStack T)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))).inv.app
    (RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (S := S)
      (f := g ≫ p)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS C₀)
  let uC₁ := (dmDerivedPullbackIdentityIso (schemeStack T)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))).inv.app
    (RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (S := S)
      (f := (𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)) hS C₁)
  change d0.val ≫ e_real.hom ≫
      squareZeroObstructionClass (SchemeDM T).isAlgebraicStack hS i hi (g ≫ p)
        (𝟙 (schemeStack T).toSchPseudofunctor) h' γ_in C₀ C₁ B =
    D.val ≫ τ
  have hV : comp.val ≫ uC₁ ≫ c.val = V.val := by
    exact squareZeroTestComparison_comp_eq (S := S) (T := T) (T' := T') i
      (SchemeDM T) (SchemeDM T') hS q0 h' γ C₀ C₁ B
  have hkey2 : d0.val ≫ uC₀ ≫ V.val = D.val := by
    exact squareZeroBaseChangedOuter_comp_eq hX hS p hp A i
      (SchemeDM T) (SchemeDM T') g h' γ C₀ B
  have hobsR : squareZeroObstructionClass (SchemeDM T).isAlgebraicStack hS i hi (g ≫ p)
        (𝟙 (schemeStack T).toSchPseudofunctor) h' γ_in C₀ C₁ B =
      R.2 ≫ uC₁ ≫ c.val ≫ isoB.inv ≫ tail := by
    have h := squareZeroObstructionClass_component hS p i hi g h' γ C₀ C₁ B
    dsimp only [R, c, isoB, tail, γ_in, uC₁] at h ⊢
    exact h
  have he_real' : e_real.hom ≫ R.2 = uC₀ ≫ comp.val := by
    dsimp only [R, comp, e_comp, q0, q1, γ_in, uC₀] at he_real ⊢
    exact he_real
  have hkey : d0.val ≫ uC₀ ≫ comp.val ≫ uC₁ ≫ c.val = D.val := by
    rw [hV]
    exact hkey2
  exact category_final_assoc (C := DerivedCategory (Modules (schemeStack T)))
    (a := d0.val) (e := e_real.hom)
    (obs := squareZeroObstructionClass (SchemeDM T).isAlgebraicStack hS i hi (g ≫ p)
      (𝟙 (schemeStack T).toSchPseudofunctor) h' γ_in C₀ C₁ B)
    (r := R.2) (u1 := uC₁) (cc := c.val) (iso := isoB.inv) (tail := tail)
    (u0 := uC₀) (comp := comp.val) (V := V.val) (D := D.val)
    hobsR he_real' hV hkey2

/-- The base-changed obstruction model and the test lifting obstruction coincide
under an isomorphism compatible with the test source comparison. -/
theorem squareZeroBaseChangedObstruction_eq_obstructionClass
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (C : RelativeDmCotangentPresentation (X := twoFibreProductStack p h')
      (S := schemeStack T') (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'))
    (C₀ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S) (g ≫ p))
    (C₁ : RelativeDmCotangentPresentation (X := schemeStack T) (S := S)
      ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p)))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (Modules (twoFibreProductStack p h'))]
    [HasDerivedCategory.{u + 1} (Modules (schemeStack T))]
    (e_real : RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (S := S) (f := g ≫ p) (SchemeDM T) hS C₀ ≅
      (squareZeroTestCotangentPullback (SchemeDM T).isAlgebraicStack hS
        (g ≫ p) (𝟙 (schemeStack T).toSchPseudofunctor) C₀ C₁).1)
    (he_real : e_real.hom ≫
        (squareZeroTestCotangentPullback (SchemeDM T).isAlgebraicStack hS
          (g ≫ p) (𝟙 (schemeStack T).toSchPseudofunctor) C₀ C₁).2 =
      (dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).inv.app
          (RelativeDmCotangentPresentation.cotangentObject (X := schemeStack T) (S := S) (f := g ≫ p) (SchemeDM T) hS C₀) ≫
        (RelativeDmCotangentDescent (X := schemeStack T) (S := S)
          (X' := schemeStack T) (S' := S) (SchemeDM T) (SchemeDM T) hS hS (g ≫ p)
          ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p))
          (𝟙 (schemeStack T).toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u})
            ((𝟙 (schemeStack T).toSchPseudofunctor) ≫ (g ≫ p))).symm C₀ C₁).val) :
    (bfSquareZeroCotangentModel hX hS i p hp g h' γ A C).choose.hom ≫
        squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A C B =
      (RelativeDmCotangentDescent (X := X) (S := S) (X' := schemeStack T) (S' := S)
          hX (SchemeDM T) hS hS p (g ≫ p) g (𝟙 S.toSchPseudofunctor)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A C₀).val ≫
        e_real.hom ≫
        squareZeroObstructionClass (SchemeDM T).isAlgebraicStack hS i hi
          (g ≫ p) (𝟙 (schemeStack T).toSchPseudofunctor) h'
          (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ)
          C₀ C₁ B := by
  have hA := squareZeroBaseChangedObstruction_eq_descent hX hS p hp A i hi g h' γ C C₀ B
  have hB := squareZeroObstructionClass_eq_descent hX hS p hp A i hi g h' γ C₀ C₁ B e_real he_real
  exact hA.trans hB.symm

end HodgeAtoms.Stack
