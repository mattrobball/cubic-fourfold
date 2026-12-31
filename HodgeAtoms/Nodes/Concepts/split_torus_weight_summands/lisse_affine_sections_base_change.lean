module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.chart_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_of_comp
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.thickening_map
public import StacksFrontier.AlgebraicGeometry.Topologies.CartesianFlatAffineSite
public import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentation.Sheafify
public import StacksFrontier.CategoryTheory.Sites.Modules.UniverseLiftCartesian
public import StacksFrontier.CategoryTheory.Sites.Modules.UniverseLiftSheaf
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoefficientChange

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans IsMulCommutative
open HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- Transparent form of the affine chart scheme functor. -/
noncomputable abbrev affineChartSchemeFunctor (Z : StackInGroupoids.{u}) :
    AffineSchemeChart Z ⥤ Scheme.{u} where
  obj := affineChartScheme
  map := chartSchemeMap
  map_id X := by
    apply Functor.map_injective AlgSpace.ofScheme
    rw [ofScheme_map_chartSchemeMap]
    have hφid : EtaleSiteHom.φ ((affineChartInclusion Z).map (𝟙 X)) = 𝟙 X.1.V := rfl
    rw [hφid, AlgSpace.ofScheme.map_id]
    have hcancel : (chartIso X).inv ≫ (chartIso X).hom =
        𝟙 (AlgSpace.ofScheme.obj (affineChartScheme X)) := (chartIso X).inv_hom_id
    simp
  map_comp := fun {X Y W} f g => by
    apply Functor.map_injective AlgSpace.ofScheme
    rw [ofScheme_map_chartSchemeMap]
    simp only [Functor.map_comp]
    rw [ofScheme_map_chartSchemeMap, ofScheme_map_chartSchemeMap, EtaleSiteHom.comp_φ]
    have hcancel : (chartIso Y).hom ≫ (chartIso Y).inv = 𝟙 Y.1.V :=
      (chartIso Y).hom_inv_id
    simp

noncomputable def affineChartPresheafIso {Z : StackInGroupoids.{u}} (X : AffineSchemeChart Z) :
    X.1.V.obj ≅ yoneda.obj (affineChartScheme X) :=
  let e := chartIso X
  { hom := e.hom.hom
    inv := e.inv.hom
    hom_inv_id := congrArg (fun k : X.1.V ⟶ X.1.V => k.hom) e.hom_inv_id
    inv_hom_id := congrArg (fun k : AlgSpace.ofScheme.obj (affineChartScheme X) ⟶
      AlgSpace.ofScheme.obj (affineChartScheme X) => k.hom) e.inv_hom_id }

noncomputable def ringEquivΓ (Z : StackInGroupoids.{u})
    (Y : (AffineSchemeChart Z)ᵒᵖ) :
    ↑((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).obj Y) ≃+*
      ↑((chartRestrictedRings Z).obj Y) :=
  (globalFunctionsEquivOfIso (affineChartPresheafIso (unop Y))).symm

noncomputable def ringEquivRestr (Z : StackInGroupoids.{u})
    (Y : (AffineSchemeChart Z)ᵒᵖ) :
    ↑((chartRestrictedRings Z ⋙ forget₂ CommRingCat RingCat).obj Y) ≃+*
      ↑((chartRestrictedRingSheaf Z).obj.obj Y) :=
  ((((chartRestrictedRingSheafObjIso Z).symm).app Y)).ringCatIsoToRingEquiv

noncomputable def ringEquivLift (Z : StackInGroupoids.{u})
    (Y : (AffineSchemeChart Z)ᵒᵖ) :
    ↑((chartRestrictedRingSheaf Z).obj.obj Y) ≃+*
      ↑((chartLiftedRingSheaf Z).obj.obj Y) :=
  ((((sheafToPresheaf (chartTopology Z) RingCat.{u+1}).mapIso
      (chartRestrictedRingSheafIsoLifted Z)).app Y)).ringCatIsoToRingEquiv

noncomputable def ringEquiv (Z : StackInGroupoids.{u})
    (Y : (AffineSchemeChart Z)ᵒᵖ) :
    ↑((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).obj Y) ≃+*
      ↑((chartLiftedRingSheaf Z).obj.obj Y) :=
  (ringEquivΓ Z Y).trans ((ringEquivRestr Z Y).trans (ringEquivLift Z Y))

lemma ringEquivΓ_naturality (Z : StackInGroupoids.{u}) {Y Y' : (AffineSchemeChart Z)ᵒᵖ}
    (f : Y ⟶ Y')
    (x : ↑((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).obj Y)) :
    (ringEquivΓ Z Y') (((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).map f).hom x) =
      ((chartRestrictedRings Z ⋙ forget₂ CommRingCat RingCat).map f).hom ((ringEquivΓ Z Y) x) := by
  let g : unop Y' ⟶ unop Y := f.unop
  let φ : (unop Y').1.V.obj ⟶ (unop Y).1.V.obj :=
    (EtaleSiteHom.φ ((affineChartInclusion Z).map g)).hom
  have hg : yoneda.map (chartSchemeMap g) =
      (affineChartPresheafIso (unop Y')).inv ≫ φ ≫ (affineChartPresheafIso (unop Y)).hom := by
    have h := congrArg (fun k : AlgSpace.ofScheme.obj (affineChartScheme (unop Y')) ⟶
        AlgSpace.ofScheme.obj (affineChartScheme (unop Y)) => k.hom)
      (ofScheme_map_chartSchemeMap (Z := Z) g)
    simpa [φ, affineChartPresheafIso, AlgSpace.ofScheme_map_hom, AlgSpace.ofScheme_obj_obj] using h
  have hL : ((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).map f).hom x =
      (chartSchemeMap g).appTop.hom x := by
    change (Scheme.Γ.map (((affineChartSchemeFunctor Z).map g).op)).hom x = _
    rw [Scheme.Γ_map]
    rfl
  have hR : ((chartRestrictedRings Z ⋙ forget₂ CommRingCat RingCat).map f).hom
        ((globalFunctionsEquivOfIso (affineChartPresheafIso (unop Y))).symm x) =
      (globalFunctionsMap φ) ((globalFunctionsEquivOfIso (affineChartPresheafIso (unop Y))).symm x) := by
    change (globalFunctionsMap (EtaleSiteHom.φ ((affineChartInclusion Z).map g)).hom) _ = _
    rfl
  unfold ringEquivΓ
  apply (globalFunctionsEquivOfIso (affineChartPresheafIso (unop Y'))).injective
  erw [RingEquiv.apply_symm_apply]
  erw [hR]
  rw [globalFunctionsEquivOfIso_naturality (eW := affineChartPresheafIso (unop Y'))
    (eV := affineChartPresheafIso (unop Y)) (φ := φ) (g := chartSchemeMap g) hg
    ((globalFunctionsEquivOfIso (affineChartPresheafIso (unop Y))).symm x)]
  erw [RingEquiv.apply_symm_apply]
  exact hL

lemma ringEquivRestr_naturality (Z : StackInGroupoids.{u}) {Y Y' : (AffineSchemeChart Z)ᵒᵖ}
    (f : Y ⟶ Y')
    (x : ↑((chartRestrictedRings Z ⋙ forget₂ CommRingCat RingCat).obj Y)) :
    (ringEquivRestr Z Y') (((chartRestrictedRings Z ⋙ forget₂ CommRingCat RingCat).map f).hom x) =
      ((chartRestrictedRingSheaf Z).obj.map f).hom ((ringEquivRestr Z Y) x) := by
  let e : (chartRestrictedRings Z ⋙ forget₂ CommRingCat RingCat) ≅
      (chartRestrictedRingSheaf Z).obj := (chartRestrictedRingSheafObjIso Z).symm
  change (e.app Y').hom (((chartRestrictedRings Z ⋙ forget₂ CommRingCat RingCat).map f).hom x) =
    ((chartRestrictedRingSheaf Z).obj.map f).hom ((e.app Y).hom x)
  have h := e.hom.naturality f
  have h' := congrArg (fun (k : (chartRestrictedRings Z ⋙ forget₂ CommRingCat RingCat).obj Y ⟶
      (chartRestrictedRingSheaf Z).obj.obj Y') => k.hom x) h
  simpa [e, CategoryTheory.comp_apply, RingCat.comp_apply] using h'

lemma ringEquivLift_naturality (Z : StackInGroupoids.{u}) {Y Y' : (AffineSchemeChart Z)ᵒᵖ}
    (f : Y ⟶ Y')
    (x : ↑((chartRestrictedRingSheaf Z).obj.obj Y)) :
    (ringEquivLift Z Y') (((chartRestrictedRingSheaf Z).obj.map f).hom x) =
      ((chartLiftedRingSheaf Z).obj.map f).hom ((ringEquivLift Z Y) x) := by
  let e : (chartRestrictedRingSheaf Z).obj ≅ (chartLiftedRingSheaf Z).obj :=
    (sheafToPresheaf (chartTopology Z) RingCat.{u+1}).mapIso
      (chartRestrictedRingSheafIsoLifted Z)
  change (e.app Y').hom (((chartRestrictedRingSheaf Z).obj.map f).hom x) =
    ((chartLiftedRingSheaf Z).obj.map f).hom ((e.app Y).hom x)
  have h := e.hom.naturality f
  have h' := congrArg (fun (k : (chartRestrictedRingSheaf Z).obj.obj Y ⟶
      (chartLiftedRingSheaf Z).obj.obj Y') => k.hom x) h
  simpa [e, CategoryTheory.comp_apply, RingCat.comp_apply] using h'

lemma ringEquiv_naturality (Z : StackInGroupoids.{u}) {Y Y' : (AffineSchemeChart Z)ᵒᵖ} (f : Y ⟶ Y')
    (x : ↑((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).obj Y)) :
    (ringEquiv Z Y') (((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).map f).hom x) =
      ((chartLiftedRingSheaf Z).obj.map f).hom ((ringEquiv Z Y) x) := by
  simp only [ringEquiv, RingEquiv.trans_apply]
  erw [ringEquivΓ_naturality (Z := Z) (Y := Y) (Y' := Y') (f := f) (x := x)]
  erw [ringEquivRestr_naturality (Z := Z) (Y := Y) (Y' := Y') (f := f)
    (x := ringEquivΓ Z Y x)]
  erw [ringEquivLift_naturality (Z := Z) (Y := Y) (Y' := Y') (f := f)
    (x := ringEquivRestr Z Y (ringEquivΓ Z Y x))]
  rfl

-- test sheaf upgrade lemma
theorem isSheaf_ringCat_of_type {C : Type*} [Category* C] {J : GrothendieckTopology C}
    (P : Cᵒᵖ ⥤ RingCat.{u})
    (h : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget RingCat.{u})) :
    Presheaf.IsSheaf J P := by
  classical
  intro E X S hS
  let Q : Cᵒᵖ ⥤ Type _ := P ⋙ coyoneda.obj (op E)
  change Presieve.IsSheafFor Q (S : Presieve X)
  have hsh : Presieve.IsSheafFor (P ⋙ CategoryTheory.forget RingCat.{u}) (S : Presieve X) := h S hS
  intro x hx
  let fam : ∀ (e : ↑E), Presieve.FamilyOfElements (P ⋙ CategoryTheory.forget RingCat.{u}) S.arrows :=
    fun e {Y} f hf => (x f hf).hom e
  have hfam : ∀ e, (fam e).Compatible := by
    intro e Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ comm
    have hxc := hx g₁ g₂ (f₁ := f₁) (f₂ := f₂) h₁ h₂ comm
    have hxc' := congrArg (fun (φ : E ⟶ P.obj (op Z)) => φ.hom e) hxc
    simpa [Q, fam, RingCat.hom_comp] using hxc'
  have hex : ∀ e : ↑E, ∃ t : ↑(P.obj (op X)), (fam e).IsAmalgamation t := by
    intro e
    obtain ⟨t, ht, -⟩ := hsh (fam e) (hfam e)
    exact ⟨t, ht⟩
  let g : ↑E → ↑(P.obj (op X)) := fun e => (hex e).choose
  have hg : ∀ (Y : C) (f : Y ⟶ X) (hf : S.arrows f) (e : ↑E),
      (P.map f.op) (g e) = (x f hf).hom e := by
    intro Y f hf e
    simpa [fam, Q, RingCat.hom_comp] using (hex e).choose_spec f hf
  have hsep : ∀ {t₁ t₂ : ↑(P.obj (op X))},
      (∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄ (_ : S.arrows f), (P.map f.op) t₁ = (P.map f.op) t₂) → t₁ = t₂ := by
    intro t₁ t₂ ht
    exact hsh.isSeparatedFor.ext ht
  have h1 : g 1 = 1 := by
    refine hsep (t₁ := g 1) (t₂ := 1) ?_
    intro Y f hf
    rw [hg _ f hf 1]
    simpa using (x f hf).hom.map_one
  have h0 : g 0 = 0 := by
    refine hsep (t₁ := g 0) (t₂ := 0) ?_
    intro Y f hf
    rw [hg _ f hf 0]
    simpa using (x f hf).hom.map_zero
  have hadd : ∀ a b : ↑E, g (a + b) = g a + g b := by
    intro a b
    refine hsep (t₁ := g (a + b)) (t₂ := g a + g b) ?_
    intro Y f hf
    rw [map_add, hg _ f hf (a + b), hg _ f hf a, hg _ f hf b]
    exact (x f hf).hom.map_add a b
  have hmul : ∀ a b : ↑E, g (a * b) = g a * g b := by
    intro a b
    refine hsep (t₁ := g (a * b)) (t₂ := g a * g b) ?_
    intro Y f hf
    rw [map_mul, hg _ f hf (a * b), hg _ f hf a, hg _ f hf b]
    exact (x f hf).hom.map_mul a b
  let g' : ↑E →+* ↑(P.obj (op X)) :=
    { toFun := g
      map_one' := h1
      map_zero' := h0
      map_add' := hadd
      map_mul' := hmul }
  refine ⟨RingCat.ofHom g', ?_, ?_⟩
  · intro Y f hf
    apply RingCat.hom_ext
    ext e
    change (P.map f.op) (g e) = (x f hf).hom e
    exact hg Y f hf e
  · intro t ht
    apply RingCat.hom_ext
    ext e
    have ht_e : (fam e).IsAmalgamation (t.hom e) := by
      intro Y f hf
      have := congrArg (fun (φ : E ⟶ P.obj (op Y)) => φ.hom e) (ht f hf)
      simpa [Q, fam] using this
    obtain ⟨t0, ht0, huniq⟩ := hsh (fam e) (hfam e)
    have hge : g e = t0 := huniq (g e) (by intro Y f hf; exact hg Y f hf e)
    have hte : t.hom e = t0 := huniq (t.hom e) ht_e
    change t.hom e = g e
    exact hte.trans hge.symm

-- test type sheaf via forget for lifted ring
example (Z : StackInGroupoids.{u}) :
    Presieve.IsSheaf (chartTopology Z)
      ((chartLiftedRingSheaf Z).obj ⋙ CategoryTheory.forget RingCat.{u+1}) := by
  have h1 : Presheaf.IsSheaf (chartTopology Z)
      ((chartLiftedRingSheaf Z).obj ⋙ CategoryTheory.forget RingCat.{u+1}) :=
    (Presheaf.isSheaf_iff_isSheaf_forget (chartTopology Z)
      (chartLiftedRingSheaf Z).obj (CategoryTheory.forget RingCat.{u+1})).mp
      (chartLiftedRingSheaf Z).property
  exact (isSheaf_iff_isSheaf_of_type (chartTopology Z)
    ((chartLiftedRingSheaf Z).obj ⋙ CategoryTheory.forget RingCat.{u+1})).mp h1


-- RingTransport from lifted ring sheaf to nonlifted ring sheaf
noncomputable def affineRingTransport (Z : StackInGroupoids.{u}) :
    Stacks.UniverseLift.RingTransport
      (CategoryTheory.Equivalence.refl : AffineSchemeChart Z ≌ AffineSchemeChart Z)
      (chartLiftedRingSheaf Z).obj
      ((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat)) where
  iso := ringEquiv Z
  naturality := by
    intro Y Y' f x
    exact ringEquiv_naturality Z f x

lemma ulift_ringEquiv_naturality (Z : StackInGroupoids.{u}) {Y Y' : (AffineSchemeChart Z)ᵒᵖ}
    (f : Y ⟶ Y') (x : ↑((chartLiftedRingSheaf Z).obj.obj Y)) :
    ULift.up ((ringEquiv Z Y').symm (((chartLiftedRingSheaf Z).obj.map f).hom x)) =
      ULift.up (((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).map f).hom
        ((ringEquiv Z Y).symm x)) := by
  congr 1
  apply (ringEquiv Z Y').injective
  rw [RingEquiv.apply_symm_apply]
  have h := ringEquiv_naturality Z f ((ringEquiv Z Y).symm x)
  rw [h]
  rw [RingEquiv.apply_symm_apply]

lemma affineRingSheaf_isSheaf (Z : StackInGroupoids.{u}) :
    Presheaf.IsSheaf (chartTopology Z)
      (Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat) := by
  have hP1 : Presieve.IsSheaf (chartTopology Z)
      ((chartLiftedRingSheaf Z).obj ⋙ CategoryTheory.forget RingCat.{u+1}) := by
    have h1 : Presheaf.IsSheaf (chartTopology Z)
        ((chartLiftedRingSheaf Z).obj ⋙ CategoryTheory.forget RingCat.{u+1}) :=
      (Presheaf.isSheaf_iff_isSheaf_forget (chartTopology Z)
        (chartLiftedRingSheaf Z).obj (CategoryTheory.forget RingCat.{u+1})).mp
        (chartLiftedRingSheaf Z).property
    exact (isSheaf_iff_isSheaf_of_type (chartTopology Z)
      ((chartLiftedRingSheaf Z).obj ⋙ CategoryTheory.forget RingCat.{u+1})).mp h1
  let P : (AffineSchemeChart Z)ᵒᵖ ⥤ Type (u+1) :=
    (((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat) ⋙
      CategoryTheory.forget RingCat.{u}) ⋙ CategoryTheory.uliftFunctor.{u+1, u})
  let P1T : (AffineSchemeChart Z)ᵒᵖ ⥤ Type (u+1) :=
    (chartLiftedRingSheaf Z).obj ⋙ CategoryTheory.forget RingCat.{u+1}
  let he : ∀ ⦃X : AffineSchemeChart Z⦄, P1T.obj (op X) ≃ P.obj (op X) := fun {X} =>
    (ringEquiv Z (op X)).symm.toEquiv.trans Equiv.ulift.symm
  have hnat : ∀ ⦃X Y : AffineSchemeChart Z⦄ (f : X ⟶ Y) (x : P1T.obj (op Y)),
      he (P1T.map f.op x) = P.map f.op (he x) := by
    intro X Y f x
    change ULift.up ((ringEquiv Z (op X)).symm (((chartLiftedRingSheaf Z).obj.map f.op).hom x)) =
      ULift.up (((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat).map f.op).hom
        ((ringEquiv Z (op Y)).symm x))
    exact ulift_ringEquiv_naturality Z f.op x
  have hP2 : Presieve.IsSheaf (chartTopology Z) P :=
    Presieve.isSheaf_of_nat_equiv (J := chartTopology Z) he hnat hP1
  have hP : Presieve.IsSheaf (chartTopology Z)
      (((Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat) ⋙
        CategoryTheory.forget RingCat.{u})) :=
    (Presieve.isSheaf_comp_uliftFunctor_iff (J := chartTopology Z)).mp hP2
  exact isSheaf_ringCat_of_type
    (Stacks.FlatAffineSite.rings (affineChartSchemeFunctor Z) ⋙ forget₂ CommRingCat RingCat) hP


@[simp] lemma affineChartPresheafIso_hom {Z : StackInGroupoids.{u}} (X : AffineSchemeChart Z) :
    (affineChartPresheafIso X).hom = (chartIso X).hom.hom := by
  unfold affineChartPresheafIso
  rfl

@[simp] lemma affineChartPresheafIso_inv {Z : StackInGroupoids.{u}} (X : AffineSchemeChart Z) :
    (affineChartPresheafIso X).inv = (chartIso X).inv.hom := by
  unfold affineChartPresheafIso
  rfl

end HodgeAtoms.Stack

