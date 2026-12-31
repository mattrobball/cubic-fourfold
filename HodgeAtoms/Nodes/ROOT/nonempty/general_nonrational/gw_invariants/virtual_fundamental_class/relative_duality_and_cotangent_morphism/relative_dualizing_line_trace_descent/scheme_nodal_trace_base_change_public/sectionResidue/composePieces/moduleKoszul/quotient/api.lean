module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- The Koszul cochain complex is the extension of the Koszul chain complex. -/
theorem koszulCochain_def {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    koszulCochain r =
      (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extend
        ComplexShape.embeddingDownNat := by
  rfl

/-- The degree isomorphism of the Koszul cochain complex is the extension isomorphism. -/
theorem koszulCochainXIso_def {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    {k : ℕ} {n : ℤ} (h : -(k : ℤ) = n) :
    koszulCochainXIso r h =
      (koszulCochain_def r).symm ▸
        ((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extendXIso
          ComplexShape.embeddingDownNat h) := by
  rfl

/-- The underlying map of `koszulCochainXIso` is the extension map transported to the Koszul cochain
complex. -/
theorem koszulCochainXIso_hom_eq {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    {k : ℕ} {n : ℤ} (h : -(k : ℤ) = n) :
    (koszulCochainXIso r h).hom =
      eqToHom (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X n)
        (koszulCochain_def r)) ≫
      ((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extendXIso
        ComplexShape.embeddingDownNat h).hom := by
  rw [koszulCochainXIso_def]
  rfl

/-- The inverse of `koszulCochainXIso` is the inverse extension map transported to the Koszul
cochain complex. -/
theorem koszulCochainXIso_inv_eq {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    {k : ℕ} {n : ℤ} (h : -(k : ℤ) = n) :
    (koszulCochainXIso r h).inv =
      ((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extendXIso
        ComplexShape.embeddingDownNat h).inv ≫
      eqToHom (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X n)
        (koszulCochain_def r)).symm := by
  rw [koszulCochainXIso_def]
  rfl

/-- The augmentation of the Koszul cochain complex is the extension of the Koszul augmentation. -/
theorem koszulCochainAug_def {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    koszulCochainAug r =
      (koszulCochain_def r).symm ▸
        ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).map
            (koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) r)) ≫
          (HomologicalComplex.extendSingleIso ComplexShape.embeddingDownNat
            (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
            0 0 rfl).hom) := by
  rfl

/-- In degree zero, the Koszul cochain augmentation is the degree-zero augmentation followed by the
single-degree identifications. -/
theorem koszulCochainAug_f_zero {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    (koszulCochainAug r).f 0 =
      (koszulCochainXIso r (k := 0) (n := 0) rfl).hom ≫
        (koszulAugmentationChainMap A (Fin c → A) (dotProductEquiv A (Fin c) r)).f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
            (ModuleCat.of A
              (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).hom ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
            (ModuleCat.of A
              (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).inv := by
  rw [koszulCochainAug_def]
  have hcast : ∀ {X Y : CochainComplex (ModuleCat.{u} A) ℤ} (h : X = Y)
      {M' : CochainComplex (ModuleCat.{u} A) ℤ} (f : X ⟶ M'),
      (h ▸ f).f 0 = eqToHom (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X 0) h).symm ≫
        f.f 0 := by
    intro X Y h M' f
    cases h
    rw [eqToHom_refl, Category.id_comp]
  rw [hcast ((koszulCochain_def r).symm)]
  have hproof : (congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X 0)
      ((koszulCochain_def r).symm)).symm =
      congrArg (fun K : CochainComplex (ModuleCat.{u} A) ℤ => K.X 0) (koszulCochain_def r) :=
    Subsingleton.elim _ _
  rw [hproof]
  have h0 : ComplexShape.embeddingDownNat.f 0 = 0 := rfl
  rw [HomologicalComplex.comp_f]
  rw [ComplexShape.Embedding.extendFunctor_map]
  rw [HomologicalComplex.extendMap_f (h := h0)]
  rw [HomologicalComplex.extendSingleIso_hom_f]
  simp only [ChainComplex.single₀, Category.assoc, Iso.inv_hom_id_assoc]
  rw [koszulCochainXIso_hom_eq r (k := 0) (n := 0) rfl]
  rfl

/-- The top value of a map from the Koszul cochain complex evaluated on the top wedge. -/
theorem koszulTopValue_def {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    {T : ModuleCat.{u} A}
    (q : koszulCochain r ⟶
      (CochainComplex.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj T) :
    koszulTopValue r q =
      ((koszulCochainXIso r (k := c) (n := -(c : ℤ)) rfl).inv ≫ q.f (-(c : ℤ)) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(c : ℤ)) T).hom)
          (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1)) := by
  rfl

end HodgeAtoms
