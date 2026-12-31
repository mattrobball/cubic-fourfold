module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.tensor_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.cochain_internal_hom_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_tensor_kflat_model_model_lift
import Mathlib.Algebra.Homology.BifunctorHomotopy
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Localization.Opposite
import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

universe u w

private abbrev FSQ {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) :=
  ObjectProperty.FullSubcategory fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)

private abbrev DQ {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))] :=
  DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))

private theorem derived_hQ_whisker
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)] :
    letI := derived_monoidal_structure R
    ∀ (P₀ : (FSQ R))
      {Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
      (g₁ g₂ : P₀.obj ⟶ Y) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
      (DQ R).map g₁ =
          (DQ R).map g₂ →
      (DQ R).map (g₁ ▷ Z) =
          (DQ R).map (g₂ ▷ Z) := by
  intro P₀ Y g₁ g₂ Z hg
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  let Q0 := DerivedCategory.Q (C := A)
  let W0 := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Qh := DerivedCategory.Qh (C := A)
  let eQ : q ⋙ Qh ≅ Q0 := DerivedCategory.quotientCompQhIso A
  letI : P₀.obj.IsKFlat := P₀.property.1
  have hQh : Qh.map (q.map g₁) = Qh.map (q.map g₂) := by
    have h1 := eQ.inv.naturality g₁
    have h2 := eQ.inv.naturality g₂
    dsimp at h1 h2
    rw [← cancel_epi (eQ.inv.app P₀.obj), ← h1, ← h2, hg]
  have hrel : MorphismProperty.RightFractionRel
      (MorphismProperty.RightFraction.ofHom (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (q.map g₁))
      (MorphismProperty.RightFraction.ofHom (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) (q.map g₂)) := by
    rw [← MorphismProperty.RightFraction.map_eq_iff (L := Qh)]
    simpa [MorphismProperty.RightFraction.map_ofHom] using hQh
  rcases hrel with ⟨K₁, t₁, t₂, hs, hf, hw⟩
  change K₁ ⟶ q.obj P₀.obj at t₁ t₂
  change t₁ ≫ 𝟙 (q.obj P₀.obj) = t₂ ≫ 𝟙 (q.obj P₀.obj) at hs
  change t₁ ≫ q.map g₁ = t₂ ≫ q.map g₂ at hf
  change HomotopyCategory.quasiIso A (ComplexShape.up ℤ) (t₁ ≫ 𝟙 (q.obj P₀.obj)) at hw
  rw [Category.comp_id, Category.comp_id] at hs
  rw [Category.comp_id] at hw
  subst hs
  let v : K₁.as ⟶ P₀.obj := Quot.out t₁
  have hv_q : q.map v = t₁ := Quot.out_eq t₁
  have hv_qi : QuasiIso v := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff v).1
    change HomotopyCategory.quasiIso A (ComplexShape.up ℤ) (q.map v)
    rw [hv_q]
    exact hw
  have hvg : q.map (v ≫ g₁) = q.map (v ≫ g₂) := by
    simpa [Functor.map_comp, hv_q] using hf
  let h0 : Homotopy (v ≫ g₁) (v ≫ g₂) := HomotopyCategory.homotopyOfEq _ _ hvg
  obtain ⟨S⟩ := (FlatKResolution.exists R).1 K₁.as
  letI : S.P.IsKFlat := S.kFlat
  letI : QuasiIso S.toK := S.quasi_iso
  let v' : S.P ⟶ P₀.obj := S.toK ≫ v
  letI hv'_qi : QuasiIso v' := quasiIso_comp S.toK v
  have hhom : Homotopy (v' ≫ g₁) (v' ≫ g₂) := by
    simpa [v', Category.assoc] using h0.compLeft S.toK
  have hhom_tensor : Homotopy ((v' ≫ g₁) ▷ Z) ((v' ≫ g₂) ▷ Z) :=
    HomologicalComplex.mapBifunctorMapHomotopy₁ hhom (𝟙 Z)
      (curriedTensor A) (ComplexShape.up ℤ)
  have hQeq : Q0.map ((v' ≫ g₁) ▷ Z) = Q0.map ((v' ≫ g₂) ▷ Z) := by
    have hqeq : q.map ((v' ≫ g₁) ▷ Z) = q.map ((v' ≫ g₂) ▷ Z) :=
      HomotopyCategory.eq_of_homotopy _ _ hhom_tensor
    have h1 := eQ.hom.naturality ((v' ≫ g₁) ▷ Z)
    have h2 := eQ.hom.naturality ((v' ≫ g₂) ▷ Z)
    dsimp at h1 h2
    have hqeqQh : Qh.map (q.map ((v' ≫ g₁) ▷ Z)) = Qh.map (q.map ((v' ≫ g₂) ▷ Z)) :=
      congrArg Qh.map hqeq
    rw [← hqeqQh] at h2
    exact (cancel_epi _).mp (h1.symm.trans h2)
  have hv'_tensor_qi := FlatKResolution.tensor_quasi_iso (R := R) v' S.kFlat P₀.property.1 Z
  have hWq : W0 (v' ▷ Z) := hv'_tensor_qi
  have hkey : Q0.map (v' ▷ Z) ≫ Q0.map (g₁ ▷ Z) = Q0.map (v' ▷ Z) ≫ Q0.map (g₂ ▷ Z) := by
    have hmap : (v' ▷ Z) ≫ (g₁ ▷ Z) = (v' ≫ g₁) ▷ Z := by
      simp only [HomologicalComplex.whiskerRight_eq_mapBifunctorMap,
        ← HomologicalComplex.mapBifunctorMap_comp, Category.id_comp]
    have hmap₂ : (v' ▷ Z) ≫ (g₂ ▷ Z) = (v' ≫ g₂) ▷ Z := by
      simp only [HomologicalComplex.whiskerRight_eq_mapBifunctorMap,
        ← HomologicalComplex.mapBifunctorMap_comp, Category.id_comp]
    rw [← Q0.map_comp, ← Q0.map_comp, hmap, hmap₂]
    exact hQeq
  calc Q0.map (g₁ ▷ Z) = 𝟙 _ ≫ Q0.map (g₁ ▷ Z) := (Category.id_comp _).symm
    _ = ((Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).inv ≫
          (Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).hom) ≫ Q0.map (g₁ ▷ Z) := by
        rw [(Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).inv_hom_id]
    _ = (Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).inv ≫
          Q0.map (v' ▷ Z) ≫ Q0.map (g₁ ▷ Z) := by
        rw [Localization.isoOfHom_hom]
        exact Category.assoc _ _ _
    _ = (Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).inv ≫
          Q0.map (v' ▷ Z) ≫ Q0.map (g₂ ▷ Z) := by rw [hkey]
    _ = (Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).inv ≫
          (Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).hom ≫ Q0.map (g₂ ▷ Z) := by
        rw [Localization.isoOfHom_hom]
    _ = ((Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).inv ≫
          (Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).hom) ≫ Q0.map (g₂ ▷ Z) :=
        (Category.assoc _ _ _).symm
    _ = 𝟙 _ ≫ Q0.map (g₂ ▷ Z) := by rw [(Localization.isoOfHom Q0 W0 (v' ▷ Z) hWq).inv_hom_id]
    _ = Q0.map (g₂ ▷ Z) := Category.id_comp _

private theorem derived_h_inv
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
    [MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))]
    (eModel : ∀ (X : (FSQ R)),
        let : X.obj.IsKFlat := X.property.1
        MonoidalCategory.tensorLeft ((DQ R).obj X.obj) ≅ CochainComplex.kFlatTensor X.obj)
    (eModel_nat : ∀ {X₁ X₂ : (FSQ R)} (uu : X₁ ⟶ X₂),
        let : X₁.obj.IsKFlat := X₁.property.1
        let : X₂.obj.IsKFlat := X₂.property.1
        ((MonoidalCategory.curriedTensor (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))).map ((DQ R).map uu.hom)) ≫
            (eModel X₂).hom =
          (eModel X₁).hom ≫ CochainComplex.kFlatTensorMap uu.hom) :
    ∀ (P₁ P₂ : (FSQ R))
      (Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
      (a : P₁.obj ⟶ Y) (b : P₂.obj ⟶ Y) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
      (hP₁ : CochainComplex.IsKFlat P₁.obj) (hP₂ : CochainComplex.IsKFlat P₂.obj)
      (hbIso : IsIso ((DQ R).map b)),
      ((((DQ R).map a ≫ (asIso ((DQ R).map b)).inv) ▷ (DQ R).obj Z) ≫
          (eModel P₂).hom.app ((DQ R).obj Z) ≫
          P₂.obj.kFlatTensorModelIso.hom.app Z ≫
          (DQ R).map (b ▷ Z) :
        (DQ R).obj P₁.obj ⊗ (DQ R).obj Z ⟶ (DQ R).obj (Y ⊗ Z)) =
        (eModel P₁).hom.app ((DQ R).obj Z) ≫
          P₁.obj.kFlatTensorModelIso.hom.app Z ≫
          (DQ R).map (a ▷ Z) := by
  intro P₁ P₂ Y a b Z hP₁ hP₂ hbIso
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let Q0 := DerivedCategory.Q (C := A)
  let W0 := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Qh := DerivedCategory.Qh (C := A)
  let eQ : q ⋙ Qh ≅ Q0 := DerivedCategory.quotientCompQhIso A
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction
    (L := Qh) (W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ))
    (eQ.hom.app P₁.obj ≫ Q0.map a ≫ (asIso (Q0.map b)).inv ≫ eQ.inv.app P₂.obj)
  let w0 : φ.X'.as ⟶ P₁.obj := Quot.out φ.s
  let t0 : φ.X'.as ⟶ P₂.obj := Quot.out φ.f
  have hw0_q : q.map w0 = φ.s := Quot.out_eq φ.s
  have ht0_q : q.map t0 = φ.f := Quot.out_eq φ.f
  have hw0_qi : QuasiIso w0 := by
    apply (HomotopyCategory.quotient_map_mem_quasiIso_iff w0).1
    change HomotopyCategory.quasiIso A (ComplexShape.up ℤ) (q.map w0)
    rw [hw0_q]
    exact φ.hs
  obtain ⟨S0⟩ := (FlatKResolution.exists R).1 φ.X'.as
  let : S0.P.IsKFlat := S0.kFlat
  let : QuasiIso S0.toK := S0.quasi_iso
  let P₀ : (FSQ R) := ⟨S0.P, ⟨S0.kFlat, S0.flat_terms⟩⟩
  let w' : P₀ ⟶ P₁ := ObjectProperty.homMk (S0.toK ≫ w0)
  let t' : P₀ ⟶ P₂ := ObjectProperty.homMk (S0.toK ≫ t0)
  have hw'_qi : QuasiIso w'.hom := quasiIso_comp S0.toK w0
  haveI : IsIso (Q0.map w'.hom) := Localization.inverts Q0 W0 w'.hom hw'_qi
  have hwu : Q0.map w'.hom ≫ (Q0.map a ≫ (asIso (Q0.map b)).inv) = Q0.map t'.hom := by
    have hmap := φ.map_s_comp_map Qh (Localization.inverts Qh _)
    rw [← hφ, ← hw0_q, ← ht0_q] at hmap
    have h1 : Qh.map (q.map w0) ≫ eQ.hom.app P₁.obj = eQ.hom.app φ.X'.as ≫ Q0.map w0 :=
      eQ.hom.naturality w0
    have h2 : Qh.map (q.map t0) ≫ eQ.hom.app P₂.obj = eQ.hom.app φ.X'.as ≫ Q0.map t0 :=
      eQ.hom.naturality t0
    have h0 : Q0.map w0 ≫ (Q0.map a ≫ (asIso (Q0.map b)).inv) = Q0.map t0 := by
      rw [← cancel_epi (eQ.hom.app φ.X'.as), ← cancel_mono (eQ.inv.app P₂.obj)]
      calc
        (eQ.hom.app φ.X'.as ≫ Q0.map w0 ≫ (Q0.map a ≫ (asIso (Q0.map b)).inv)) ≫ eQ.inv.app P₂.obj
            = (eQ.hom.app φ.X'.as ≫ Q0.map w0) ≫ (Q0.map a ≫ (asIso (Q0.map b)).inv) ≫ eQ.inv.app P₂.obj := by
              simp only [Category.assoc]
        _ = Qh.map (q.map w0) ≫ eQ.hom.app P₁.obj ≫ (Q0.map a ≫ (asIso (Q0.map b)).inv) ≫ eQ.inv.app P₂.obj := by
              simp only [← h1, Category.assoc]
        _ = Qh.map (q.map t0) := by simpa only [← Category.assoc] using hmap
        _ = Qh.map (q.map t0) ≫ eQ.hom.app P₂.obj ≫ eQ.inv.app P₂.obj := by
              rw [← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app]
              exact (Category.comp_id _).symm
        _ = (eQ.hom.app φ.X'.as ≫ Q0.map t0) ≫ eQ.inv.app P₂.obj := by
              simp only [← Category.assoc, h2]
    simp only [w', t', ObjectProperty.homMk_hom, Q0.map_comp, Category.assoc, h0]
  have hwa_tb : Q0.map (w'.hom ≫ a) = Q0.map (t'.hom ≫ b) := by
    rw [Q0.map_comp, Q0.map_comp, ← hwu, Category.assoc]
    simp only [Category.assoc, asIso_inv, IsIso.inv_hom_id, Category.comp_id]
  apply (cancel_epi (Q0.map w'.hom ▷ Q0.obj Z)).1
  rw [← comp_whiskerRight_assoc, hwu]
  have hn1 := congr_app (eModel_nat w') (Q0.obj Z)
  have hn2 := congr_app (eModel_nat t') (Q0.obj Z)
  dsimp at hn1 hn2
  rw [reassoc_of% hn2, reassoc_of% hn1]
  rw [CochainComplex.kFlatTensorMap_app_Q_comp_assoc t'.hom Z,
    CochainComplex.kFlatTensorMap_app_Q_comp_assoc w'.hom Z]
  have ht_eq : Q0.map (HomologicalComplex.tensorHom t'.hom (𝟙 Z)) ≫ Q0.map (b ▷ Z) = Q0.map ((t'.hom ≫ b) ▷ Z) := by
    show Q0.map (HomologicalComplex.tensorHom t'.hom (𝟙 Z)) ≫ Q0.map (HomologicalComplex.tensorHom b (𝟙 Z)) =
        Q0.map (HomologicalComplex.tensorHom (t'.hom ≫ b) (𝟙 Z))
    rw [← Q0.map_comp, ← HomologicalComplex.mapBifunctorMap_comp, Category.id_comp]
  have hw_eq : Q0.map (HomologicalComplex.tensorHom w'.hom (𝟙 Z)) ≫ Q0.map (a ▷ Z) = Q0.map ((w'.hom ≫ a) ▷ Z) := by
    show Q0.map (HomologicalComplex.tensorHom w'.hom (𝟙 Z)) ≫ Q0.map (HomologicalComplex.tensorHom a (𝟙 Z)) =
        Q0.map (HomologicalComplex.tensorHom (w'.hom ≫ a) (𝟙 Z))
    rw [← Q0.map_comp, ← HomologicalComplex.mapBifunctorMap_comp, Category.id_comp]
  rw [ht_eq, hw_eq]
  congr 2
  exact ((derived_hQ_whisker R) P₀ (w'.hom ≫ a) (t'.hom ≫ b) Z hwa_tb).symm

private theorem derived_alpha_iso
  {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
  [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
  (I : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
  [I.IsKInjective]
  (E : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
  [MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))]
  [MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))] :
  ∀ (μ : ∀ (X Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
    (DQ R).obj X ⊗ (DQ R).obj Z ⟶ (DQ R).obj (X ⊗ Z)),
  ∀ (hμ_right : ∀ (X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    {Z₁ Z₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (g : Z₁ ⟶ Z₂),
    ((DQ R).obj X ◁ (DQ R).map g) ≫ μ X Z₂ = μ X Z₁ ≫ (DQ R).map (X ◁ g)),
  ∀ (eModel : ∀ (X : (FSQ R)), let : X.obj.IsKFlat := X.property.1
    MonoidalCategory.tensorLeft ((DQ R).obj X.obj) ≅ CochainComplex.kFlatTensor X.obj),
  ∀ (hμ_pc : ∀ (P : (FSQ R)) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
    let : P.obj.IsKFlat := P.property.1
    μ P.obj Z = (eModel P).hom.app ((DQ R).obj Z) ≫ P.obj.kFlatTensorModelIso.hom.app Z),
  ∀ (eI : E ≅ (DQ R).obj I),
  ∀ (α : (MonoidalClosed.internalHom.flip).obj I ⋙ DQ R ⟶
    (DQ R).op ⋙ (MonoidalClosed.internalHom.flip).obj E),
  ∀ (hα_unc : ∀ P : (FSQ R), MonoidalClosed.uncurry (α.app (op P.obj)) =
    μ P.obj ((ihom P.obj).obj I) ≫ (DQ R).map ((ihom.ev P.obj).app I) ≫ eI.inv),
  ∀ P : (FSQ R), IsIso (α.app (op P.obj)) := by
  intro μ hμ_right eModel hμ_pc eI α hα_unc
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A :=
  (MonoidalClosed.internalHom.flip).obj E
  let W0 := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  intro P
  let : P.obj.IsKFlat := P.property.1
  have hKInj : ((ihom P.obj).obj I).IsKInjective := by
    refine ⟨fun {K} f hK => ?_⟩
    let adj := ihom.adjunction P.obj
    have hAcyc : HomologicalComplex.Acyclic (P.obj ⊗ K) :=
      CochainComplex.IsKFlat.acyclic_tensor K hK
    obtain ⟨h0⟩ := ‹I.IsKInjective›.nonempty_homotopy_zero ((adj.homEquiv K I).symm f) hAcyc
    obtain ⟨h1⟩ := cochainInternalHomHomotopy R P.obj adj _ h0
    have hunit : f = adj.unit.app K ≫ (ihom P.obj).map ((adj.homEquiv K I).symm f) := by
      have hunit0 := Adjunction.homEquiv_unit adj K I ((adj.homEquiv K I).symm f)
      rw [Equiv.apply_symm_apply] at hunit0
      exact hunit0
    rw [hunit]
    exact ⟨(h1.compLeft _).trans (Homotopy.ofEq (by simp only [CategoryTheory.Limits.comp_zero]))⟩
  let Wobj := D.obj (op ((DQ R).obj P.obj))
  have : (DQ R).EssSurj := Localization.essSurj (DQ R) W0
  let Z := (DQ R).objPreimage Wobj
  let eZ : (DQ R).obj Z ≅ Wobj := (DQ R).objObjPreimageIso Wobj
  let target : (DQ R).obj (P.obj ⊗ Z) ⟶ (DQ R).obj I :=
    P.obj.kFlatTensorModelIso.inv.app Z ≫ (eModel P).inv.app ((DQ R).obj Z) ≫
      ((DQ R).obj P.obj ◁ eZ.hom) ≫ (ihom.ev ((DQ R).obj P.obj)).app E ≫ eI.hom
  obtain ⟨h, hh⟩ := CochainComplex.IsKInjective.Q_map_surjective (P.obj ⊗ Z) I target
  let h' : Z ⟶ (ihom P.obj).obj I := MonoidalClosed.curry h
  let β : Wobj ⟶ (DQ R).obj ((ihom P.obj).obj I) := eZ.inv ≫ (DQ R).map h'
  have hβ : β ≫ α.app (op P.obj) = 𝟙 Wobj := by
    apply MonoidalClosed.uncurry_injective
    change MonoidalClosed.uncurry (β ≫ α.app (op P.obj)) =
      MonoidalClosed.uncurry (𝟙 ((ihom ((DQ R).obj P.obj)).obj E))
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_id_eq_ev]
    rw [hα_unc, show β = eZ.inv ≫ (DQ R).map h' from rfl]
    conv_lhs => change (DQ R).obj P.obj ◁ (eZ.inv ≫ (DQ R).map h') ≫ μ P.obj ((ihom P.obj).obj I) ≫ (DQ R).map ((ihom.ev P.obj).app I) ≫ eI.inv
    rw [whiskerLeft_comp_assoc]
    rw [reassoc_of% (hμ_right P.obj h')]
    erw [hμ_pc P Z]
    rw [reassoc_of% (Functor.map_comp (DQ R) _ _).symm]
    have hev : (P.obj ◁ h') ≫ (ihom.ev P.obj).app I = h := by
      simpa [h'] using MonoidalClosed.uncurry_curry h
    rw [hev, hh]
    dsimp [target]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id, Category.comp_id,
      ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
  refine ⟨β, ?_, hβ⟩
  -- `α.app (op P.obj) ≫ β = 𝟙 _`
  obtain ⟨g, hg⟩ := CochainComplex.IsKInjective.Q_map_surjective
    ((ihom P.obj).obj I) ((ihom P.obj).obj I) (α.app (op P.obj) ≫ β)
  have htrans : (DQ R).map (((ihom.adjunction P.obj).homEquiv _ I).symm g) =
      (DQ R).map (((ihom.adjunction P.obj).homEquiv _ I).symm (𝟙 ((ihom P.obj).obj I))) := by
    have hα_unc : MonoidalClosed.uncurry (α.app (op P.obj)) =
        μ P.obj ((ihom P.obj).obj I) ≫ (DQ R).map ((ihom.ev P.obj).app I) ≫ eI.inv :=
      hα_unc P
    have hcomp : ((DQ R).obj P.obj ◁ (α.app (op P.obj) ≫ β)) ≫
        (μ P.obj ((ihom P.obj).obj I) ≫ (DQ R).map ((ihom.ev P.obj).app I) ≫ eI.inv) =
        μ P.obj ((ihom P.obj).obj I) ≫ (DQ R).map ((ihom.ev P.obj).app I) ≫ eI.inv := by
      rw [← hα_unc, ← MonoidalClosed.uncurry_natural_left, Category.assoc, hβ, Category.comp_id]
    rw [← hg, show (DQ R).map g = DerivedCategory.Q.map g from rfl] at hcomp
    rw [show DerivedCategory.Q.map g = (DQ R).map g from rfl] at hcomp
    simp only [← Category.assoc] at hcomp
    erw [hμ_right P.obj g] at hcomp
    have h1 : μ P.obj ((ihom P.obj).obj I) ≫ (DQ R).map (P.obj ◁ g) ≫
        (DQ R).map ((ihom.ev P.obj).app I) =
        μ P.obj ((ihom P.obj).obj I) ≫ (DQ R).map ((ihom.ev P.obj).app I) := by
      rw [← cancel_mono eI.inv]
      simp only [Category.assoc] at hcomp
      simp only [Category.assoc]
      exact hcomp
    rw [hμ_pc P ((ihom P.obj).obj I)] at h1
    simp only [Category.assoc, ← (DQ R).map_comp] at h1
    have h2 : (DQ R).map ((P.obj ◁ g) ≫ (ihom.ev P.obj).app I) = (DQ R).map ((ihom.ev P.obj).app I) := by
      rw [← cancel_epi (P.obj.kFlatTensorModelIso.hom.app _),
        ← cancel_epi ((eModel P).hom.app _)]
      simpa only [Category.assoc] using h1
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    change (DQ R).map ((P.obj ◁ g) ≫ (ihom.ev P.obj).app I) =
      (DQ R).map ((P.obj ◁ 𝟙 _) ≫ (ihom.ev P.obj).app I)
    rw [whiskerLeft_id, Category.id_comp]
    exact h2
  have hzero : (DQ R).map (((ihom.adjunction P.obj).homEquiv _ I).symm (g - 𝟙 _)) = 0 := by
    letI : MonoidalPreadditive (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) :=
      TauCeti.monoidalPreadditive_of_isLeftAdjoint _
    rw [Adjunction.homEquiv_counit]
    change (DQ R).map ((P.obj ◁ (g - 𝟙 _)) ≫ (ihom.ev P.obj).app I) = 0
    rw [CategoryTheory.whiskerLeft_sub, Preadditive.sub_comp, (DQ R).map_sub]
    change (DQ R).map (((ihom.adjunction P.obj).homEquiv _ I).symm g) -
      (DQ R).map (((ihom.adjunction P.obj).homEquiv _ I).symm (𝟙 _)) = 0
    rw [htrans, sub_self]
  obtain ⟨h0⟩ := (CochainComplex.IsKInjective.Q_map_eq_zero_iff _).1 hzero
  obtain ⟨h1⟩ := cochainInternalHomHomotopy R P.obj (ihom.adjunction P.obj) _ h0
  have hdiff : g - 𝟙 _ = (ihom.adjunction P.obj).unit.app _ ≫
      (ihom P.obj).map (((ihom.adjunction P.obj).homEquiv _ I).symm (g - 𝟙 _)) := by
    have hunit0 := Adjunction.homEquiv_unit (ihom.adjunction P.obj) _ I
      (((ihom.adjunction P.obj).homEquiv _ I).symm (g - 𝟙 _))
    rw [Equiv.apply_symm_apply] at hunit0
    exact hunit0
  have hnull : (DQ R).map (g - 𝟙 _) = 0 := by
    refine (CochainComplex.IsKInjective.Q_map_eq_zero_iff _).2 ?_
    rw [hdiff]
    exact ⟨(h1.compLeft _).trans (Homotopy.ofEq (by simp only [CategoryTheory.Limits.comp_zero]))⟩
  rw [Functor.map_sub, sub_eq_zero] at hnull
  change α.app (op P.obj) ≫ β = 𝟙 ((DQ R).obj ((ihom P.obj).obj I))
  rw [← hg, hnull, (DQ R).map_id]
private theorem derived_eModel_exists
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
    :
    letI := derived_monoidal_structure R
    ∃ eModel : ∀ (X : (FSQ R)),
        let : X.obj.IsKFlat := X.property.1
        MonoidalCategory.tensorLeft ((DQ R).obj X.obj) ≅ CochainComplex.kFlatTensor X.obj,
      ∀ {X₁ X₂ : (FSQ R)} (uu : X₁ ⟶ X₂),
        let : X₁.obj.IsKFlat := X₁.property.1
        let : X₂.obj.IsKFlat := X₂.property.1
        ((MonoidalCategory.curriedTensor (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))).map ((DQ R).map uu.hom)) ≫
            (eModel X₂).hom =
          (eModel X₁).hom ≫ CochainComplex.kFlatTensorMap uu.hom := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  let D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A :=
    (MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory A))
  let W0 := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let W := W0.op
  let := (SchemeFlatCochain.sourceData R).monoidal
  let L := (SchemeFlatCochain.localizationData R).functor
  let WPc := (SchemeFlatCochain.localizationData R).weakEquivalences
  let : ObjectProperty.IsMonoidal (fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) := flat_kflat_monoidal_closure R
  let : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
  let : WPc.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let : L.IsLocalization WPc := flatCochainLocalization R
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Qh := DerivedCategory.Qh (C := A)
  let eQ : q ⋙ Qh ≅ (DQ R) := DerivedCategory.quotientCompQhIso A
  let eL : L ≅ (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) ⋙ (DQ R) := Functor.isoWhiskerLeft (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) eQ
  -- Step 1: Explicit functorial model iso `eModel X : tensorLeft ((DQ R).obj X.obj) ≅ X.obj.kFlatTensor`
  let monoidalLiftIso (X : (FSQ R)) :
      L ⋙ MonoidalCategory.tensorLeft (L.obj X) ≅ MonoidalCategory.tensorLeft X ⋙ L :=
    NatIso.ofComponents
      (fun Y => Localization.Monoidal.μ L WPc (Iso.refl _) X Y)
      (fun g => Localization.Monoidal.μ_natural_right L WPc (Iso.refl _) X g)
  let modelLiftIso (X : (FSQ R)) :
      let : X.obj.IsKFlat := X.property.1
      L ⋙ CochainComplex.kFlatTensor X.obj ≅ MonoidalCategory.tensorLeft X ⋙ L :=
    let : X.obj.IsKFlat := X.property.1
    Functor.isoWhiskerRight eL (CochainComplex.kFlatTensor X.obj) ≪≫
      (Functor.associator (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) (DQ R) (CochainComplex.kFlatTensor X.obj)).symm ≪≫
      Functor.isoWhiskerLeft (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) X.obj.kFlatTensorModelIso ≪≫
      (Functor.associator (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) (MonoidalCategory.tensorLeft X.obj) (DQ R)) ≪≫
      (Functor.associator (MonoidalCategory.tensorLeft X) (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) (DQ R)).symm ≪≫
      Functor.isoWhiskerLeft (MonoidalCategory.tensorLeft X) eL.symm
  let eModel (X : (FSQ R)) :
      let : X.obj.IsKFlat := X.property.1
      MonoidalCategory.tensorLeft ((DQ R).obj X.obj) ≅ CochainComplex.kFlatTensor X.obj :=
    let : X.obj.IsKFlat := X.property.1
    let : Localization.Lifting L WPc (MonoidalCategory.tensorLeft X ⋙ L)
        (MonoidalCategory.tensorLeft (L.obj X)) := ⟨monoidalLiftIso X⟩
    let : Localization.Lifting L WPc (MonoidalCategory.tensorLeft X ⋙ L)
        (CochainComplex.kFlatTensor X.obj) := ⟨modelLiftIso X⟩
    ((MonoidalCategory.curriedTensor (DerivedCategory A)).mapIso (eL.app X)).symm ≪≫
      Localization.liftNatIso L WPc
        (MonoidalCategory.tensorLeft X ⋙ L) (MonoidalCategory.tensorLeft X ⋙ L)
        (MonoidalCategory.tensorLeft (L.obj X)) (CochainComplex.kFlatTensor X.obj)
        (Iso.refl _)
  have eModel_app_L (X Y : (FSQ R)) :
      let : X.obj.IsKFlat := X.property.1
      (eModel X).hom.app (L.obj Y) =
        ((eL.inv.app X) ▷ L.obj Y) ≫
          (Localization.Monoidal.μ L WPc (Iso.refl _) X Y).hom ≫
          (modelLiftIso X).inv.app Y := by
    let : X.obj.IsKFlat := X.property.1
    let : Localization.Lifting L WPc (MonoidalCategory.tensorLeft X ⋙ L)
        (MonoidalCategory.tensorLeft (L.obj X)) := ⟨monoidalLiftIso X⟩
    let : Localization.Lifting L WPc (MonoidalCategory.tensorLeft X ⋙ L)
        (CochainComplex.kFlatTensor X.obj) := ⟨modelLiftIso X⟩
    dsimp [eModel]
    congr 1
    rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
    dsimp [monoidalLiftIso]
    rw [Category.id_comp]
  have eModel_nat {X₁ X₂ : (FSQ R)} (u : X₁ ⟶ X₂) :
      let : X₁.obj.IsKFlat := X₁.property.1
      let : X₂.obj.IsKFlat := X₂.property.1
      ((MonoidalCategory.curriedTensor (DerivedCategory A)).map ((DQ R).map u.hom)) ≫
          (eModel X₂).hom =
        (eModel X₁).hom ≫ CochainComplex.kFlatTensorMap u.hom := by
    let : X₁.obj.IsKFlat := X₁.property.1
    let : X₂.obj.IsKFlat := X₂.property.1
    apply Localization.natTrans_ext L WPc
    intro Y
    dsimp
    rw [eModel_app_L X₁ Y, eModel_app_L X₂ Y]
    have hnatL : (DQ R).map u.hom ≫ eL.inv.app X₂ = eL.inv.app X₁ ≫ L.map u := by
      simpa using eL.inv.naturality u
    rw [← comp_whiskerRight_assoc, hnatL, comp_whiskerRight_assoc]
    have hμL : L.map u ▷ L.obj Y ≫ (Localization.Monoidal.μ L WPc (Iso.refl _) X₂ Y).hom =
        (Localization.Monoidal.μ L WPc (Iso.refl _) X₁ Y).hom ≫ L.map (u ▷ Y) :=
      Localization.Monoidal.μ_natural_left L WPc (Iso.refl _) u Y
    have hμL' : L.map u ▷ L.obj Y ≫
        ((Localization.Monoidal.μ L WPc (Iso.refl _) X₂ Y).hom ≫ (modelLiftIso X₂).inv.app Y) =
        (Localization.Monoidal.μ L WPc (Iso.refl _) X₁ Y).hom ≫
          (L.map (u ▷ Y) ≫ (modelLiftIso X₂).inv.app Y) := by
      rw [← Category.assoc, hμL, Category.assoc]
    rw [hμL']
    simp only [Category.assoc]
    rw [cancel_epi (eL.inv.app X₁ ▷ L.obj Y),
      cancel_epi ((Localization.Monoidal.μ L WPc (Iso.refl _) X₁ Y).hom)]
    dsimp [modelLiftIso]
    have hk := CochainComplex.kFlatTensorMap_app_Q_comp u.hom Y.obj
    have hnatk := (CochainComplex.kFlatTensorMap u.hom).naturality (eL.inv.app Y)
    dsimp at hnatk
    have h1 := eL.hom.naturality (u ▷ Y)
    dsimp [eL] at h1
    simp only [Category.assoc]
    rw [hnatk]
    simp only [← Category.assoc]
    rw [cancel_mono (X₂.obj.kFlatTensor.map (eL.inv.app Y))]
    simp only [Category.id_comp, Category.comp_id]
    have heL₁ : eL.hom.app (X₂ ⊗ Y) = eQ.hom.app (X₂.obj ⊗ Y.obj) := rfl
    have heL₂ : eL.hom.app (X₁ ⊗ Y) = eQ.hom.app (X₁.obj ⊗ Y.obj) := rfl
    rw [heL₁, heL₂]
    simp only [← Category.assoc]
    rw [h1]
    simp only [Category.assoc]
    rw [cancel_epi (eQ.hom.app (X₁.obj ⊗ Y.obj))]
    have hk' : (CochainComplex.kFlatTensorMap u.hom).app ((DQ R).obj Y.obj) ≫
        (X₂.obj.kFlatTensorModelIso.hom).app Y.obj =
        (X₁.obj.kFlatTensorModelIso.hom).app Y.obj ≫
          (DQ R).map (HomologicalComplex.tensorHom u.hom (𝟙 Y.obj)) := hk
    rw [← cancel_mono (X₂.obj.kFlatTensorModelIso.hom.app Y.obj)]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id_app, hk']
    simp only [Category.comp_id, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    erw [Category.comp_id ((DQ R).map (u.hom ▷ Y.obj)),
      Category.id_comp ((DQ R).map (HomologicalComplex.tensorHom u.hom (𝟙 Y.obj)))]
    rfl
  exact ⟨eModel, eModel_nat⟩

private theorem derived_mu_exists
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
    [MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))] :
    ∀ (eModel : ∀ (X : (FSQ R)),
        let : X.obj.IsKFlat := X.property.1
        MonoidalCategory.tensorLeft ((DQ R).obj X.obj) ≅ CochainComplex.kFlatTensor X.obj),
    ∀ (eModel_nat : ∀ {X₁ X₂ : (FSQ R)} (uu : X₁ ⟶ X₂),
        let : X₁.obj.IsKFlat := X₁.property.1
        let : X₂.obj.IsKFlat := X₂.property.1
        ((MonoidalCategory.curriedTensor (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))).map ((DQ R).map uu.hom)) ≫
            (eModel X₂).hom =
          (eModel X₁).hom ≫ CochainComplex.kFlatTensorMap uu.hom),
    ∃ μ : ∀ (X Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
        (DQ R).obj X ⊗ (DQ R).obj Z ⟶ (DQ R).obj (X ⊗ Z),
      (∀ (X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
        {Z₁ Z₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (g : Z₁ ⟶ Z₂),
        ((DQ R).obj X ◁ (DQ R).map g) ≫ μ X Z₂ = μ X Z₁ ≫ (DQ R).map (X ◁ g)) ∧
      (∀ {X₁ X₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
        (f : X₁ ⟶ X₂) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
        ((DQ R).map f ▷ (DQ R).obj Z) ≫ μ X₂ Z = μ X₁ Z ≫ (DQ R).map (f ▷ Z)) ∧
      (∀ (P : (FSQ R)) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
        let : P.obj.IsKFlat := P.property.1
        μ P.obj Z = (eModel P).hom.app ((DQ R).obj Z) ≫ P.obj.kFlatTensorModelIso.hom.app Z) := by
  intro eModel eModel_nat
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let W0 := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  -- Choose a flat K-flat resolution for every complex `X`
  let res (X : CochainComplex A ℤ) : FlatKResolution R X :=
    Classical.choice ((FlatKResolution.exists R).1 X)
  let resObj (X : CochainComplex A ℤ) : (FSQ R) :=
    ⟨(res X).P, ⟨(res X).kFlat, (res X).flat_terms⟩⟩
  let μ (X Z : CochainComplex A ℤ) : (DQ R).obj X ⊗ (DQ R).obj Z ⟶ (DQ R).obj (X ⊗ Z) :=
    let : (resObj X).obj.IsKFlat := (resObj X).property.1
    let : IsIso ((DQ R).map (res X).toK) := Localization.inverts (DQ R) W0 (res X).toK (res X).quasi_iso
    ((asIso ((DQ R).map (res X).toK)).inv ▷ (DQ R).obj Z) ≫
      (eModel (resObj X)).hom.app ((DQ R).obj Z) ≫
      (resObj X).obj.kFlatTensorModelIso.hom.app Z ≫
      (DQ R).map ((res X).toK ▷ Z)
  have hμ_right (X : CochainComplex A ℤ) {Z₁ Z₂ : CochainComplex A ℤ} (g : Z₁ ⟶ Z₂) :
      ((DQ R).obj X ◁ (DQ R).map g) ≫ μ X Z₂ = μ X Z₁ ≫ (DQ R).map (X ◁ g) := by
    let : (resObj X).obj.IsKFlat := (resObj X).property.1
    let : IsIso ((DQ R).map (res X).toK) := Localization.inverts (DQ R) W0 (res X).toK (res X).quasi_iso
    dsimp [μ]
    rw [whisker_exchange_assoc]
    have h1 := (eModel (resObj X)).hom.naturality ((DQ R).map g)
    dsimp at h1
    rw [reassoc_of% h1]
    have h2 := (resObj X).obj.kFlatTensorModelIso.hom.naturality g
    dsimp at h2
    rw [reassoc_of% h2]
    simp only [Category.assoc]
    congr 3
    change (DQ R).map ((res X).P ◁ g) ≫ (DQ R).map ((res X).toK ▷ Z₂) =
      (DQ R).map ((res X).toK ▷ Z₁) ≫ (DQ R).map (X ◁ g)
    rw [← (DQ R).map_comp, ← (DQ R).map_comp, MonoidalCategory.whisker_exchange]
  have hμ_left {X₁ X₂ : CochainComplex A ℤ} (f : X₁ ⟶ X₂) (Z : CochainComplex A ℤ) :
      ((DQ R).map f ▷ (DQ R).obj Z) ≫ μ X₂ Z = μ X₁ Z ≫ (DQ R).map (f ▷ Z) := by
    let : (resObj X₁).obj.IsKFlat := (resObj X₁).property.1
    let : (resObj X₂).obj.IsKFlat := (resObj X₂).property.1
    haveI hIso1 : IsIso ((DQ R).map (res X₁).toK) := Localization.inverts (DQ R) W0 (res X₁).toK (res X₁).quasi_iso
    haveI hIso2 : IsIso ((DQ R).map (res X₂).toK) := Localization.inverts (DQ R) W0 (res X₂).toK (res X₂).quasi_iso
    dsimp [μ]
    rw [← cancel_epi ((DQ R).map (res X₁).toK ▷ (DQ R).obj Z)]
    have h := derived_h_inv R eModel eModel_nat (resObj X₁) (resObj X₂) X₂
      ((res X₁).toK ≫ f) (res X₂).toK Z (resObj X₁).property.1 (resObj X₂).property.1 hIso2
    calc
      (DQ R).map (res X₁).toK ▷ (DQ R).obj Z ≫ (DQ R).map f ▷ (DQ R).obj Z ≫
          (asIso ((DQ R).map (res X₂).toK)).inv ▷ (DQ R).obj Z ≫
          (eModel (resObj X₂)).hom.app ((DQ R).obj Z) ≫
          (resObj X₂).obj.kFlatTensorModelIso.hom.app Z ≫ (DQ R).map ((res X₂).toK ▷ Z)
          = ((DQ R).map ((res X₁).toK ≫ f) ≫ (asIso ((DQ R).map (res X₂).toK)).inv) ▷ (DQ R).obj Z ≫
              (eModel (resObj X₂)).hom.app ((DQ R).obj Z) ≫
              (resObj X₂).obj.kFlatTensorModelIso.hom.app Z ≫ (DQ R).map ((res X₂).toK ▷ Z) := by
            simp only [(DQ R).map_comp, comp_whiskerRight, Category.assoc]
      _ = (eModel (resObj X₁)).hom.app ((DQ R).obj Z) ≫
            (resObj X₁).obj.kFlatTensorModelIso.hom.app Z ≫ (DQ R).map (((res X₁).toK ≫ f) ▷ Z) := h
      _ = (DQ R).map (res X₁).toK ▷ (DQ R).obj Z ≫
            ((asIso ((DQ R).map (res X₁).toK)).inv ▷ (DQ R).obj Z ≫
              (eModel (resObj X₁)).hom.app ((DQ R).obj Z) ≫
              (resObj X₁).obj.kFlatTensorModelIso.hom.app Z ≫ (DQ R).map ((res X₁).toK ▷ Z)) ≫
            (DQ R).map (f ▷ Z) := by
            have hid : (DQ R).map (res X₁).toK ▷ (DQ R).obj Z ≫ inv ((DQ R).map (res X₁).toK) ▷ (DQ R).obj Z =
                𝟙 ((DQ R).obj (res X₁).P ⊗ (DQ R).obj Z) := by
              rw [← comp_whiskerRight, IsIso.hom_inv_id, id_whiskerRight]
            have ht := congrArg (DQ R).map (comp_whiskerRight (res X₁).toK f Z).symm
            simp only [Category.assoc, ← (DQ R).map_comp, ht, asIso_inv]
            conv_rhs => simp only [← Category.assoc, hid, Category.id_comp]
            exact (Category.assoc _ _ _).symm
  have hμ_pc (P : (FSQ R)) (Z : CochainComplex A ℤ) :
      let : P.obj.IsKFlat := P.property.1
      μ P.obj Z = (eModel P).hom.app ((DQ R).obj Z) ≫ P.obj.kFlatTensorModelIso.hom.app Z := by
    let : P.obj.IsKFlat := P.property.1
    let : (resObj P.obj).obj.IsKFlat := (resObj P.obj).property.1
    haveI hIso : IsIso ((DQ R).map (res P.obj).toK) :=
      Localization.inverts (DQ R) W0 (res P.obj).toK (res P.obj).quasi_iso
    have h := derived_h_inv R eModel eModel_nat P (resObj P.obj) P.obj (𝟙 P.obj) (res P.obj).toK Z
      P.property.1 (resObj P.obj).property.1 hIso
    dsimp [μ]
    rw [CategoryTheory.Functor.map_id (DQ R) P.obj, Category.id_comp, id_whiskerRight,
        asIso_inv] at h
    have hshow : (DQ R).map (𝟙 (P.obj ⊗ Z)) = 𝟙 ((DQ R).obj (P.obj ⊗ Z)) :=
      CategoryTheory.Functor.map_id (DQ R) (P.obj ⊗ Z)
    rw [hshow] at h
    erw [Category.comp_id] at h
    exact h
  exact ⟨μ, hμ_right, hμ_left, hμ_pc⟩

private theorem derived_alpha_exists_of_iso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
    [MonoidalCategory (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))]
    [MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))]
    :
    ∀ (μ : ∀ (X Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
      (DQ R).obj X ⊗ (DQ R).obj Z ⟶ (DQ R).obj (X ⊗ Z)),
    ∀ (hμ_right : ∀ (X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
      {Z₁ Z₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (g : Z₁ ⟶ Z₂),
      ((DQ R).obj X ◁ (DQ R).map g) ≫ μ X Z₂ = μ X Z₁ ≫ (DQ R).map (X ◁ g)),
    ∀ (hμ_left : ∀ {X₁ X₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
      (f : X₁ ⟶ X₂) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
      ((DQ R).map f ▷ (DQ R).obj Z) ≫ μ X₂ Z = μ X₁ Z ≫ (DQ R).map (f ▷ Z)),
    ∀ (eModel : ∀ (X : (FSQ R)),
        let : X.obj.IsKFlat := X.property.1
        MonoidalCategory.tensorLeft ((DQ R).obj X.obj) ≅ CochainComplex.kFlatTensor X.obj),
    ∀ (hμ_pc : ∀ (P : (FSQ R)) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
      let : P.obj.IsKFlat := P.property.1
      μ P.obj Z = (eModel P).hom.app ((DQ R).obj Z) ≫ P.obj.kFlatTensorModelIso.hom.app Z),
    ∀ (I : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) [I.IsKInjective]
      (E : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
      (eI : E ≅ (DQ R).obj I),
      ∃ α : (MonoidalClosed.internalHom.flip).obj I ⋙ DQ R ⟶
          (DQ R).op ⋙ (MonoidalClosed.internalHom.flip).obj E,
        (∀ X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
          MonoidalClosed.uncurry (α.app (op X)) =
            μ X ((ihom X).obj I) ≫ (DQ R).map ((ihom.ev X).app I) ≫ eI.inv) ∧
        (∀ P : (FSQ R), IsIso (α.app (op P.obj))) := by
  intro μ hμ_right hμ_left eModel hμ_pc I _instI E eI
  let A := SheafOfModules.{u} (ringCatSheaf R)
  let D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A :=
    (MonoidalClosed.internalHom.flip).obj E
  let α : (MonoidalClosed.internalHom.flip).obj I ⋙ DQ R ⟶ (DQ R).op ⋙ D :=
    { app := fun X =>
        MonoidalClosed.curry
          (μ X.unop ((ihom X.unop).obj I) ≫ (DQ R).map ((ihom.ev X.unop).app I) ≫ eI.inv)
      naturality := fun {X Y} f => by
        dsimp [D]
        rw [MonoidalClosed.internalHom_map, MonoidalClosed.internalHom_map]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry]
        rw [reassoc_of% (hμ_right Y.unop ((MonoidalClosed.pre f.unop).app I))]
        rw [Quiver.Hom.unop_op]
        show μ Y.unop ((ihom X.unop).obj I) ≫ (DQ R).map (unop Y ◁ (pre f.unop).app I) ≫
            (DQ R).map ((ihom.ev Y.unop).app I) ≫ eI.inv =
          (DQ R).map f.unop ▷ (DQ R).obj ((ihom X.unop).obj I) ≫ μ X.unop ((ihom X.unop).obj I) ≫
            (DQ R).map ((ihom.ev X.unop).app I) ≫ eI.inv
        rw [reassoc_of% (hμ_left f.unop ((ihom X.unop).obj I))]
        rw [reassoc_of% (Functor.map_comp (DQ R) _ _).symm, reassoc_of% (Functor.map_comp (DQ R) _ _).symm]
        apply congrArg (fun m => μ Y.unop ((ihom X.unop).obj I) ≫ (m ≫ eI.inv))
        exact congrArg (DQ R).map (MonoidalClosed.id_tensor_pre_app_comp_ev f.unop I) }
  have hα_unc : ∀ X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ,
      MonoidalClosed.uncurry (α.app (op X)) =
        μ X ((ihom X).obj I) ≫ (DQ R).map ((ihom.ev X).app I) ≫ eI.inv := by
    intro X
    exact MonoidalClosed.uncurry_curry _
  have hα_iso : ∀ P : (FSQ R), IsIso (α.app (op P.obj)) :=
    derived_alpha_iso R I E μ hμ_right eModel hμ_pc eI α (fun P => hα_unc P.obj)
  exact ⟨α, hα_unc, hα_iso⟩

private theorem derived_alpha_exists
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
    :
    letI := derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derivedSheafMonoidalClosedData R
    ∀ (μ : ∀ (X Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
      (DQ R).obj X ⊗ (DQ R).obj Z ⟶ (DQ R).obj (X ⊗ Z)),
    ∀ (hμ_right : ∀ (X : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
      {Z₁ Z₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ} (g : Z₁ ⟶ Z₂),
      ((DQ R).obj X ◁ (DQ R).map g) ≫ μ X Z₂ = μ X Z₁ ≫ (DQ R).map (X ◁ g)),
    ∀ (hμ_left : ∀ {X₁ X₂ : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ}
      (f : X₁ ⟶ X₂) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
      ((DQ R).map f ▷ (DQ R).obj Z) ≫ μ X₂ Z = μ X₁ Z ≫ (DQ R).map (f ▷ Z)),
    ∀ (eModel : ∀ (X : (FSQ R)),
        let : X.obj.IsKFlat := X.property.1
        MonoidalCategory.tensorLeft ((DQ R).obj X.obj) ≅ CochainComplex.kFlatTensor X.obj),
    ∀ (hμ_pc : ∀ (P : (FSQ R)) (Z : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
      let : P.obj.IsKFlat := P.property.1
      μ P.obj Z = (eModel P).hom.app ((DQ R).obj Z) ≫ P.obj.kFlatTensorModelIso.hom.app Z),
    ∀ (I : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) [I.IsKInjective]
      (i : 𝟙_ (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) ⟶ I) [QuasiIso i],
      ∃ α : (MonoidalClosed.internalHom.flip).obj I ⋙ DQ R ⟶
          (DQ R).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _),
        ∀ P : (FSQ R), IsIso (α.app (op P.obj)) := by
  intro μ hμ_right hμ_left eModel hμ_pc I _instI i _instQi
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  let W0 := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let W := W0.op
  let := (SchemeFlatCochain.sourceData R).monoidal
  let L := (SchemeFlatCochain.localizationData R).functor
  let WPc := (SchemeFlatCochain.localizationData R).weakEquivalences
  let : ObjectProperty.IsMonoidal (fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) := flat_kflat_monoidal_closure R
  let : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
  let : WPc.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let : L.IsLocalization WPc := flatCochainLocalization R
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Qh := DerivedCategory.Qh (C := A)
  let eQ : q ⋙ Qh ≅ (DQ R) := DerivedCategory.quotientCompQhIso A
  let eL : L ≅ (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) ⋙ (DQ R) := Functor.isoWhiskerLeft (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) eQ
  -- Unit isomorphism `𝟙_ (DerivedCategory A) ≅ (DQ R).obj I`
  let eI : 𝟙_ (DerivedCategory A) ≅ (DQ R).obj I :=
    eL.app (𝟙_ (FSQ R)) ≪≫ asIso ((DQ R).map i)
  obtain ⟨α, _hα_unc, hα_iso⟩ :=
    derived_alpha_exists_of_iso R μ hμ_right hμ_left eModel hμ_pc I (𝟙_ (DerivedCategory A)) eI
  exact ⟨α, hα_iso⟩

private theorem derived_rightDerived_of_alpha_iso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
    :
    letI := derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := derivedSheafMonoidalClosedData R
    ∀ (I : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
      (α : (MonoidalClosed.internalHom.flip).obj I ⋙ DQ R ⟶
        (DQ R).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)),
      (∀ P : (FSQ R), IsIso (α.app (op P.obj))) →
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))))).IsRightDerivedFunctor α
        ((HomologicalComplex.quasiIso (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ)).op) := by
  intro I α hα_iso
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  let D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A :=
    (MonoidalClosed.internalHom.flip).obj (𝟙_ (DerivedCategory A))
  let W0 := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let W := W0.op
  let := (SchemeFlatCochain.sourceData R).monoidal
  let L := (SchemeFlatCochain.localizationData R).functor
  let WPc := (SchemeFlatCochain.localizationData R).weakEquivalences
  let : ObjectProperty.IsMonoidal (fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) := flat_kflat_monoidal_closure R
  let : (SchemeFlatCochain.sourceData R).flatKFlat.IsMonoidal := flat_kflat_monoidal_closure R
  let : WPc.IsMonoidal := flat_kflat_quasi_isomorphisms_monoidal R
  let : L.IsLocalization WPc := flatCochainLocalization R
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Qh := DerivedCategory.Qh (C := A)
  let eQ : q ⋙ Qh ≅ (DQ R) := DerivedCategory.quotientCompQhIso A
  let eL : L ≅ (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) ⋙ (DQ R) := Functor.isoWhiskerLeft (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)) eQ
  let res (X : CochainComplex A ℤ) : FlatKResolution R X :=
    Classical.choice ((FlatKResolution.exists R).1 X)
  let resObj (X : CochainComplex A ℤ) : (FSQ R) :=
    ⟨(res X).P, ⟨(res X).kFlat, (res X).flat_terms⟩⟩
  -- Step 4: Left Kan extension via localization `L.op : Pcᵒᵖ ⥤ (DerivedCategory A)ᵒᵖ`
  let : L.op.IsLocalization WPc.op := Functor.IsLocalization.op L WPc
  let αPc : (ObjectProperty.ι fun K => CochainComplex.IsKFlat K ∧ ∀ n, Flat R (K.X n)).op ⋙ ((MonoidalClosed.internalHom.flip).obj I ⋙ DQ R) ≅ L.op ⋙ D :=
    NatIso.ofComponents
      (fun X =>
        have : IsIso (α.app (op X.unop.obj)) := hα_iso X.unop
        asIso (α.app (op X.unop.obj)) ≪≫ D.mapIso (eL.app X.unop).op)
      (fun {X Y} f => by
        have h1 := α.naturality f.unop.hom.op
        have h2 := eL.hom.naturality f.unop
        dsimp [eL] at h1 h2 ⊢
        show (DQ R).map ((internalHom.map f.unop.hom.op).app I) ≫ α.app (op (unop Y).obj) ≫
            D.map ((eQ.hom.app (unop Y).obj).op) =
          (α.app (op (unop X).obj) ≫ D.map ((eQ.hom.app (unop X).obj).op)) ≫ (L.op ⋙ D).map f
        rw [← Category.assoc, h1]
        conv_lhs => rw [Category.assoc]
        conv_rhs => rw [Category.assoc]
        show α.app (op (unop X).obj) ≫ (D.map ((DQ R).map f.unop.hom).op ≫ D.map ((eQ.hom.app (unop Y).obj).op)) =
          α.app (op (unop X).obj) ≫ (D.map ((eQ.hom.app (unop X).obj).op) ≫ D.map ((L.map f.unop).op))
        rw [← D.map_comp, ← D.map_comp]
        apply congrArg (fun m => α.app (op (unop X).obj) ≫ m)
        have h2op := congrArg Quiver.Hom.op h2
        rw [op_comp, op_comp] at h2op
        exact congrArg D.map h2op.symm)
  let mkLift (s : Functor.LeftExtension ((DQ R).op) ((MonoidalClosed.internalHom.flip).obj I ⋙ DQ R)) : L.op ⋙ D ⟶ L.op ⋙ s.right :=
    { app := fun X => αPc.inv.app X ≫ s.hom.app (op X.unop.obj) ≫ s.right.map (eL.hom.app X.unop).op
      naturality := fun {X Y} f => by
        have h1 := αPc.inv.naturality f
        have h2 := s.hom.naturality f.unop.hom.op
        have h3 := eL.hom.naturality f.unop
        show (L.op ⋙ D).map f ≫ (αPc.inv.app Y ≫ ((StructuredArrow.hom s).app (op (unop Y).obj) ≫ s.right.map ((eL.hom.app (unop Y)).op))) =
          ((αPc.inv.app X ≫ ((StructuredArrow.hom s).app (op (unop X).obj) ≫ s.right.map ((eL.hom.app (unop X)).op))) ≫ (L.op ⋙ s.right).map f)
        rw [← Category.assoc, h1]
        conv_lhs => rw [Category.assoc]
        show αPc.inv.app X ≫ ((internalHom.flip.obj I ⋙ DQ R).map f.unop.hom.op ≫
            ((StructuredArrow.hom s).app (op (unop Y).obj) ≫ s.right.map ((eL.hom.app (unop Y)).op))) =
          ((αPc.inv.app X ≫ ((StructuredArrow.hom s).app (op (unop X).obj) ≫ s.right.map ((eL.hom.app (unop X)).op))) ≫ (L.op ⋙ s.right).map f)
        nth_rewrite 2 [← Category.assoc]
        rw [h2]
        conv_lhs => rw [Category.assoc]
        show αPc.inv.app X ≫ ((StructuredArrow.hom s).app (op (unop X).obj) ≫
            (s.right.map ((DQ R).map f.unop.hom).op ≫ s.right.map ((eL.hom.app (unop Y)).op))) =
          ((αPc.inv.app X ≫ ((StructuredArrow.hom s).app (op (unop X).obj) ≫ s.right.map ((eL.hom.app (unop X)).op))) ≫ s.right.map ((L.map f.unop).op))
        rw [← s.right.map_comp, Category.assoc, Category.assoc, ← s.right.map_comp]
        apply congrArg (fun m => αPc.inv.app X ≫ ((StructuredArrow.hom s).app (op (unop X).obj) ≫ m))
        have h3op := congrArg Quiver.Hom.op h3
        rw [op_comp, op_comp] at h3op
        exact congrArg s.right.map h3op.symm }
  refine ⟨⟨⟨Limits.IsInitial.ofUniqueHom ?_ ?_⟩⟩⟩
  · intro s
    let τ : D ⟶ s.right :=
      Localization.liftNatTrans L.op WPc.op (L.op ⋙ D) (L.op ⋙ s.right) D s.right (mkLift s)
    refine StructuredArrow.homMk τ ?_
    ext X
    let S := res X.unop
    let P := resObj X.unop
    have hP : α.app (op P.obj) ≫ τ.app (op ((DQ R).obj P.obj)) = s.hom.app (op P.obj) := by
      have hL := Localization.liftNatTrans_app L.op WPc.op (L.op ⋙ D) (L.op ⋙ s.right) D s.right
        (mkLift s) (op P)
      dsimp [τ, mkLift, αPc] at hL
      have hnat := τ.naturality (eL.hom.app P).op
      dsimp [τ] at hnat
      have : IsIso (α.app (op P.obj)) := hα_iso P
      rw [← cancel_mono (s.right.map (eL.hom.app P).op), Category.assoc, ← hnat]
      dsimp [τ, mkLift, αPc] at ⊢
      erw [hL]
      simp only [Category.assoc, ← D.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id,
        D.map_id, Category.comp_id, Category.id_comp, IsIso.hom_inv_id_assoc]
      rw [reassoc_of% (Functor.map_comp _ _ _).symm]
      have hmid : ∀ Q : FSQ R, (eL.hom.app Q).op ≫ (eL.app Q).op.inv = 𝟙 _ := by
        intro Q
        simp
      rw [hmid]
      simp
    have : IsIso ((DQ R).map S.toK) := Localization.inverts (DQ R) W0 S.toK S.quasi_iso
    have : IsIso (s.right.map ((DQ R).map S.toK).op) := inferInstance
    rw [← cancel_mono (s.right.map ((DQ R).map S.toK).op)]
    have hnatτ := τ.naturality ((DQ R).map S.toK).op
    have hnatα := α.naturality S.toK.op
    have hnats := s.hom.naturality S.toK.op
    show (α.app (op (unop X)) ≫ τ.app (op ((DQ R).obj (unop X)))) ≫ s.right.map ((DQ R).map S.toK).op =
      s.hom.app (op (unop X)) ≫ s.right.map ((DQ R).map S.toK).op
    rw [Category.assoc, ← hnatτ]
    show α.app (op (unop X)) ≫ (D.map (((DQ R).op).map S.toK.op) ≫ τ.app (op ((DQ R).obj S.P))) =
      s.hom.app (op (unop X)) ≫ s.right.map ((DQ R).map S.toK).op
    rw [reassoc_of% hnatα.symm]
    erw [hP]
    exact hnats
  · intro s m
    ext X
    let τ : D ⟶ s.right :=
      Localization.liftNatTrans L.op WPc.op (L.op ⋙ D) (L.op ⋙ s.right) D s.right (mkLift s)
    have hm : m.right = τ := by
      apply Localization.natTrans_ext L.op WPc.op
      intro P
      have hL := Localization.liftNatTrans_app L.op WPc.op (L.op ⋙ D) (L.op ⋙ s.right) D s.right
        (mkLift s) P
      dsimp [τ, mkLift, αPc] at hL ⊢
      rw [hL]
      have hmw := congr_app m.w (op P.unop.obj)
      have hnat := m.right.naturality (eL.hom.app P.unop).op
      have : IsIso (α.app (op P.unop.obj)) := hα_iso P.unop
      rw [← cancel_epi (D.map (eL.hom.app P.unop).op), ← cancel_epi (α.app (op P.unop.obj))]
      simp only [Category.assoc, ← D.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id,
        D.map_id, Category.comp_id, IsIso.hom_inv_id_assoc]
      erw [hnat]
      have hmw' : α.app (op (unop P).obj) ≫ (StructuredArrow.Hom.right m).app
            (op ((DQ R).obj (unop P).obj)) =
          s.hom.app (op (unop P).obj) := hmw
      rw [← Category.assoc]
      erw [hmw']
      simp only [Category.assoc, ← D.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id,
        D.map_id, Category.comp_id, Category.id_comp, IsIso.hom_inv_id_assoc]
      rw [reassoc_of% (Functor.map_comp _ _ _).symm]
      have hmid : ∀ Q : FSQ R, (eL.hom.app Q).op ≫ (eL.app Q).op.inv = 𝟙 _ := by
        intro Q
        simp
      rw [hmid]
      simp
    exact congr_app hm X


@[blueprint "derived_sheaf_dual_right_derived"]
theorem derivedSheafDual_rightDerived
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
    (I : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (i : 𝟙_ (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) ⟶ I)
    [QuasiIso i] [I.IsKInjective] :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    letI := derived_monoidal_structure R
    letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
    let F := (MonoidalClosed.internalHom.flip).obj I ⋙ DerivedCategory.Q (C := A)
    let Q := (DerivedCategory.Q (C := A)).op
    ∃ α : F ⟶ Q ⋙ (CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _),
      ((CategoryTheory.MonoidalClosed.internalHom.flip).obj (𝟙_ _)).IsRightDerivedFunctor α
        ((HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).op) := by
  intro A F Q
  letI := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory A) := derivedSheafMonoidalClosedData R
  obtain ⟨eModel, eModel_nat⟩ := derived_eModel_exists R
  obtain ⟨μ, hμ_right, hμ_left, hμ_pc⟩ := derived_mu_exists R eModel eModel_nat
  obtain ⟨α, hα_iso⟩ :=
    derived_alpha_exists R μ hμ_right hμ_left eModel hμ_pc I i
  exact ⟨α, derived_rightDerived_of_alpha_iso R I α hα_iso⟩

/-- For a K-injective complex `I`, an object `E` of the derived category with an
isomorphism `E ≅ Q.obj I`, there is a natural transformation from the derived image of the
internal Hom complex into `I` to the contravariant derived internal Hom functor into `E`,
which is an isomorphism at every complex that is K-flat with flat terms. -/
theorem derivedSheafDual_alpha_exists_of_iso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    [MonoidalClosed (CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)]
    (I : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    [I.IsKInjective]
    (E : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))
    (eI : E ≅ (DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))).obj I) :
    letI := derived_monoidal_structure R
    ∀ [MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R)))],
      ∃ α : (MonoidalClosed.internalHom.flip).obj I ⋙
            DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R)) ⟶
          (DerivedCategory.Q (C := SheafOfModules.{u} (ringCatSheaf R))).op ⋙
            (MonoidalClosed.internalHom.flip).obj E,
        ∀ (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ),
          CochainComplex.IsKFlat P → (∀ n, Flat R (P.X n)) →
          IsIso (α.app (op P)) := by
  intro _inst
  letI := derived_monoidal_structure R
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) := _inst
  obtain ⟨eModel, eModel_nat⟩ := derived_eModel_exists R
  obtain ⟨μ, hμ_right, hμ_left, hμ_pc⟩ := derived_mu_exists R eModel eModel_nat
  obtain ⟨α, _hα_unc, hα_iso⟩ :=
    derived_alpha_exists_of_iso R μ hμ_right hμ_left eModel hμ_pc I E eI
  exact ⟨α, fun P hP hflat => hα_iso ⟨P, ⟨hP, hflat⟩⟩⟩

end HodgeAtoms
