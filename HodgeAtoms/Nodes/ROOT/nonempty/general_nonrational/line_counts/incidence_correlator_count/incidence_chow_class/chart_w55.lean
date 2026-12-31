module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w55.comp_public.chartW55
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.Topology.Sheaves.Presheaf

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

lemma chartW55_basic (r s : Fin 6) :
    let P5_std := (standardProjectiveO1 5).1
    IsOpenImmersion (chartW55 r s) ∧
    (chartW55 r s).opensRange =
      (pullback.fst P5_std.hom P5_std.hom ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r) ⊓
      (pullback.snd P5_std.hom P5_std.hom ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) ∧
    chartW55 r s ≫ pullback.fst P5_std.hom P5_std.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl).toRingHom) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) r ∧
    chartW55 r s ≫ pullback.snd P5_std.hom P5_std.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) s := by
  intro P5_std
  let W55 := pullback P5_std.hom P5_std.hom
  have hOpen : IsOpenImmersion (chartW55 r s) := inferInstance
  have hFst : chartW55 r s ≫ pullback.fst P5_std.hom P5_std.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl).toRingHom) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) r := by
    unfold chartW55
    rw [Category.assoc, Category.assoc, pullback.lift_fst]
    erw [pullbackSpecIso_inv_fst_assoc]
    erw [← Category.assoc, ← Spec.map_comp]
    congr 2
    rw [← CommRingCat.ofHom_comp]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have hSnd : chartW55 r s ≫ pullback.snd P5_std.hom P5_std.hom =
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) s := by
    unfold chartW55
    rw [Category.assoc, Category.assoc, pullback.lift_snd]
    erw [pullbackSpecIso_inv_snd_assoc]
    erw [← Category.assoc, ← Spec.map_comp]
    congr 2
    rw [← CommRingCat.ofHom_comp]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro j; simp
  have hRange : (chartW55 r s).opensRange =
      (pullback.fst P5_std.hom P5_std.hom ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r) ⊓
      (pullback.snd P5_std.hom P5_std.hom ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s) := by
    ext w
    change w ∈ Set.range (chartW55 r s) ↔
      pullback.fst P5_std.hom P5_std.hom w ∈ ProjectiveSpace.U 5 ℂ r ∧
      pullback.snd P5_std.hom P5_std.hom w ∈ ProjectiveSpace.U 5 ℂ s
    constructor
    · rintro ⟨p, rfl⟩
      rw [← Scheme.Hom.comp_apply, hFst, ← Scheme.Hom.comp_apply, hSnd]
      simp only [Scheme.Hom.comp_apply, ← ProjectiveSpace.opensRange_chart]
      exact ⟨Set.mem_range_self _, Set.mem_range_self _⟩
    · rintro ⟨h1, h2⟩
      rw [← ProjectiveSpace.opensRange_chart] at h1 h2
      obtain ⟨x1, hx1⟩ := h1
      obtain ⟨x2, hx2⟩ := h2
      -- Lift `Spec κ(w) ⟶ W55` through `chartW55 r s` via `IsOpenImmersion.lift` on `chart r` and `chart s`!
      let gW : Spec (W55.residueField w) ⟶ W55 := W55.fromSpecResidueField w
      have hg1Range : Set.range (gW ≫ pullback.fst P5_std.hom P5_std.hom) ⊆
          Set.range (ProjectiveSpace.chart (n := 5) (R := ℂ) r) := by
        rintro _ ⟨z, rfl⟩
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        exact ⟨x1, hx1⟩
      have hg2Range : Set.range (gW ≫ pullback.snd P5_std.hom P5_std.hom) ⊆
          Set.range (ProjectiveSpace.chart (n := 5) (R := ℂ) s) := by
        rintro _ ⟨z, rfl⟩
        rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
        exact ⟨x2, hx2⟩
      let g1 := IsOpenImmersion.lift (ProjectiveSpace.chart (n := 5) (R := ℂ) r)
        (gW ≫ pullback.fst P5_std.hom P5_std.hom) hg1Range
      let g2 := IsOpenImmersion.lift (ProjectiveSpace.chart (n := 5) (R := ℂ) s)
        (gW ≫ pullback.snd P5_std.hom P5_std.hom) hg2Range
      let fA : Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ)) ⟶ Spec (CommRingCat.of ℂ) :=
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)))
      have hg12 : g1 ≫ fA = g2 ≫ fA := by
        have h1 : g1 ≫ ProjectiveSpace.chart (n := 5) (R := ℂ) r = gW ≫ pullback.fst P5_std.hom P5_std.hom :=
          IsOpenImmersion.lift_fac _ _ _
        have h2 : g2 ≫ ProjectiveSpace.chart (n := 5) (R := ℂ) s = gW ≫ pullback.snd P5_std.hom P5_std.hom :=
          IsOpenImmersion.lift_fac _ _ _
        have h1c : ProjectiveSpace.chart (n := 5) (R := ℂ) r ≫ P5_std.hom = fA := (chart_comp_properties r).1
        have h2c : ProjectiveSpace.chart (n := 5) (R := ℂ) s ≫ P5_std.hom = fA := (chart_comp_properties s).1
        calc g1 ≫ fA = g1 ≫ (ProjectiveSpace.chart (n := 5) (R := ℂ) r ≫ P5_std.hom) := by rw [h1c]
          _ = (g1 ≫ ProjectiveSpace.chart (n := 5) (R := ℂ) r) ≫ P5_std.hom := (Category.assoc _ _ _).symm
          _ = (gW ≫ pullback.fst P5_std.hom P5_std.hom) ≫ P5_std.hom := by rw [h1]; rfl
          _ = gW ≫ pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom := Category.assoc _ _ _
          _ = gW ≫ pullback.snd P5_std.hom P5_std.hom ≫ P5_std.hom := by rw [pullback.condition]
          _ = (gW ≫ pullback.snd P5_std.hom P5_std.hom) ≫ P5_std.hom := (Category.assoc _ _ _).symm
          _ = (g2 ≫ ProjectiveSpace.chart (n := 5) (R := ℂ) s) ≫ P5_std.hom := by rw [← h2]; rfl
          _ = g2 ≫ (ProjectiveSpace.chart (n := 5) (R := ℂ) s ≫ P5_std.hom) := Category.assoc _ _ _
          _ = g2 ≫ fA := by rw [h2c]
      let eIso : Spec (CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)) ≅ pullback fA fA :=
        (Scheme.Spec.mapIso (MvPolynomial.tensorEquivSum ℂ (Fin 5) (Fin 5) ℂ).toCommRingCatIso.op) ≪≫
          (pullbackSpecIso ℂ (MvPolynomial (Fin 5) ℂ) (MvPolynomial (Fin 5) ℂ)).symm
      let gChart : Spec (W55.residueField w) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)) :=
        pullback.lift g1 g2 hg12 ≫ eIso.inv
      have hgChart_comp : gChart ≫ chartW55 r s = gW := by
        have heCancel : eIso.inv ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.tensorEquivSum ℂ (Fin 5) (Fin 5) ℂ).toRingHom) ≫
            (pullbackSpecIso ℂ (MvPolynomial (Fin 5) ℂ) (MvPolynomial (Fin 5) ℂ)).inv = 𝟙 _ := by
          dsimp only [eIso]
          change ((pullbackSpecIso ℂ (MvPolynomial (Fin 5) ℂ) (MvPolynomial (Fin 5) ℂ)).hom ≫
            (Scheme.Spec.mapIso (MvPolynomial.tensorEquivSum ℂ (Fin 5) (Fin 5) ℂ).toCommRingCatIso.op).inv) ≫
            (Scheme.Spec.mapIso (MvPolynomial.tensorEquivSum ℂ (Fin 5) (Fin 5) ℂ).toCommRingCatIso.op).hom ≫
            (pullbackSpecIso ℂ (MvPolynomial (Fin 5) ℂ) (MvPolynomial (Fin 5) ℂ)).inv = 𝟙 _
          rw [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
        let pm : pullback fA fA ⟶ W55 :=
          pullback.map fA fA P5_std.hom P5_std.hom
            (ProjectiveSpace.chart (n := 5) (R := ℂ) r)
            (ProjectiveSpace.chart (n := 5) (R := ℂ) s) (𝟙 (Spec (CommRingCat.of ℂ)))
            (by rw [Category.comp_id]; exact (chart_comp_properties r).1.symm)
            (by rw [Category.comp_id]; exact (chart_comp_properties s).1.symm)
        have hEqMap : gChart ≫ chartW55 r s = pullback.lift g1 g2 hg12 ≫ pm := by
          dsimp only [gChart, chartW55]
          change (pullback.lift g1 g2 hg12 ≫ eIso.inv) ≫
            Spec.map (CommRingCat.ofHom (MvPolynomial.tensorEquivSum ℂ (Fin 5) (Fin 5) ℂ).toRingHom) ≫
            (pullbackSpecIso ℂ (MvPolynomial (Fin 5) ℂ) (MvPolynomial (Fin 5) ℂ)).inv ≫ pm =
            pullback.lift g1 g2 hg12 ≫ pm
          rw [Category.assoc, ← Category.assoc eIso.inv, ← Category.assoc (eIso.inv ≫ _),
            Category.assoc eIso.inv, heCancel, Category.id_comp]
        rw [hEqMap]
        apply pullback.hom_ext
        · have h1 : pm ≫ pullback.fst P5_std.hom P5_std.hom =
              pullback.fst fA fA ≫ ProjectiveSpace.chart (n := 5) (R := ℂ) r :=
            pullback.lift_fst _ _ _
          rw [Category.assoc, h1]
          erw [← Category.assoc, pullback.lift_fst]
          exact IsOpenImmersion.lift_fac (ProjectiveSpace.chart (n := 5) (R := ℂ) r) _ _
        · have h2 : pm ≫ pullback.snd P5_std.hom P5_std.hom =
              pullback.snd fA fA ≫ ProjectiveSpace.chart (n := 5) (R := ℂ) s :=
            pullback.lift_snd _ _ _
          rw [Category.assoc, h2]
          erw [← Category.assoc, pullback.lift_snd]
          exact IsOpenImmersion.lift_fac (ProjectiveSpace.chart (n := 5) (R := ℂ) s) _ _
      obtain ⟨z⟩ := (inferInstance : Nonempty (Spec (W55.residueField w)))
      refine ⟨gChart z, ?_⟩
      rw [← Scheme.Hom.comp_apply, hgChart_comp, Scheme.fromSpecResidueField_apply]
  exact ⟨hOpen, hRange, hFst, hSnd⟩

lemma chartW55_xDiv_eval (p : Spec (CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)))
    (gP : Spec ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).residueField p) ⟶ (standardProjectiveO1 5).1.left)
    (U : (standardProjectiveO1 5).1.left.Opens) (hgRange : ⊤ ≤ gP ⁻¹ᵁ U)
    (t : Fin 6) (hUle : U ≤ ProjectiveSpace.U 5 ℂ t)
    (ι : Fin 5 → Fin 5 ⊕ Fin 5)
    (hEq : gP = (Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename ι).toRingHom) ≫
      ProjectiveSpace.chart (n := 5) (R := ℂ) t)
    (k : Fin 6) :
    gP.appLE U ⊤ hgRange
      ((standardProjectiveO1 5).1.left.presheaf.map (homOfLE hUle).op
        (ProjectiveSpace.xDiv (n := 5) (R := ℂ) t k)) =
      ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p).appTop
        ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).inv
          (MvPolynomial.rename ι (Fin.insertNth (α := fun _ => MvPolynomial (Fin 5) ℂ) t 1 MvPolynomial.X k))) := by
  have h1 : gP.appLE U ⊤ hgRange
        ((standardProjectiveO1 5).1.left.presheaf.map (homOfLE hUle).op
          (ProjectiveSpace.xDiv (n := 5) (R := ℂ) t k)) =
      gP.appLE (ProjectiveSpace.U 5 ℂ t) ⊤ (hgRange.trans (Set.preimage_mono hUle))
        (ProjectiveSpace.xDiv t k) :=
    congrArg (fun φ => φ (ProjectiveSpace.xDiv t k)) (gP.map_appLE hgRange (homOfLE hUle).op)
  rw [h1]
  have hLeChart : ⊤ ≤ ProjectiveSpace.chart (n := 5) (R := ℂ) t ⁻¹ᵁ ProjectiveSpace.U 5 ℂ t := by
    rw [← ProjectiveSpace.opensRange_chart]; exact fun x _ => ⟨x, rfl⟩
  have hAssoc : gP = (((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename ι).toRingHom)) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) t) := hEq.trans (Category.assoc _ _ _).symm
  have hC1 := congrArg (fun φ => φ (ProjectiveSpace.xDiv t k))
    (Scheme.Hom.appLE_comp_appLE
      ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename ι).toRingHom))
      (ProjectiveSpace.chart (n := 5) (R := ℂ) t) (ProjectiveSpace.U 5 ℂ t) ⊤ ⊤ hLeChart le_rfl)
  have hC2 := congrArg
    (fun φ => φ ((ProjectiveSpace.chart (n := 5) (R := ℂ) t).appLE
      (ProjectiveSpace.U 5 ℂ t) ⊤ hLeChart (ProjectiveSpace.xDiv t k)))
    (Scheme.Hom.appLE_comp_appLE
      ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p)
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename ι).toRingHom)) ⊤ ⊤ ⊤ le_rfl le_rfl)
  simp only [ConcreteCategory.comp_apply] at hC1 hC2
  refine (congrArg (fun φ => φ (ProjectiveSpace.xDiv t k))
      (appLE_hom_eq_of_eq hAssoc (ProjectiveSpace.U 5 ℂ t) ⊤ _ _)).trans
    (hC1.symm.trans (hC2.symm.trans ?_))
  have hAppTop : ∀ {A B : Scheme.{0}} (f : A ⟶ B) (x : Γ(B, ⊤)),
      f.appLE ⊤ ⊤ le_rfl x = f.appTop x := fun f x => by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rfl
  rw [hAppTop, hAppTop]
  have hx := (chart_comp_properties t).2.1 k
  have hInv := congrArg (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5) ℂ))).inv hx
  have hhi := congrArg (fun φ => φ ((ProjectiveSpace.chart (n := 5) (R := ℂ) t).appLE
    (ProjectiveSpace.U 5 ℂ t) ⊤ hLeChart (ProjectiveSpace.xDiv t k)))
    (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5) ℂ))).hom_inv_id
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hhi
  rw [hhi] at hInv
  rw [hInv]
  have hNat := congrArg
    (fun φ : CommRingCat.of (MvPolynomial (Fin 5) ℂ) ⟶ _ =>
      φ (Fin.insertNth (α := fun _ => MvPolynomial (Fin 5) ℂ) t 1 MvPolynomial.X k))
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (MvPolynomial.rename ι).toRingHom))
  simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hNat
  exact congrArg _ hNat.symm

lemma chartW55_diag_mp (r s : Fin 6)
    (p : Spec (CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))) :
    let P5_std := (standardProjectiveO1 5).1
    let W55 := pullback P5_std.hom P5_std.hom
    let P5 : Scheme.{0} := _root_.ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let cmp := standardProjectiveComparison 5
    have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
      have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
        IsPullback.isoPullback_hom_fst _
      have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    let cmpW55 : W55 ⟶ Prod :=
      pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
        (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
    cmpW55 (chartW55 r s p) ∈ Set.range (pullback.diagonal toBaseP5) →
      ∀ a b : Fin 6, chartMinor r s a b ∈ p.asIdeal := by
  intro P5_std W55 P5 toBaseP5 Prod cmp hcmp cmpW55
  obtain ⟨_, hRange, hFst, hSnd⟩ := chartW55_basic r s
  rintro ⟨y, hy⟩
  let x := chartW55 r s p
  haveI : IsIso cmpW55 := by
    let invW : Prod ⟶ W55 :=
      pullback.map toBaseP5 toBaseP5 P5_std.hom P5_std.hom cmp.inv cmp.inv (𝟙 _)
        (by rw [Category.comp_id, ← hcmp, ← Category.assoc, cmp.inv_hom_id, Category.id_comp])
        (by rw [Category.comp_id, ← hcmp, ← Category.assoc, cmp.inv_hom_id, Category.id_comp])
    exact ⟨⟨invW, by apply pullback.hom_ext <;> simp [cmpW55, invW],
      by apply pullback.hom_ext <;> simp [cmpW55, invW]⟩⟩
  have hDiagResIso : IsIso ((pullback.diagonal toBaseP5).residueFieldMap y) :=
    AlgebraicGeometry.Scheme.Hom.isIso_residueFieldMap_of_surjectiveOnStalks _ y
  let eRes : Spec (W55.residueField x) ⟶ P5 :=
    Spec.map (W55.residueFieldCongr rfl).hom ≫
      Spec.map (cmpW55.residueFieldMap x) ≫
      Spec.map (Prod.residueFieldCongr hy).hom ≫
      Spec.map (inv ((pullback.diagonal toBaseP5).residueFieldMap y)) ≫
      P5.fromSpecResidueField y
  have heResDiag : eRes ≫ pullback.diagonal toBaseP5 = W55.fromSpecResidueField x ≫ cmpW55 := by
    dsimp only [eRes]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    rw [← Category.assoc (Spec.map (inv _)), ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id,
      Category.id_comp, Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Scheme.residueFieldCongr_fromSpecResidueField_assoc]
  have hFstSndX : W55.fromSpecResidueField x ≫ pullback.fst P5_std.hom P5_std.hom =
      W55.fromSpecResidueField x ≫ pullback.snd P5_std.hom P5_std.hom := by
    rw [← cancel_mono cmp.hom, Category.assoc, Category.assoc]
    have h1 : pullback.fst P5_std.hom P5_std.hom ≫ cmp.hom = cmpW55 ≫ pullback.fst toBaseP5 toBaseP5 := by
      dsimp only [cmpW55]; rw [pullback.lift_fst]
    have h2 : pullback.snd P5_std.hom P5_std.hom ≫ cmp.hom = cmpW55 ≫ pullback.snd toBaseP5 toBaseP5 := by
      dsimp only [cmpW55]; rw [pullback.lift_snd]
    rw [h1, h2, ← Category.assoc, ← Category.assoc, ← heResDiag]
    rw [Category.assoc eRes, pullback.diagonal_fst, Category.assoc eRes, pullback.diagonal_snd]
  let gP : Spec ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).residueField p) ⟶ P5_std.left :=
    (Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p ≫
      chartW55 r s ≫ pullback.fst P5_std.hom P5_std.hom
  have hgPSnd : (Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p ≫
      chartW55 r s ≫ pullback.snd P5_std.hom P5_std.hom = gP := by
    dsimp only [gP]
    rw [← Category.assoc, ← Category.assoc,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc, Category.assoc, hFstSndX]
  have hgRange : ⊤ ≤ gP ⁻¹ᵁ (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s) := by
    intro w _
    have hw : gP w = pullback.fst P5_std.hom P5_std.hom (chartW55 r s p) := by
      dsimp only [gP]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have hw2 : gP w = pullback.snd P5_std.hom P5_std.hom (chartW55 r s p) := by
      rw [← hgPSnd, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
    have hmem := hRange.le ⟨p, rfl⟩
    exact ⟨hw ▸ hmem.1, hw2 ▸ hmem.2⟩
  intro a b
  have hXDivRel :
      (ProjectiveSpace.xDiv (n := 5) (R := ℂ) r a |ₒ (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s)) *
        (ProjectiveSpace.xDiv (n := 5) (R := ℂ) s b |ₒ (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s)) =
      (ProjectiveSpace.xDiv (n := 5) (R := ℂ) r b |ₒ (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s)) *
        (ProjectiveSpace.xDiv (n := 5) (R := ℂ) s a |ₒ (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s)) := by
    rw [← ProjectiveSpace.xDiv_mul_xDiv r s a _ le_rfl,
      ← ProjectiveSpace.xDiv_mul_xDiv r s b _ le_rfl]
    ring
  have hAppEq := congrArg (gP.appLE (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s) ⊤ hgRange) hXDivRel
  erw [map_mul, map_mul] at hAppEq
  let evP : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ →+* Γ(Spec ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).residueField p), ⊤) :=
    ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p).appTop.hom.comp
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).inv.hom
  have hAppU : ∀ k : Fin 6,
      gP.appLE (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s) ⊤ hgRange
        (ProjectiveSpace.xDiv (n := 5) (R := ℂ) r k |ₒ (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s)) =
        evP (uCoord r k) := fun k =>
    (chartW55_xDiv_eval p gP (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s) hgRange r inf_le_left
      (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5)
      (congrArg ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p ≫ ·) hFst) k).trans (by
      dsimp only [evP, uCoord, RingHom.comp_apply]
      congr 2
      by_cases hkr : k = r
      · subst hkr; simp [Fin.insertNth_apply_same]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkr
        simp [Fin.insertNth_apply_succAbove])
  have hAppV : ∀ k : Fin 6,
      gP.appLE (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s) ⊤ hgRange
        (ProjectiveSpace.xDiv (n := 5) (R := ℂ) s k |ₒ (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s)) =
        evP (vCoord s k) := fun k =>
    (chartW55_xDiv_eval p gP (ProjectiveSpace.U 5 ℂ r ⊓ ProjectiveSpace.U 5 ℂ s) hgRange s inf_le_right
      (Sum.inr : Fin 5 → Fin 5 ⊕ Fin 5)
      (hgPSnd.symm.trans (congrArg ((Spec (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).fromSpecResidueField p ≫ ·) hSnd)) k).trans (by
      dsimp only [evP, vCoord, RingHom.comp_apply]
      congr 2
      by_cases hks : k = s
      · subst hks; simp [Fin.insertNth_apply_same]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hks
        simp [Fin.insertNth_apply_succAbove])
  rw [hAppU a, hAppV b, hAppU b, hAppV a] at hAppEq
  have hMin0 : evP (chartMinor r s a b) = 0 := by
    dsimp only [chartMinor]; rw [map_sub, map_mul, map_mul, hAppEq, sub_self]
  have hKer : ∀ f : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ, evP f = 0 → f ∈ p.asIdeal := by
    intro f hf
    by_contra hnot
    let S55 := Spec (CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))
    let Kp := S55.residueField p
    have hMem : p ∈ S55.basicOpen ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).inv f) := by
      dsimp only [S55]; simp; exact hnot
    have hPre : S55.fromSpecResidueField p ⁻¹ᵁ
        S55.basicOpen ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).inv f) = ⊤ := by
      rw [eq_top_iff]; intro w _
      change (S55.fromSpecResidueField p) w ∈
        S55.basicOpen ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).inv f)
      rw [Scheme.fromSpecResidueField_apply]
      exact hMem
    have hBasic := (S55.fromSpecResidueField p).preimage_basicOpen_top
      ((Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).inv f)
    rw [hPre] at hBasic
    have hTop : (Spec Kp).basicOpen (evP f) = ⊤ := hBasic.symm
    rw [hf, Scheme.basicOpen_zero] at hTop
    obtain ⟨z⟩ := (inferInstance : Nonempty (Spec Kp))
    have hz : z ∈ (⊥ : (Spec Kp).Opens) := by rw [hTop]; trivial
    exact hz
  exact hKer (chartMinor r s a b) hMin0


end HodgeAtoms.IncidenceChowClass

end
