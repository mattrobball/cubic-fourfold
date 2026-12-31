module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc.eval_public.chartInc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.Topology.Sheaves.Presheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_inc.eval_public.chartInc


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra






/-- Evaluation of bihomogeneous polynomials on the affine chart `chartInc r s a b`. -/
lemma chartInc_evalQ (r s a b : Fin 6) (Q : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ) :
    let P5_std := (standardProjectiveO1 5).1
    let W55 := pullback P5_std.hom P5_std.hom
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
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
    letI : IsIso cmpW55 := cmpW55_isIso_aux
    let j : Inc ⟶ W55 := openImmP5 ≫ inv cmpW55
    let p₁ : Inc ⟶ P5_std.left := j ≫ pullback.fst P5_std.hom P5_std.hom
    let p₂ : Inc ⟶ P5_std.left := j ≫ pullback.snd P5_std.hom P5_std.hom
    ∀ (hLe' : ⊤ ≤ chartInc r s a b ⁻¹ᵁ (p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s)),
      let R := Localization.Away (chartMinor r s a b)
      let Uchart : Inc.Opens := p₁ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ r ⊓ p₂ ⁻¹ᵁ ProjectiveSpace.U 5 ℂ s
      let algInc : Algebra ℂ Γ(Inc, Uchart) :=
        ((Inc.presheaf.map (homOfLE le_top : Uchart ⟶ ⊤).op).hom.comp
          (((openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).app ⊤).hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom)).toAlgebra
      let evalQ : Γ(Inc, Uchart) :=
        letI := algInc
        MvPolynomial.aeval (Sum.elim
          (fun i => Inc.presheaf.map (homOfLE inf_le_left).op
            (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
          (fun k => Inc.presheaf.map (homOfLE inf_le_right).op
            (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k)))) Q
      (Scheme.ΓSpecIso (.of R)).hom ((chartInc r s a b).appLE Uchart ⊤ hLe' evalQ) =
        algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (dehomog2 r s Q) := by
  intro P5_std W55 P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 cmp hcmp cmpW55 j p₁ p₂
    hLe' R Uchart algInc evalQ
  letI : Algebra ℂ R := ((algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp
    (algebraMap ℂ (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ))).toAlgebra
  have hComp : chartInc r s a b ≫ openImmP5 =
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R)) ≫
        chartW55 r s ≫ cmpW55 := IsOpenImmersion.lift_fac _ _ _
  have hCompJ : chartInc r s a b ≫ j =
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R)) ≫
        chartW55 r s := by
    dsimp only [j]
    rw [← Category.assoc, hComp, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hAppTop : ∀ {A B : Scheme.{0}} (f : A ⟶ B) (x : Γ(B, ⊤)),
      f.appLE ⊤ ⊤ le_rfl x = f.appTop x := fun f x => by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]; rfl
  let φ : Γ(Inc, Uchart) →+* R :=
    ((chartInc r s a b).appLE Uchart ⊤ hLe' ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
  have hComp1 : chartInc r s a b ≫ p₁ =
      Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp
        (MvPolynomial.rename (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5)).toRingHom)) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) r := by
    dsimp only [p₁]
    rw [← Category.assoc, hCompJ, Category.assoc, (chartW55_properties r s).2.2.1]
    erw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  have hComp2 : chartInc r s a b ≫ p₂ =
      Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp
        (MvPolynomial.rename (Sum.inr : Fin 5 → Fin 5 ⊕ Fin 5)).toRingHom)) ≫
        ProjectiveSpace.chart (n := 5) (R := ℂ) s := by
    dsimp only [p₂]
    rw [← Category.assoc, hCompJ, Category.assoc, (chartW55_properties r s).2.2.2.1]
    erw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl
  have hC : ∀ c : ℂ, φ (@algebraMap ℂ Γ(Inc, Uchart) _ _ algInc c) = algebraMap ℂ R c := by
    intro c
    have hStruct : chartInc r s a b ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) := by
      have h1 : openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 = p₁ ≫ P5_std.hom := by
        dsimp only [p₁, j]
        rw [Category.assoc, Category.assoc]
        congr 1
        rw [← cancel_epi cmpW55, ← Category.assoc, pullback.lift_fst, Category.assoc, hcmp,
          ← Category.assoc cmpW55, IsIso.hom_inv_id, Category.id_comp]
      rw [h1, ← Category.assoc, hComp1]
      erw [Category.assoc, (chart_comp_properties r).1, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1; apply CommRingCat.hom_ext; ext x
      simp [MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]; rfl
    have hApp := congrArg (fun f => (Scheme.ΓSpecIso (.of R)).hom (f.appTop ((Scheme.ΓSpecIso (.of ℂ)).inv c))) hStruct
    have hLHS : (Scheme.ΓSpecIso (.of R)).hom
          ((chartInc r s a b ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).appTop
            ((Scheme.ΓSpecIso (.of ℂ)).inv c)) =
        φ (@algebraMap ℂ Γ(Inc, Uchart) _ _ algInc c) := by
      have hStep := congrArg (fun g => g ((Scheme.ΓSpecIso (.of ℂ)).inv c))
        (Scheme.Hom.appLE_comp_appLE (chartInc r s a b)
          (openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5) ⊤ Uchart ⊤ le_top hLe')
      simp only [Scheme.Hom.appLE, Category.assoc, ConcreteCategory.comp_apply] at hStep
      have hTop1 : (chartInc r s a b ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).appLE
            ⊤ ⊤ (hLe'.trans (Set.preimage_mono le_top)) ((Scheme.ΓSpecIso (.of ℂ)).inv c) =
          (chartInc r s a b ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5).appTop
            ((Scheme.ΓSpecIso (.of ℂ)).inv c) := hAppTop _ _
      dsimp only [φ, algInc]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
      exact congrArg (Scheme.ΓSpecIso (.of R)).hom (hTop1.symm.trans hStep.symm)
    have hRHS : (Scheme.ΓSpecIso (.of R)).hom
          ((Spec.map (CommRingCat.ofHom (algebraMap ℂ R))).appTop
            ((Scheme.ΓSpecIso (.of ℂ)).inv c)) = algebraMap ℂ R c := by
      have hNat := congrArg (fun ψ : CommRingCat.of ℂ ⟶ _ => ψ c)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℂ R)))
      simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hNat
      rw [← hNat]
      exact congrArg (fun ψ => ψ (algebraMap ℂ R c)) (Scheme.ΓSpecIso (.of R)).inv_hom_id
    rw [← hLHS, hApp, hRHS]
  have hCoordEval : ∀ (t : Fin 6) (ι : Fin 5 → Fin 5 ⊕ Fin 5) (p : Inc ⟶ P5_std.left)
      (hUle : Uchart ≤ p ⁻¹ᵁ ProjectiveSpace.U 5 ℂ t)
      (hCompP : chartInc r s a b ≫ p =
        Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp
          (MvPolynomial.rename ι).toRingHom)) ≫ ProjectiveSpace.chart (n := 5) (R := ℂ) t)
      (i : Fin 6),
      φ (Inc.presheaf.map (homOfLE hUle).op (p.app (ProjectiveSpace.U 5 ℂ t) (ProjectiveSpace.xDiv t i))) =
        algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
          (MvPolynomial.rename ι (Fin.insertNth (α := fun _ => MvPolynomial (Fin 5) ℂ) t 1 MvPolynomial.X i)) := by
    intro t ι p hUle hCompP i
    have h1 := congrArg (fun g => g (ProjectiveSpace.xDiv t i))
      (Scheme.Hom.appLE_comp_appLE (chartInc r s a b) p (ProjectiveSpace.U 5 ℂ t) Uchart ⊤ hUle hLe')
    simp only [Scheme.Hom.appLE, Category.assoc, ConcreteCategory.comp_apply] at h1
    change (Scheme.ΓSpecIso (.of R)).hom
      ((chartInc r s a b).appLE Uchart ⊤ hLe'
        (Inc.presheaf.map (homOfLE hUle).op (p.app (ProjectiveSpace.U 5 ℂ t) (ProjectiveSpace.xDiv t i)))) = _
    have h1' : (chartInc r s a b).appLE Uchart ⊤ hLe'
          (Inc.presheaf.map (homOfLE hUle).op (p.app (ProjectiveSpace.U 5 ℂ t) (ProjectiveSpace.xDiv t i))) =
        (chartInc r s a b ≫ p).appLE (ProjectiveSpace.U 5 ℂ t) ⊤
          (hLe'.trans (Set.preimage_mono hUle)) (ProjectiveSpace.xDiv t i) := h1
    rw [h1']
    have hLeChart : ⊤ ≤ ProjectiveSpace.chart (n := 5) (R := ℂ) t ⁻¹ᵁ ProjectiveSpace.U 5 ℂ t := by
      rw [← ProjectiveSpace.opensRange_chart]; exact fun x _ => ⟨x, rfl⟩
    have hC2 := congrArg (fun g => g (ProjectiveSpace.xDiv t i))
      (Scheme.Hom.appLE_comp_appLE
        (Spec.map (CommRingCat.ofHom ((algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp
          (MvPolynomial.rename ι).toRingHom)))
        (ProjectiveSpace.chart (n := 5) (R := ℂ) t) (ProjectiveSpace.U 5 ℂ t) ⊤ ⊤ hLeChart le_rfl)
    simp only [ConcreteCategory.comp_apply] at hC2
    have hStep : (chartInc r s a b ≫ p).appLE (ProjectiveSpace.U 5 ℂ t) ⊤
          (hLe'.trans (Set.preimage_mono hUle)) (ProjectiveSpace.xDiv t i) =
        (Scheme.ΓSpecIso (.of R)).inv
          (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
            (MvPolynomial.rename ι (Fin.insertNth (α := fun _ => MvPolynomial (Fin 5) ℂ) t 1 MvPolynomial.X i))) := by
      refine (congrArg (fun g => g (ProjectiveSpace.xDiv t i))
        (appLE_hom_eq_of_eq hCompP (ProjectiveSpace.U 5 ℂ t) ⊤ _ _)).trans (hC2.symm.trans ?_)
      rw [hAppTop]
      have hx := (chart_comp_properties t).2.1 i
      have hInv := congrArg (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5) ℂ))).inv hx
      have hhi := congrArg (fun ψ => ψ ((ProjectiveSpace.chart (n := 5) (R := ℂ) t).appLE
        (ProjectiveSpace.U 5 ℂ t) ⊤ hLeChart (ProjectiveSpace.xDiv t i)))
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5) ℂ))).hom_inv_id
      simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hhi
      rw [hhi] at hInv
      rw [hInv]
      have hNat := congrArg
        (fun ψ : CommRingCat.of (MvPolynomial (Fin 5) ℂ) ⟶ _ =>
          ψ (Fin.insertNth (α := fun _ => MvPolynomial (Fin 5) ℂ) t 1 MvPolynomial.X i))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
          ((algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp (MvPolynomial.rename ι).toRingHom)))
      simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at hNat
      exact hNat.symm
    rw [hStep]
    exact congrArg (fun ψ => ψ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R
      (MvPolynomial.rename ι (Fin.insertNth (α := fun _ => MvPolynomial (Fin 5) ℂ) t 1 MvPolynomial.X i))))
      (Scheme.ΓSpecIso (.of R)).inv_hom_id
  have hX1 : ∀ i : Fin 6,
      φ (Inc.presheaf.map (homOfLE inf_le_left).op
        (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i))) =
      algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (uCoord r i) := fun i => by
    rw [hCoordEval r (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 5) p₁ inf_le_left hComp1 i]
    congr 1
    by_cases hir : i = r
    · subst hir; simp [uCoord, Fin.insertNth_apply_same]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hir
      simp [uCoord, Fin.insertNth_apply_succAbove]
  have hX2 : ∀ k : Fin 6,
      φ (Inc.presheaf.map (homOfLE inf_le_right).op
        (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k))) =
      algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R (vCoord s k) := fun k => by
    rw [hCoordEval s (Sum.inr : Fin 5 → Fin 5 ⊕ Fin 5) p₂ inf_le_right hComp2 k]
    congr 1
    by_cases hks : k = s
    · subst hks; simp [vCoord, Fin.insertNth_apply_same]
    · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hks
      simp [vCoord, Fin.insertNth_apply_succAbove]
  change φ evalQ = (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp (dehomog2 r s).toRingHom Q
  dsimp only [evalQ]
  letI := algInc
  have hEqHom : φ.comp (MvPolynomial.aeval (Sum.elim
      (fun i => Inc.presheaf.map (homOfLE inf_le_left).op
        (p₁.app (ProjectiveSpace.U 5 ℂ r) (ProjectiveSpace.xDiv r i)))
      (fun k => Inc.presheaf.map (homOfLE inf_le_right).op
        (p₂.app (ProjectiveSpace.U 5 ℂ s) (ProjectiveSpace.xDiv s k))))).toRingHom =
      (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R).comp (dehomog2 r s).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_C, dehomog2]
      exact hC c
    · rintro (i | k)
      · simpa [dehomog2] using hX1 i
      · simpa [dehomog2] using hX2 k
  exact RingHom.congr_fun hEqHom Q

end HodgeAtoms.IncidenceChowClass
end
end
