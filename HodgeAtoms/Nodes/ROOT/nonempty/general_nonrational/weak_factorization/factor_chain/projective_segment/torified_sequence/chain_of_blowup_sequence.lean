module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Hironaka.Scheme.BlowUpSequence.Basic
public import Hironaka.Scheme.BlowUpSequence.Triple
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.BlowUp.InvertibleSheaf
public import Hironaka.Scheme.BlowUp.FlatBaseChange
public import Hironaka.Scheme.BlowUp.BlowUpMap
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A Hironaka blow-up sequence `S` on `X` over `ℂ` (smooth centres, no empty centre,
each step a blow-up, all stages integral and smooth, centres disjoint from the preimage
of `V`), followed by an isomorphism `e : S.last ≅ Z` at the source of `r : Z ⟶ X`,
gives a `projective_reduction.blowup_chain` from `X` to `Z` for `r` avoiding `V`: append
one last blow-up along the empty centre `⊤` on `S.last`, whose blow-up is an isomorphism
onto `S.last`, taken along `e.inv`. -/
theorem blowupChain_of_blowUpSequence
    {X Z : Scheme} {sX : X ⟶ Spec (CommRingCat.of ℂ)} {sZ : Z ⟶ Spec (CommRingCat.of ℂ)}
    [IsIntegral X] [Scheme.IsSeparated X] [FiniteType sX] [Smooth sX] [IsLocallyNoetherian X]
    [IsIntegral Z] [Scheme.IsSeparated Z] [FiniteType sZ] [Smooth sZ]
    (S : Scheme.BlowUpSequence X) (hSsmooth : S.IsSmooth sX)
    (hScenter : ∀ j, S.center j ≠ ⊥)
    (hSstep : ∀ j, AlgebraicGeometry.IsBlowUp (S.center j) (S.step j))
    (hSstage : ∀ j, IsIntegral (S.stage j) ∧ Smooth (S.stageMap j ≫ sX))
    (r : Z ⟶ X) (hr : sZ = r ≫ sX)
    (e : S.last ≅ Z) (he : e.hom ≫ r = S.composite)
    (V : X.Opens)
    (hSdisj : ∀ j, Disjoint (↑(S.center j).support : Set (S.stage j.castSucc))
      ((S.stageMap j.castSucc).base ⁻¹' (V : Set X))) :
    Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
      X Z sX sZ inferInstance inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance inferInstance r hr V) := by
  have htop : ∀ {Y : Scheme} [Nonempty Y], (⊤ : Y.IdealSheafData) ≠ 0 := by
    intro Y _ h
    have hsupp := congrArg Scheme.IdealSheafData.support h
    have h0 : (0 : Y.IdealSheafData) = ⊥ := rfl
    rw [Scheme.IdealSheafData.support_top, h0, Scheme.IdealSheafData.support_bot] at hsupp
    obtain ⟨x⟩ := ‹Nonempty Y›
    have hx : x ∈ ((⊤ : TopologicalSpace.Closeds Y) : Set Y) := trivial
    rw [← hsupp] at hx
    simpa using hx
  have htransport : ∀ {Y Y' Z' : Scheme} (h : Y = Y') (g : Y ⟶ Z'),
      h ▸ g = eqToHom h.symm ≫ g := by
    intro Y Y' Z' h g
    subst h
    simp
  have hsm0 : S.stageMap 0 = eqToHom (AlgebraicGeometry.stage_zero S) := by
    cases S <;> rfl
  have hinv : e.inv ≫ S.composite = r := by
    rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hrange_top : ∀ {Y : Scheme}, Set.range (⊤ : Y.IdealSheafData).subschemeι.base = ∅ := by
    intro Y
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_top]
    rfl
  have hsnoc_last : (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme)
      (Fin.last (S.length + 1)) = Z :=
    Fin.snoc_last (α := fun _ : Fin (S.length + 2) => Scheme) Z S.stage
  have hsnoc_castSucc : ∀ i : Fin (S.length + 1),
      (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) i.castSucc = S.stage i :=
    fun i => Fin.snoc_castSucc (α := fun _ : Fin (S.length + 2) => Scheme) Z S.stage i
  have heqToHom_self : ∀ {Y : Scheme} (h : Y = Y), eqToHom h = 𝟙 Y := by
    intro Y h
    rw [Subsingleton.elim h rfl, eqToHom_refl]
  have hidx0 : (0 : Fin (S.length + 1 + 1)) = Fin.castSucc 0 := rfl
  have hidx_last : (Fin.last S.length).succ = Fin.last (S.length + 1) := rfl
  have hidx_succ : ∀ j : Fin (S.length + 1), (Fin.castSucc j).succ = Fin.castSucc j.succ :=
    fun j => rfl
  have hstruct_last : (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
        (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ Spec (CommRingCat.of ℂ))
        (eqToHom hsnoc_last ≫ sZ)
        (fun j => eqToHom (hsnoc_castSucc j) ≫ (S.stageMap j ≫ sX))) (Fin.last S.length).succ =
      eqToHom hsnoc_last ≫ sZ :=
    Fin.lastCases_last
  have hstruct_succ : ∀ j : Fin S.length,
      (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
        (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ Spec (CommRingCat.of ℂ))
        (eqToHom hsnoc_last ≫ sZ)
        (fun j => eqToHom (hsnoc_castSucc j) ≫ (S.stageMap j ≫ sX))) (Fin.castSucc j).succ =
      eqToHom (hsnoc_castSucc j.succ) ≫ (S.stageMap j.succ ≫ sX) := by
    intro j
    have h1 : (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
          (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ Spec (CommRingCat.of ℂ))
          (eqToHom hsnoc_last ≫ sZ)
          (fun j => eqToHom (hsnoc_castSucc j) ≫ (S.stageMap j ≫ sX))) (Fin.castSucc j).succ =
        (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
          (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ Spec (CommRingCat.of ℂ))
          (eqToHom hsnoc_last ≫ sZ)
          (fun j => eqToHom (hsnoc_castSucc j) ≫ (S.stageMap j ≫ sX))) (Fin.castSucc j.succ) := by
      congr
    exact h1.trans (Fin.lastCases_castSucc _)
  have hstruct_zero : (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
        (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ Spec (CommRingCat.of ℂ))
        (eqToHom hsnoc_last ≫ sZ)
        (fun j => eqToHom (hsnoc_castSucc j) ≫ (S.stageMap j ≫ sX))) 0 =
      eqToHom (hsnoc_castSucc 0) ≫ (S.stageMap 0 ≫ sX) := by
    have h1 : (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
          (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ Spec (CommRingCat.of ℂ))
          (eqToHom hsnoc_last ≫ sZ)
          (fun j => eqToHom (hsnoc_castSucc j) ≫ (S.stageMap j ≫ sX))) 0 =
        (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
          (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ Spec (CommRingCat.of ℂ))
          (eqToHom hsnoc_last ≫ sZ)
          (fun j => eqToHom (hsnoc_castSucc j) ≫ (S.stageMap j ≫ sX))) (Fin.castSucc 0) := by
      congr
    exact h1.trans (Fin.lastCases_castSucc _)
  have hcomp_last : (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
        (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ X)
        (eqToHom hsnoc_last ≫ r)
        (fun j => eqToHom (hsnoc_castSucc j) ≫ S.stageMap j)) (Fin.last S.length).succ =
      eqToHom hsnoc_last ≫ r :=
    Fin.lastCases_last
  have hcomp_succ : ∀ j : Fin S.length,
      (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
        (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ X)
        (eqToHom hsnoc_last ≫ r)
        (fun j => eqToHom (hsnoc_castSucc j) ≫ S.stageMap j)) (Fin.castSucc j).succ =
      eqToHom (hsnoc_castSucc j.succ) ≫ S.stageMap j.succ := by
    intro j
    have h1 : (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
          (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ X)
          (eqToHom hsnoc_last ≫ r)
          (fun j => eqToHom (hsnoc_castSucc j) ≫ S.stageMap j)) (Fin.castSucc j).succ =
        (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
          (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ X)
          (eqToHom hsnoc_last ≫ r)
          (fun j => eqToHom (hsnoc_castSucc j) ≫ S.stageMap j)) (Fin.castSucc j.succ) := by
      congr
    exact h1.trans (Fin.lastCases_castSucc _)
  have hcomp_zero : (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
        (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ X)
        (eqToHom hsnoc_last ≫ r)
        (fun j => eqToHom (hsnoc_castSucc j) ≫ S.stageMap j)) 0 =
      eqToHom (hsnoc_castSucc 0) ≫ S.stageMap 0 := by
    have h1 : (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
          (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ X)
          (eqToHom hsnoc_last ≫ r)
          (fun j => eqToHom (hsnoc_castSucc j) ≫ S.stageMap j)) 0 =
        (Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
          (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ X)
          (eqToHom hsnoc_last ≫ r)
          (fun j => eqToHom (hsnoc_castSucc j) ≫ S.stageMap j)) (Fin.castSucc 0) := by
      congr
    exact h1.trans (Fin.lastCases_castSucc _)
  refine ⟨{
    length := S.length + 1
    vertex := Fin.snoc S.stage Z
    structureMap := Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
      (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ Spec (CommRingCat.of ℂ))
      (eqToHom hsnoc_last ≫ sZ)
      (fun j => eqToHom (hsnoc_castSucc j) ≫ (S.stageMap j ≫ sX))
    vertex_integral := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last]
        infer_instance
      · intro i
        rw [Fin.snoc_castSucc]
        exact (hSstage i).1
    vertex_separated := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last]
        infer_instance
      · intro i
        rw [Fin.snoc_castSucc]
        haveI : IsProper (S.stageMap i) := AlgebraicGeometry.isProper_stageMap S i
        exact Scheme.IsSeparated.of_isSeparated (S.stageMap i)
    vertex_finite_type := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.lastCases_last]
        infer_instance
      · intro i
        rw [Fin.lastCases_castSucc]
        haveI : IsProper (S.stageMap i) := AlgebraicGeometry.isProper_stageMap S i
        infer_instance
    vertex_smooth := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.lastCases_last]
        infer_instance
      · intro i
        rw [Fin.lastCases_castSucc]
        haveI : Smooth (S.stageMap i ≫ sX) := (hSstage i).2
        infer_instance
    start := by
      rw [show (0 : Fin (S.length + 1 + 1)) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
      exact AlgebraicGeometry.stage_zero S
    finish := by
      rw [Fin.snoc_last]
    start_structure := by
      rw [hstruct_zero]
      exact (htransport _ _).trans (by
        simp only [Category.assoc, eqToHom_trans_assoc, heqToHom_self, hsm0,
          Category.id_comp]
        exact (eqToHom_trans_assoc _ _ _).trans (by
          rw [heqToHom_self, Category.id_comp]))
    finish_structure := by
      exact (htransport _ _).trans (by
        rw [Fin.lastCases_last, ← Category.assoc, eqToHom_trans, heqToHom_self,
          Category.id_comp])
    step := Fin.lastCases (motive := fun j : Fin (S.length + 1) =>
      (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j.succ ⟶
        (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j.castSucc)
      (eqToHom hsnoc_last ≫ e.inv ≫ eqToHom (show S.last = S.stage (Fin.last S.length) from rfl) ≫
        eqToHom (hsnoc_castSucc (Fin.last S.length)).symm)
      (fun j => eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
        eqToHom (hsnoc_castSucc j.castSucc).symm)
    step_over := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · have hcc : eqToHom (hsnoc_castSucc (Fin.last S.length)).symm ≫
            eqToHom (hsnoc_castSucc (Fin.last S.length)) =
            𝟙 (S.stage (Fin.last S.length)) := by
          rw [eqToHom_trans, heqToHom_self]
        rw [hstruct_last, Fin.lastCases_last, Fin.lastCases_castSucc]
        simp only [Category.assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (eqToHom (hsnoc_castSucc (Fin.last S.length)).symm)
          (eqToHom (hsnoc_castSucc (Fin.last S.length)))
          (S.stageMap (Fin.last S.length) ≫ sX), hcc, Category.id_comp]
        congr 1
        show sZ = e.inv ≫ (S.composite ≫ sX)
        rw [← he]
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        exact hr
      · intro j
        rw [hstruct_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        simp only [Category.assoc, eqToHom_trans_assoc, heqToHom_self, Category.id_comp]
        congr 1
        rw [AlgebraicGeometry.stageMap_succ, Category.assoc]
    center := Fin.lastCases (motive := fun j : Fin (S.length + 1) =>
      ((Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j.castSucc).IdealSheafData)
      ⊤
      (fun j => (S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc)))
    center_nonzero := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.lastCases_last]
        haveI : Nonempty ((Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme)
            (Fin.castSucc (Fin.last S.length))) := by
          rw [Fin.snoc_castSucc]
          haveI := (hSstage (Fin.last S.length)).1
          infer_instance
        exact htop
      · intro j
        rw [Fin.lastCases_castSucc]
        haveI := (hSstage j.castSucc).1
        intro h0
        apply hScenter j
        rw [← Scheme.IdealSheafData.support_eq_top_iff]
        have hsupp := congrArg Scheme.IdealSheafData.support h0
        rw [Scheme.IdealSheafData.support_comap] at hsupp
        have h0top : (0 : ((Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme)
            j.castSucc.castSucc).IdealSheafData) = ⊥ := rfl
        rw [h0top, Scheme.IdealSheafData.support_bot] at hsupp
        ext y
        constructor
        · intro _
          trivial
        · intro _
          obtain ⟨x, hx⟩ := (surjective_iff (eqToHom (hsnoc_castSucc j.castSucc))).mp
            inferInstance y
          have hx2 : x ∈ ((S.center j).support.preimage
              (eqToHom (hsnoc_castSucc j.castSucc)).continuous) := by
            rw [hsupp]
            trivial
          rw [← hx]
          exact hx2
    center_closed_immersion := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.lastCases_last]
        infer_instance
      · intro j
        rw [Fin.lastCases_castSucc]
        infer_instance
    center_smooth := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.lastCases_last]
        infer_instance
      · intro j
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        have hpb := AlgebraicGeometry.isPullback_subschemeι_comap (S.center j)
          (eqToHom (hsnoc_castSucc j.castSucc))
        rw [← Category.assoc, hpb.w]
        haveI : IsIso (Scheme.IdealSheafData.subschemeMap
            ((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc))) (S.center j)
            (eqToHom (hsnoc_castSucc j.castSucc))
            ((S.center j).le_map_comap (eqToHom (hsnoc_castSucc j.castSucc)))) :=
          hpb.isIso_snd_of_isIso
            (inferInstanceAs (IsIso (eqToHom (hsnoc_castSucc j.castSucc))))
        haveI : Smooth ((S.center j).subschemeι ≫ S.stageMap j.castSucc ≫ sX) := hSsmooth j
        simp only [Category.assoc]
        infer_instance
    blowup_iso := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · haveI : IsIso ((⊤ : ((Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) (Fin.castSucc (Fin.last S.length))).IdealSheafData).blowUpπ) :=
          Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible _
            Scheme.IdealSheafData.isInvertible_top
        rw [Fin.lastCases_last, Fin.lastCases_last]
        show ∃ e' : (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme)
            (Fin.last (S.length + 1)) ≅
            ((⊤ : ((Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme)
              (Fin.castSucc (Fin.last S.length))).IdealSheafData).blowUp), _
        refine ⟨(asIso (eqToHom hsnoc_last ≫ e.inv ≫
            eqToHom (show S.last = S.stage (Fin.last S.length) from rfl) ≫
            eqToHom (hsnoc_castSucc (Fin.last S.length)).symm)) ≪≫
          (asIso ((⊤ : ((Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme)
            (Fin.castSucc (Fin.last S.length))).IdealSheafData).blowUpπ)).symm, ?_⟩
        simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id]
      · intro j
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        show ∃ e' : (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme)
            (Fin.castSucc j.succ) ≅ _, _
        have hadm : (((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc))).comap
            (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
              eqToHom (hsnoc_castSucc j.castSucc).symm)).IsInvertible := by
          rw [← Scheme.IdealSheafData.comap_comp]
          have hcomp : (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
              eqToHom (hsnoc_castSucc j.castSucc).symm) ≫
              eqToHom (hsnoc_castSucc j.castSucc) =
              eqToHom (hsnoc_castSucc j.succ) ≫ S.step j := by
            have hcc3 : eqToHom (hsnoc_castSucc j.castSucc).symm ≫
                eqToHom (hsnoc_castSucc j.castSucc) = 𝟙 _ := by
              rw [eqToHom_trans, heqToHom_self]
            simp only [Category.assoc]
            rw [hcc3, Category.comp_id]
          rw [hcomp, Scheme.IdealSheafData.comap_comp]
          exact Scheme.IdealSheafData.IsInvertible.comap_of_flat _ (hSstep j).admissible
        have hbb := Scheme.IdealSheafData.blowUp.isBlowUp (I := S.center j)
        obtain ⟨h₀', hh₀', -⟩ := (hSstep j).existsUnique_lift (S.center j).blowUpπ hbb.admissible
        obtain ⟨g₁, hg₁, -⟩ :=
          (Scheme.IdealSheafData.blowUp.isBlowUp
            (I := ((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc))))).existsUnique_lift
            (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
              eqToHom (hsnoc_castSucc j.castSucc).symm) hadm
        set g₂ := Scheme.Hom.blowUpMap (eqToHom (hsnoc_castSucc j.castSucc)) (S.center j) ≫
          h₀' ≫ eqToHom (hsnoc_castSucc j.succ).symm with hg₂def
        have hg₂ : g₂ ≫ (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
            eqToHom (hsnoc_castSucc j.castSucc).symm) =
            (((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc)))).blowUpπ := by
          have hcc2 : eqToHom (hsnoc_castSucc j.succ).symm ≫
              eqToHom (hsnoc_castSucc j.succ) = 𝟙 _ := by
            rw [eqToHom_trans, heqToHom_self]
          have hcc3 : eqToHom (hsnoc_castSucc j.castSucc) ≫
              eqToHom (hsnoc_castSucc j.castSucc).symm = 𝟙 _ := by
            rw [eqToHom_trans, heqToHom_self]
          calc g₂ ≫ (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
                eqToHom (hsnoc_castSucc j.castSucc).symm)
              = Scheme.Hom.blowUpMap (eqToHom (hsnoc_castSucc j.castSucc)) (S.center j) ≫
                  h₀' ≫ S.step j ≫ eqToHom (hsnoc_castSucc j.castSucc).symm := by
                rw [hg₂def]
                simp only [Category.assoc]
                rw [← Category.assoc (eqToHom (hsnoc_castSucc j.succ).symm)
                  (eqToHom (hsnoc_castSucc j.succ))
                  (S.step j ≫ eqToHom (hsnoc_castSucc j.castSucc).symm), hcc2,
                  Category.id_comp]
            _ = Scheme.Hom.blowUpMap (eqToHom (hsnoc_castSucc j.castSucc)) (S.center j) ≫
                  (S.center j).blowUpπ ≫
                  eqToHom (hsnoc_castSucc j.castSucc).symm := by
                rw [← Category.assoc h₀' (S.step j)
                  (eqToHom (hsnoc_castSucc j.castSucc).symm), hh₀']
            _ = (((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc)))).blowUpπ := by
                rw [← Category.assoc
                  (Scheme.Hom.blowUpMap (eqToHom (hsnoc_castSucc j.castSucc)) (S.center j))
                  (S.center j).blowUpπ (eqToHom (hsnoc_castSucc j.castSucc).symm),
                  AlgebraicGeometry.blowUpMap_π,
                  Category.assoc (((S.center j).comap
                    (eqToHom (hsnoc_castSucc j.castSucc)))).blowUpπ
                    (eqToHom (hsnoc_castSucc j.castSucc))
                    (eqToHom (hsnoc_castSucc j.castSucc).symm), hcc3, Category.comp_id]
        have hhom : g₁ ≫ g₂ = 𝟙 _ := by
          have hĝ : eqToHom (hsnoc_castSucc j.succ).symm ≫ (g₁ ≫ g₂) ≫
              eqToHom (hsnoc_castSucc j.succ) = 𝟙 _ := by
            apply (hSstep j).hom_ext (S.step j) (hSstep j).admissible _ (𝟙 _)
              _ (Category.id_comp _)
            have e1 : eqToHom (hsnoc_castSucc j.succ) ≫ S.step j =
                (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
                  eqToHom (hsnoc_castSucc j.castSucc).symm) ≫
                  eqToHom (hsnoc_castSucc j.castSucc) := by
              simp only [Category.assoc, eqToHom_trans, heqToHom_self, Category.comp_id]
            calc (eqToHom (hsnoc_castSucc j.succ).symm ≫ (g₁ ≫ g₂) ≫
                  eqToHom (hsnoc_castSucc j.succ)) ≫ S.step j
                = eqToHom (hsnoc_castSucc j.succ).symm ≫ g₁ ≫ g₂ ≫
                    (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j) := by
                  simp only [Category.assoc]
              _ = eqToHom (hsnoc_castSucc j.succ).symm ≫ g₁ ≫
                    (((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc)))).blowUpπ ≫
                    eqToHom (hsnoc_castSucc j.castSucc) := by
                  rw [e1, ← Category.assoc g₂
                    (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
                      eqToHom (hsnoc_castSucc j.castSucc).symm)
                    (eqToHom (hsnoc_castSucc j.castSucc)), hg₂]
              _ = eqToHom (hsnoc_castSucc j.succ).symm ≫
                    (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
                      eqToHom (hsnoc_castSucc j.castSucc).symm) ≫
                    eqToHom (hsnoc_castSucc j.castSucc) := by
                  rw [← Category.assoc g₁
                    (((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc)))).blowUpπ
                    (eqToHom (hsnoc_castSucc j.castSucc)), hg₁]
              _ = S.step j := by
                  rw [← e1]
                  simp only [Category.assoc, eqToHom_trans_assoc, heqToHom_self,
                    Category.id_comp]
          calc g₁ ≫ g₂ = eqToHom (hsnoc_castSucc j.succ) ≫
                (eqToHom (hsnoc_castSucc j.succ).symm ≫ (g₁ ≫ g₂) ≫
                  eqToHom (hsnoc_castSucc j.succ)) ≫
                eqToHom (hsnoc_castSucc j.succ).symm := by
                simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
                  heqToHom_self, Category.id_comp, Category.comp_id]
            _ = 𝟙 _ := by
                rw [hĝ]
                simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
                  heqToHom_self, Category.id_comp, Category.comp_id]
        refine ⟨⟨g₁, g₂, hhom, ?_⟩, hg₁⟩
        exact (Scheme.IdealSheafData.blowUp.isBlowUp
            (I := ((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc))))).hom_ext
            (((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc)))).blowUpπ
            (Scheme.IdealSheafData.blowUp.isBlowUp
              (I := ((S.center j).comap (eqToHom (hsnoc_castSucc j.castSucc))))).admissible
            (g₂ ≫ g₁) (𝟙 _)
            (by rw [Category.assoc, hg₁, hg₂]) (Category.id_comp _)
    composite := Fin.lastCases (motive := fun j : Fin (S.length + 1 + 1) =>
      (Fin.snoc S.stage Z : Fin (S.length + 1 + 1) → Scheme) j ⟶ X)
      (eqToHom hsnoc_last ≫ r)
      (fun j => eqToHom (hsnoc_castSucc j) ≫ S.stageMap j)
    composite_start := by
      rw [hcomp_zero, htransport, hsm0, eqToHom_trans, Category.comp_id]
      first | rfl | (congr 1; done)
    composite_step := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · have hcc : eqToHom (hsnoc_castSucc (Fin.last S.length)).symm ≫
            eqToHom (hsnoc_castSucc (Fin.last S.length)) =
            𝟙 (S.stage (Fin.last S.length)) := by
          rw [eqToHom_trans, heqToHom_self]
        rw [hcomp_last, Fin.lastCases_last, Fin.lastCases_castSucc]
        simp only [Category.assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc (eqToHom (hsnoc_castSucc (Fin.last S.length)).symm)
          (eqToHom (hsnoc_castSucc (Fin.last S.length)))
          (S.stageMap (Fin.last S.length)), hcc, Category.id_comp]
        congr 1 <;> first
          | (show r = e.inv ≫ S.composite; exact hinv.symm)
          | exact congrArg eqToHom (Subsingleton.elim _ _)
          | exact Quiver.heq_of_homOfEq_ext rfl rfl rfl
          | rfl
      · intro j
        rw [hcomp_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        calc eqToHom (hsnoc_castSucc j.succ) ≫ S.stageMap j.succ
            = eqToHom (hsnoc_castSucc j.succ) ≫ (S.step j ≫ S.stageMap j.castSucc) := by
              rw [AlgebraicGeometry.stageMap_succ]
          _ = (eqToHom (hsnoc_castSucc j.succ) ≫ S.step j ≫
                eqToHom (hsnoc_castSucc j.castSucc).symm) ≫
              (eqToHom (hsnoc_castSucc j.castSucc) ≫ S.stageMap j.castSucc) := by
              simp only [Category.assoc, eqToHom_trans_assoc, heqToHom_self, Category.id_comp]
    composite_finish := by
      exact (htransport _ _).trans (by
        rw [Fin.lastCases_last, ← Category.assoc, eqToHom_trans, heqToHom_self,
          Category.id_comp])
    centers_avoid_open := by
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.lastCases_last, Fin.lastCases_castSucc, hrange_top]
        exact Set.empty_disjoint _
      · intro j
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc,
          Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
          Scheme.Hom.comp_base]
        simp only [ContinuousMap.coe_comp, TopologicalSpace.Closeds.coe_preimage,
          Set.preimage_comp, Set.disjoint_left]
        intro x hx1 hx2
        exact (Set.disjoint_left.mp (hSdisj j)) hx1 hx2
  }⟩

end HodgeAtoms
