module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps
import Hironaka.Scheme.BlowUpSequence.Basic
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Scheme.ProjectiveBundle.BlowUp
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_to.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain

open AlgebraicGeometry CategoryTheory TopologicalSpace

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms.BlowupUp

universe u
variable {X A B : Scheme.{u}}

/-- The inverse direction of an edge is taken from the actual restriction of its morphism. -/
private noncomputable def partialIsoOfRestriction (b : B ⟶ A) (O : A.Opens)
    (hO : Dense (O : Set A)) (hB : Dense ((b ⁻¹ᵁ O : B.Opens) : Set B))
    [IsIso (b ∣_ O)] : B.PartialIso A where
  source := b ⁻¹ᵁ O
  dense_source := hB
  target := O
  dense_target := hO
  iso := asIso (b ∣_ O)

private theorem restriction_isOver (b : B ⟶ A) (O : A.Opens)
    (hO : Dense (O : Set A)) (hB : Dense ((b ⁻¹ᵁ O : B.Opens) : Set B))
    [IsIso (b ∣_ O)] : (partialIsoOfRestriction b O hO hB).IsOver b (𝟙 A) := by
  change (b ∣_ O) ≫ O.ι ≫ 𝟙 A = (b ⁻¹ᵁ O).ι ≫ b
  rw [Category.comp_id, morphismRestrict_ι]

/-- A representative over a global morphism and the identity induces that morphism's rational map. -/
private theorem rational_eq_of_isOver_id (ρ : B.PartialIso A) (b : B ⟶ A)
    (hρ : ρ.IsOver b (𝟙 A)) : ρ.toRationalMap = b.toRationalMap := by
  have hPartial : ρ.toPartialMap.IsOver b (𝟙 A) := ⟨hρ⟩
  have hRestrict := Scheme.PartialMap.isOver_iff_eq_restrict.mp hPartial
  rw [Scheme.PartialMap.compHom_id] at hRestrict
  change ρ.toPartialMap.toRationalMap = b.toPartialMap.toRationalMap
  rw [hRestrict, Scheme.PartialMap.restrict_toRationalMap]

/-- The upward edge is over the two actual composites to any common target. -/
private theorem reverse_isOver_composite (ρ : B.PartialIso A) (b : B ⟶ A) (c : A ⟶ X)
    (hρ : ρ.IsOver b (𝟙 A)) : ρ.symm.IsOver c (b ≫ c) := by
  have hInverse := hρ.symm
  change ρ.symm.iso.hom ≫ ρ.symm.target.ι ≫ b = ρ.symm.source.ι ≫ 𝟙 A at hInverse
  change ρ.symm.iso.hom ≫ ρ.symm.target.ι ≫ b ≫ c = ρ.symm.source.ι ≫ c
  simpa only [Category.assoc, Category.comp_id] using
    congrArg (fun k : ρ.symm.source.toScheme ⟶ A => k ≫ c) hInverse

/-- The same representative calculation transports the marked open exactly. -/
private theorem reverse_marked_image (ρ : B.PartialIso A) (b : B ⟶ A) (V : A.Opens)
    (hρ : ρ.IsOver b (𝟙 A)) :
    ρ.symm.iso.hom ''ᵁ (ρ.symm.source.ι ⁻¹ᵁ V) = ρ.symm.target.ι ⁻¹ᵁ b ⁻¹ᵁ V := by
  have hArrow : ρ.iso.hom ≫ ρ.target.ι = ρ.source.ι ≫ b := by
    simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using hρ
  change ρ.iso.inv ''ᵁ (ρ.target.ι ⁻¹ᵁ V) = ρ.source.ι ⁻¹ᵁ b ⁻¹ᵁ V
  calc
    _ = ρ.iso.hom ⁻¹ᵁ ρ.target.ι ⁻¹ᵁ V := Scheme.Hom.inv_image ρ.iso _
    _ = (ρ.iso.hom ≫ ρ.target.ι) ⁻¹ᵁ V := (Scheme.Hom.comp_preimage _ _ _).symm
    _ = (ρ.source.ι ≫ b) ⁻¹ᵁ V := congrArg (fun k : ρ.source.toScheme ⟶ A => k ⁻¹ᵁ V) hArrow
    _ = _ := Scheme.Hom.comp_preimage _ _ _

/-- Append an upward edge over the specified composite. The edge may be an isomorphism or the
blowup of one proper smooth irreducible center. -/
private theorem appendUpward {X₁ : Over 𝐒} [IsNoetherian X₁.left]
    (U : X₁.left.Opens) {initial current : FactorStage 𝐒 X₁}
    (c : current.obj.left ⟶ X₁.left) (hc : c ≫ X₁.hom = current.obj.hom)
    (hMark : current.marked = c ⁻¹ᵁ U) (hcProj : IsGrothendieckProjective c)
    (hp : current.fromBase.IsOver (𝟙 X₁.left) c)
    (hChain : FactorChain (fun a : FactorStage 𝐒 X₁ =>
      StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap) initial current)
    {B : Scheme.{0}} (sB : B ⟶ 𝐒) (hInt : IsIntegral B)
    (hPr : IsProper sB) (hSm : Smooth sB)
    (b : B ⟶ current.obj.left) (hb : b ≫ current.obj.hom = sB)
    (hbProj : IsGrothendieckProjective b)
    (cB : B ⟶ X₁.left) (hcB : b ≫ c = cB)
    (ρ : B.PartialIso current.obj.left) (hρ : ρ.IsOver b (𝟙 current.obj.left))
    (hSource : current.marked ≤ ρ.target) (hTarget : b ⁻¹ᵁ current.marked ≤ ρ.source)
    (hKind : IsIso b ∨ ∃ C : current.obj.left.IdealSheafData,
      C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ current.obj.hom) ∧
      IrreducibleSpace C.subscheme ∧
      Disjoint (C.support : Set current.obj.left) (current.marked : Set current.obj.left) ∧
      ∃ e : B ≅ C.blowUp, e.hom ≫ C.blowUpπ = b) :
    let next : FactorStage 𝐒 X₁ :=
      ⟨Over.mk sB, hInt, hPr, hSm, cB ⁻¹ᵁ U, current.fromBase.trans ρ.symm⟩
    IsGrothendieckProjective cB ∧ next.fromBase.IsOver (𝟙 X₁.left) cB ∧
      FactorChain (fun a : FactorStage 𝐒 X₁ =>
        StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap) initial next := by
  let next : FactorStage 𝐒 X₁ :=
    ⟨Over.mk sB, hInt, hPr, hSm, cB ⁻¹ᵁ U, current.fromBase.trans ρ.symm⟩
  let P (a : FactorStage 𝐒 X₁) := StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap
  change IsGrothendieckProjective cB ∧ next.fromBase.IsOver (𝟙 X₁.left) cB ∧
    FactorChain P initial next
  have hProjB : IsGrothendieckProjective cB := by
    let := hcProj
    let := hbProj
    rw [← hcB]
    exact «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».2 b c
  have hcBOver : cB ≫ X₁.hom = sB := by
    rw [← hcB, Category.assoc, hc, hb]
  have hPrefix : next.fromBase.IsOver (𝟙 X₁.left) cB := by
    change (current.fromBase.trans ρ.symm).IsOver (𝟙 X₁.left) cB
    rw [← hcB]
    exact hp.trans (reverse_isOver_composite ρ b c hρ)
  have hMarkB : next.marked = b ⁻¹ᵁ current.marked := by
    change cB ⁻¹ᵁ U = b ⁻¹ᵁ current.marked
    rw [← hcB, Scheme.Hom.comp_preimage, hMark]
  have hStep : IsFactorStep current next ρ.symm := by
    refine IsFactorStep.of_upward ?_ hSource ?_ ?_ rfl ?_
    · change ρ.symm.IsOver current.obj.hom sB
      rw [← hb]
      exact reverse_isOver_composite ρ b current.obj.hom hρ
    · rw [hMarkB]
      exact hTarget
    · rw [hMarkB]
      exact reverse_marked_image ρ b current.marked hρ
    · rcases hKind with hIso | ⟨C, hC, hCSmooth, hCIrr, hCAvoid, e, he⟩
      · let := hIso
        let e := (asIso b).symm
        have he : e.hom ≫ b = 𝟙 current.obj.left := (asIso b).inv_hom_id
        have hMap : ρ.symm.iso.hom ≫ ρ.symm.target.ι = ρ.symm.source.ι ≫ e.hom := by
          apply (cancel_mono b).mp
          simp only [Category.assoc, he, Category.comp_id]
          simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using hρ.symm
        have hIsoOver : ρ.symm.IsOver e.hom (𝟙 B) := by
          simpa only [Scheme.PartialIso.IsOver, Category.comp_id] using hMap
        refine Or.inl ⟨e, rational_eq_of_isOver_id ρ.symm e.hom hIsoOver, ?_⟩
        change e.hom ≫ sB = current.obj.hom
        rw [← hb, ← Category.assoc, he, Category.id_comp]
      · exact Or.inr ⟨C, b, hC, hCSmooth, hCIrr, hCAvoid,
          rational_eq_of_isOver_id ρ b hρ, hb, e, he⟩
  have hStage : P next :=
    StageProjectiveTo.of_morphism cB hProjB hcBOver
      (rational_eq_of_isOver_id next.fromBase.symm cB hPrefix.symm)
  exact ⟨hProjB, hPrefix, hChain.tail hStep hStage⟩

private theorem appendUpwardOnOpen {X₁ : Over 𝐒} [IsNoetherian X₁.left]
    (U : X₁.left.Opens) {initial current : FactorStage 𝐒 X₁}
    (c : current.obj.left ⟶ X₁.left) (hc : c ≫ X₁.hom = current.obj.hom)
    (hMark : current.marked = c ⁻¹ᵁ U) (hcProj : IsGrothendieckProjective c)
    (hp : current.fromBase.IsOver (𝟙 X₁.left) c)
    (hChain : FactorChain (fun a : FactorStage 𝐒 X₁ =>
      StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap) initial current)
    {B : Scheme.{0}} (sB : B ⟶ 𝐒) (hInt : IsIntegral B)
    (hPr : IsProper sB) (hSm : Smooth sB)
    (b : B ⟶ current.obj.left) (hb : b ≫ current.obj.hom = sB)
    (hbProj : IsGrothendieckProjective b)
    (cB : B ⟶ X₁.left) (hcB : b ≫ c = cB)
    (O : current.obj.left.Opens) (hO : (O : Set current.obj.left).Nonempty)
    [IsIso (b ∣_ O)] (hSource : current.marked ≤ O)
    (hKind : IsIso b ∨ ∃ C : current.obj.left.IdealSheafData,
      C.support ≠ ⊤ ∧ Smooth (C.subschemeι ≫ current.obj.hom) ∧
      IrreducibleSpace C.subscheme ∧
      Disjoint (C.support : Set current.obj.left) (current.marked : Set current.obj.left) ∧
      ∃ e : B ≅ C.blowUp, e.hom ≫ C.blowUpπ = b) :
    ∃ pB : X₁.left.PartialIso B,
      IsGrothendieckProjective cB ∧ pB.IsOver (𝟙 X₁.left) cB ∧
        FactorChain (fun a : FactorStage 𝐒 X₁ =>
          StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap) initial
          ⟨Over.mk sB, hInt, hPr, hSm, cB ⁻¹ᵁ U, pB⟩ := by
  let := current.integral
  let := hInt
  have hDense : Dense (O : Set current.obj.left) := O.isOpen.dense hO
  have hPre : ((b ⁻¹ᵁ O : B.Opens) : Set B).Nonempty := by
    obtain ⟨y, hy⟩ := hO
    obtain ⟨x, _⟩ := (b ∣_ O).surjective ⟨y, hy⟩
    exact ⟨x.1, x.2⟩
  have hDensePre : Dense ((b ⁻¹ᵁ O : B.Opens) : Set B) := (b ⁻¹ᵁ O).isOpen.dense hPre
  let ρ := partialIsoOfRestriction b O hDense hDensePre
  have hρ : ρ.IsOver b (𝟙 current.obj.left) := restriction_isOver b O hDense hDensePre
  exact ⟨current.fromBase.trans ρ.symm,
    appendUpward U c hc hMark hcProj hp hChain sB hInt hPr hSm b hb hbProj cB hcB
      ρ hρ hSource (b.preimage_mono hSource) hKind⟩

private theorem appendUpwardIso {X₁ : Over 𝐒} [IsNoetherian X₁.left]
    (U : X₁.left.Opens) {initial current : FactorStage 𝐒 X₁}
    (c : current.obj.left ⟶ X₁.left) (hc : c ≫ X₁.hom = current.obj.hom)
    (hMark : current.marked = c ⁻¹ᵁ U) (hcProj : IsGrothendieckProjective c)
    (hp : current.fromBase.IsOver (𝟙 X₁.left) c)
    (hChain : FactorChain (fun a : FactorStage 𝐒 X₁ =>
      StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap) initial current)
    {B : Scheme.{0}} (sB : B ⟶ 𝐒) (hInt : IsIntegral B)
    (hPr : IsProper sB) (hSm : Smooth sB)
    (b : B ⟶ current.obj.left) [IsIso b] (hb : b ≫ current.obj.hom = sB)
    (cB : B ⟶ X₁.left) (hcB : b ≫ c = cB) :
    ∃ pB : X₁.left.PartialIso B,
      IsGrothendieckProjective cB ∧ pB.IsOver (𝟙 X₁.left) cB ∧
        FactorChain (fun a : FactorStage 𝐒 X₁ =>
          StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap) initial
          ⟨Over.mk sB, hInt, hPr, hSm, cB ⁻¹ᵁ U, pB⟩ := by
  let := current.integral
  have hbProj : IsGrothendieckProjective b :=
    «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».1 (asIso b)
  exact appendUpwardOnOpen U c hc hMark hcProj hp hChain sB hInt hPr hSm b hb hbProj
    cB hcB ⊤ Set.univ_nonempty le_top (Or.inl inferInstance)

/-- Replace one supplied blowup by its actual sequence of smooth irreducible-center blowups. -/
private theorem appendUpwardBlowup {X₁ : Over 𝐒} [IsNoetherian X₁.left]
    (U : X₁.left.Opens) {initial current : FactorStage 𝐒 X₁}
    (c : current.obj.left ⟶ X₁.left) (hc : c ≫ X₁.hom = current.obj.hom)
    (hMark : current.marked = c ⁻¹ᵁ U) (hcProj : IsGrothendieckProjective c)
    (hp : current.fromBase.IsOver (𝟙 X₁.left) c)
    (hChain : FactorChain (fun a : FactorStage 𝐒 X₁ =>
      StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap) initial current)
    (C : current.obj.left.IdealSheafData) (hC : C ≠ ⊥)
    (hCSm : Smooth (C.subschemeι ≫ current.obj.hom))
    (hAvoid : Disjoint (C.support : Set current.obj.left) (current.marked : Set current.obj.left))
    {B : Scheme.{0}} (sB : B ⟶ 𝐒) (hInt : IsIntegral B)
    (hPr : IsProper sB) (hSm : Smooth sB)
    (b : B ⟶ current.obj.left) (hb : b ≫ current.obj.hom = sB)
    (a : B ≅ C.blowUp) (ha : a.hom ≫ C.blowUpπ = b)
    (cB : B ⟶ X₁.left) (hcB : b ≫ c = cB) :
    ∃ pB : X₁.left.PartialIso B,
      IsGrothendieckProjective cB ∧ pB.IsOver (𝟙 X₁.left) cB ∧
        FactorChain (fun a : FactorStage 𝐒 X₁ =>
          StageProjectiveTo a.obj X₁ a.fromBase.symm.toRationalMap) initial
          ⟨Over.mk sB, hInt, hPr, hSm, cB ⁻¹ᵁ U, pB⟩ := by
  classical
  by_cases hCTop : C = ⊤
  · let : IsIso C.blowUpπ := by
      rw [hCTop]
      exact Scheme.IdealSheafData.blowUp.isIso_π_top
    let : IsIso b := ha ▸ inferInstanceAs (IsIso (a.hom ≫ C.blowUpπ))
    exact appendUpwardIso U c hc hMark hcProj hp hChain sB hInt hPr hSm b hb cB hcB
  let := current.integral
  let : current.obj.left.Over 𝐒 := OverClass.ofHom current.obj.hom
  let : IsProper (current.obj.left ↘ 𝐒) := current.proper
  let : Smooth (current.obj.left ↘ 𝐒) := current.smooth
  let : Smooth (C.subschemeι ≫ current.obj.left ↘ 𝐒) := hCSm
  obtain ⟨S, _, _, _, _, _, _, _, hGeom, hSteps, _, _, hCenters, hComposite, hAvoidS⟩ :=
    (blowup_steps current.obj.left C hC).2.2.1 hCTop
  let P (t : FactorStage 𝐒 X₁) := StageProjectiveTo t.obj X₁ t.fromBase.symm.toRationalMap
  let s (i : Fin (S.length + 1)) := S.stageMap i ≫ current.obj.hom
  let d (i : Fin (S.length + 1)) := S.stageMap i ≫ c
  have hOver (i : Fin (S.length + 1)) : d i ≫ X₁.hom = s i := by
    simp only [d, s, Category.assoc, hc]
  have hLift (i : Fin (S.length + 1)) :
      ∃ p : X₁.left.PartialIso (S.stage i), IsGrothendieckProjective (d i) ∧
        p.IsOver (𝟙 X₁.left) (d i) ∧
        FactorChain P initial ⟨Over.mk (s i), (hGeom i).1, (hGeom i).2.2.2.1,
          (hGeom i).2.2.2.2, d i ⁻¹ᵁ U, p⟩ := by
    induction i using Fin.induction with
    | zero =>
      let : IsIso (S.stageMap 0) := isIso_stageMap_zero S
      exact appendUpwardIso U c hc hMark hcProj hp hChain (s 0) (hGeom 0).1
        (hGeom 0).2.2.2.1 (hGeom 0).2.2.2.2 (S.stageMap 0) rfl (d 0) rfl
    | succ j ih =>
      obtain ⟨p, hProj, hp', hChain'⟩ := ih
      let I := S.center j
      let bJ := S.step j
      let : IsIntegral (S.stage j.castSucc) := (hGeom j.castSucc).1
      have hI : I.support ≠ ⊤ := by
        intro h
        exact (hCenters j).2.2.2 (Scheme.IdealSheafData.support_eq_top_iff.mp h)
      have hAvoidJ : Disjoint (I.support : Set (S.stage j.castSucc))
          (d j.castSucc ⁻¹ᵁ U : Set (S.stage j.castSucc)) := by
        change Disjoint (I.support : Set (S.stage j.castSucc))
          ((S.stageMap j.castSucc ≫ c) ⁻¹ᵁ U : Set (S.stage j.castSucc))
        rw [Scheme.Hom.comp_preimage, ← hMark]
        exact hAvoidS current.marked hAvoid j
      have hSource : d j.castSucc ⁻¹ᵁ U ≤ I.support.compl := by
        intro x hx hxI
        exact Set.disjoint_left.mp hAvoidJ hxI hx
      have hNonempty : (I.support.compl : Set (S.stage j.castSucc)).Nonempty := by
        by_contra h
        apply hI
        simpa using (Set.not_nonempty_iff_eq_empty.mp h)
      obtain ⟨e, he, _⟩ := IsBlowUp.exists_iso (hSteps j).1
        (Scheme.IdealSheafData.blowUp.isBlowUp I)
      let : IsIso (bJ ∣_ I.support.compl) := by
        have hIsoLift : IsIso (e.hom ∣_ (I.blowUpπ ⁻¹ᵁ I.support.compl)) := inferInstance
        have hIsoBlowup := Scheme.IdealSheafData.blowUp.isIso_π_restrict_compl_support I
        change IsIso (S.step j ∣_ I.support.compl)
        rw [← he, morphismRestrict_comp]
        exact IsIso.comp_isIso' hIsoLift hIsoBlowup
      have hbJ : bJ ≫ s j.castSucc = s j.succ := by
        simp only [bJ, s, AlgebraicGeometry.stageMap_succ, Category.assoc]
      have hdJ : bJ ≫ d j.castSucc = d j.succ := by
        simp only [bJ, d, AlgebraicGeometry.stageMap_succ, Category.assoc]
      exact appendUpwardOnOpen U (initial := initial)
        (current := ⟨Over.mk (s j.castSucc), (hGeom j.castSucc).1, (hGeom j.castSucc).2.2.2.1,
          (hGeom j.castSucc).2.2.2.2, d j.castSucc ⁻¹ᵁ U, p⟩)
        (d j.castSucc) (hOver j.castSucc) rfl hProj hp' hChain'
        (s j.succ) (hGeom j.succ).1 (hGeom j.succ).2.2.2.1 (hGeom j.succ).2.2.2.2
        bJ hbJ (hSteps j).2 (d j.succ) hdJ I.support.compl hNonempty hSource
        (Or.inr ⟨I, hI, (hCenters j).1, (hCenters j).2.2.1, hAvoidJ, e, he⟩)
  let last := Fin.last S.length
  obtain ⟨p, hProj, hp', hChain'⟩ := hLift last
  obtain ⟨e, he, _⟩ := IsBlowUp.exists_iso hComposite
    (Scheme.IdealSheafData.blowUp.isBlowUp C)
  let eStage : S.stage last ≅ C.blowUp := e
  have heStage : eStage.hom ≫ C.blowUpπ = S.stageMap last := he
  let finish : S.stage last ≅ B := eStage ≪≫ a.symm
  let : IsIso finish.inv := finish.isIso_inv
  have hFinish : finish.hom ≫ b = S.stageMap last := by
    rw [← ha]
    change (eStage.hom ≫ a.inv) ≫ a.hom ≫ C.blowUpπ = S.stageMap last
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using heStage
  have hBack : finish.inv ≫ S.stageMap last = b := by
    rw [← hFinish, Iso.inv_hom_id_assoc]
  have hbFinish : finish.inv ≫ s last = sB := by
    change finish.inv ≫ S.stageMap last ≫ current.obj.hom = sB
    rw [← Category.assoc, hBack, hb]
  have hdFinish : finish.inv ≫ d last = cB := by
    change finish.inv ≫ S.stageMap last ≫ c = cB
    rw [← Category.assoc, hBack, hcB]
  exact appendUpwardIso U (initial := initial)
    (current := ⟨Over.mk (s last), (hGeom last).1, (hGeom last).2.2.2.1,
      (hGeom last).2.2.2.2, d last ⁻¹ᵁ U, p⟩)
    (d last) (hOver last) rfl hProj hp' hChain'
    sB hInt hPr hSm finish.inv hbFinish cB hdFinish

private theorem eqToHom_comp_of_transport {A B T : Scheme.{0}} (e : A = B)
    (s : A ⟶ T) (t : B ⟶ T) (h : e ▸ s = t) : eqToHom e ≫ t = s := by
  subst B
  simpa using h.symm

private theorem transported_id_eqToHom {A B : Scheme.{0}} (e : A = B) :
    (e.symm ▸ (𝟙 B) : A ⟶ B) = eqToHom e := by
  subst B
  simp

/-- The fixed starting stage uses the actual identity partial isomorphism. -/
private noncomputable def initialUpwardStage {X₁ : Over 𝐒}
    [IsIntegral X₁.left] [IsProper X₁.hom] [Smooth X₁.hom] (U : X₁.left.Opens) :
    FactorStage 𝐒 X₁ :=
  ⟨X₁, inferInstance, inferInstance, inferInstance, U, .ofIso (Iso.refl _)⟩

/-- Cross the initial identification of the first supplied vertex with the base. -/
private theorem liftInitialVertex {X₁ : Over 𝐒}
    [IsIntegral X₁.left] [IsProper X₁.hom] [Smooth X₁.hom] [IsNoetherian X₁.left]
    (U : X₁.left.Opens) {A : Scheme.{0}} (s : A ⟶ 𝐒)
    (hInt : IsIntegral A) (hPr : IsProper s) (hSm : Smooth s)
    (c : A ⟶ X₁.left) (e : A = X₁.left)
    (hOver : eqToHom e ≫ X₁.hom = s) (hComposite : c = eqToHom e) :
    ∃ p : X₁.left.PartialIso A, IsGrothendieckProjective c ∧
      p.IsOver (𝟙 X₁.left) c ∧
      FactorChain (fun t : FactorStage 𝐒 X₁ =>
        StageProjectiveTo t.obj X₁ t.fromBase.symm.toRationalMap)
        (initialUpwardStage (X₁ := X₁) U) ⟨Over.mk s, hInt, hPr, hSm, c ⁻¹ᵁ U, p⟩ := by
  let initial := initialUpwardStage (X₁ := X₁) U
  have hId : initial.fromBase.IsOver (𝟙 X₁.left) (𝟙 X₁.left) := by
    change (X₁.left.topIso ≪≫ Iso.refl _ ≪≫ X₁.left.topIso.symm).hom ≫
        (⊤ : X₁.left.Opens).ι ≫ 𝟙 X₁.left = (⊤ : X₁.left.Opens).ι ≫ 𝟙 X₁.left
    simp
  have hIdProj : IsGrothendieckProjective (𝟙 X₁.left) :=
    «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition».1 (Iso.refl _)
  have hInitial : FactorChain (fun t : FactorStage 𝐒 X₁ =>
      StageProjectiveTo t.obj X₁ t.fromBase.symm.toRationalMap) initial initial :=
    FactorChain.refl (StageProjectiveTo.of_morphism (𝟙 X₁.left) hIdProj
      (Category.id_comp X₁.hom)
      (rational_eq_of_isOver_id initial.fromBase.symm (𝟙 X₁.left) hId.symm))
  have hComposite₀ : eqToHom e ≫ 𝟙 X₁.left = c :=
    (Category.comp_id (eqToHom e)).trans hComposite.symm
  let start : A ≅ initial.obj.left := eqToIso e
  let : IsIso start.hom := start.isIso_hom
  exact appendUpwardIso U (initial := initial) (current := initial)
    (𝟙 X₁.left) (Category.id_comp X₁.hom) (Scheme.Hom.id_preimage U).symm
    hIdProj hId hInitial s hInt hPr hSm start.hom hOver c hComposite₀

/-- Transfer the built prefix across the endpoint identification and read its rational map. -/
private theorem closeAtEndpoint {X₁ : Over 𝐒} [IsNoetherian X₁.left]
    (U : X₁.left.Opens) {initial current : FactorStage 𝐒 X₁}
    (c : current.obj.left ⟶ X₁.left) (hc : c ≫ X₁.hom = current.obj.hom)
    (hMark : current.marked = c ⁻¹ᵁ U) (hcProj : IsGrothendieckProjective c)
    (hp : current.fromBase.IsOver (𝟙 X₁.left) c)
    (hChain : FactorChain (fun t : FactorStage 𝐒 X₁ =>
      StageProjectiveTo t.obj X₁ t.fromBase.symm.toRationalMap) initial current)
    {X' : Scheme.{0}} (s' : X' ⟶ 𝐒)
    (hInt : IsIntegral X') (hPr : IsProper s') (hSm : Smooth s')
    (g : X' ⟶ X₁.left) (hg : s' = g ≫ X₁.hom)
    (e : current.obj.left = X') (he : eqToHom e ≫ g = c) :
    ∃ p : X₁.left.PartialIso X',
      FactorChain (fun t : FactorStage 𝐒 X₁ =>
        StageProjectiveTo t.obj X₁ t.fromBase.symm.toRationalMap)
        initial ⟨Over.mk s', hInt, hPr, hSm, g ⁻¹ᵁ U, p⟩ ∧
      p.symm.toRationalMap = g.toRationalMap := by
  let finish : current.obj.left ≅ X' := eqToIso e
  let : IsIso finish.inv := finish.isIso_inv
  have hFinish : finish.hom ≫ g = c := he
  have hDown : finish.inv ≫ c = g :=
    (congrArg (fun m : current.obj.left ⟶ X₁.left => finish.inv ≫ m) hFinish.symm).trans
      (finish.inv_hom_id_assoc g)
  have hOverFinish : finish.inv ≫ current.obj.hom = s' := by
    calc
      _ = finish.inv ≫ (c ≫ X₁.hom) :=
        congrArg (fun m : current.obj.left ⟶ 𝐒 => finish.inv ≫ m) hc.symm
      _ = (finish.inv ≫ c) ≫ X₁.hom := (Category.assoc _ _ _).symm
      _ = g ≫ X₁.hom := congrArg (fun m : X' ⟶ X₁.left => m ≫ X₁.hom) hDown
      _ = s' := hg.symm
  obtain ⟨p, _, hp', hChain'⟩ := appendUpwardIso U c hc hMark hcProj hp hChain
    s' hInt hPr hSm finish.inv hOverFinish g hDown
  exact ⟨p, hChain', rational_eq_of_isOver_id p.symm g hp'.symm⟩

section SuppliedChain

variable {X₁ : Over 𝐒} [IsIntegral X₁.left] [Smooth X₁.hom]
variable {U : X₁.left.Opens} {X' : Scheme.{0}} {s' : X' ⟶ 𝐒}
variable {hInt : IsIntegral X'} {hSep : Scheme.IsSeparated X'} {hFT : FiniteType s'}
variable {hSm : Smooth s'} {h₁sep : Scheme.IsSeparated X₁.left} {h₁ft : FiniteType X₁.hom}
variable {g : X' ⟶ X₁.left} {hg : s' = g ≫ X₁.hom}
variable (chain : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
  X₁.left X' X₁.hom s' inferInstance h₁sep h₁ft inferInstance hInt hSep hFT hSm g hg U)

private theorem suppliedStart_over :
    eqToHom chain.start ≫ X₁.hom = chain.structureMap 0 :=
  eqToHom_comp_of_transport chain.start _ _ chain.start_structure

private theorem suppliedStart_composite : chain.composite 0 = eqToHom chain.start :=
  chain.composite_start.trans (transported_id_eqToHom chain.start)

private theorem suppliedComposite_over (j : Fin (chain.length + 1)) :
    chain.composite j ≫ X₁.hom = chain.structureMap j := by
  induction j using Fin.induction with
  | zero =>
    exact (congrArg (fun m : chain.vertex 0 ⟶ X₁.left => m ≫ X₁.hom)
      (suppliedStart_composite chain)).trans (suppliedStart_over chain)
  | succ j ih =>
    rw [chain.composite_step, Category.assoc, ih, chain.step_over]

/-- Properness of a single supplied step follows from its actual blowup presentation. -/
private theorem suppliedStep_proper (j : Fin chain.length) : IsProper (chain.step j) := by
  let : FiniteType (chain.structureMap j.castSucc) := chain.vertex_finite_type j.castSucc
  let : IsLocallyNoetherian (chain.vertex j.castSucc) :=
    LocallyOfFiniteType.isLocallyNoetherian (chain.structureMap j.castSucc)
  obtain ⟨e, he⟩ := chain.blowup_iso j
  let : IsProper (chain.center j).blowUpπ :=
    Scheme.IdealSheafData.blowUp.isProper_π (chain.center j)
  exact he ▸ inferInstanceAs (IsProper (e.hom ≫ (chain.center j).blowUpπ))

private theorem suppliedVertex_proper (hBase : IsProper X₁.hom) (j : Fin (chain.length + 1)) :
    IsProper (chain.structureMap j) := by
  let := hBase
  induction j using Fin.induction with
  | zero =>
    rw [← suppliedStart_over chain]
    infer_instance
  | succ j ih =>
    let : IsProper (chain.step j) := suppliedStep_proper chain j
    let := ih
    rw [chain.step_over]
    infer_instance

private noncomputable def suppliedStage (hPr : ∀ j, IsProper (chain.structureMap j))
    (j : Fin (chain.length + 1)) (p : X₁.left.PartialIso (chain.vertex j)) : FactorStage 𝐒 X₁ :=
  ⟨Over.mk (chain.structureMap j), chain.vertex_integral j, hPr j,
    chain.vertex_smooth j, chain.composite j ⁻¹ᵁ U, p⟩

variable [IsProper X₁.hom]

private noncomputable def VertexLift (hPr : ∀ j, IsProper (chain.structureMap j))
    (j : Fin (chain.length + 1)) : Prop :=
  ∃ p : X₁.left.PartialIso (chain.vertex j),
    IsGrothendieckProjective (chain.composite j) ∧ p.IsOver (𝟙 X₁.left) (chain.composite j) ∧
    FactorChain (fun t : FactorStage 𝐒 X₁ =>
      StageProjectiveTo t.obj X₁ t.fromBase.symm.toRationalMap)
      (initialUpwardStage (X₁ := X₁) U) (suppliedStage chain hPr j p)

private theorem liftSuppliedZero [IsNoetherian X₁.left]
    (hPr : ∀ j, IsProper (chain.structureMap j)) :
    VertexLift chain hPr 0 := by
  unfold VertexLift
  exact liftInitialVertex U (chain.structureMap 0) (chain.vertex_integral 0)
    (hPr 0) (chain.vertex_smooth 0) (chain.composite 0) chain.start
    (suppliedStart_over chain) (suppliedStart_composite chain)

private theorem liftSuppliedSuccessor [IsNoetherian X₁.left]
    (hPr : ∀ j, IsProper (chain.structureMap j))
    (j : Fin chain.length) (ih : VertexLift chain hPr j.castSucc) :
    VertexLift chain hPr j.succ := by
  unfold VertexLift at ih ⊢
  obtain ⟨p, hProj, hp, hChain⟩ := ih
  obtain ⟨a, ha⟩ := chain.blowup_iso j
  have hC : chain.center j ≠ ⊥ := by
    simpa only [Scheme.IdealSheafData.zero_eq_bot] using chain.center_nonzero j
  have hAvoid : Disjoint ((chain.center j).support : Set (chain.vertex j.castSucc))
      ((chain.composite j.castSucc ⁻¹ᵁ U : (chain.vertex j.castSucc).Opens) :
        Set (chain.vertex j.castSucc)) := by
    rw [← (chain.center j).range_subschemeι]
    simpa only [Scheme.Hom.coe_preimage] using chain.centers_avoid_open j
  exact appendUpwardBlowup U
    (initial := initialUpwardStage (X₁ := X₁) U)
    (current := suppliedStage chain hPr j.castSucc p)
    (chain.composite j.castSucc) (suppliedComposite_over chain j.castSucc) rfl
    hProj hp hChain (chain.center j) hC (chain.center_smooth j) hAvoid
    (chain.structureMap j.succ) (chain.vertex_integral j.succ) (hPr j.succ)
    (chain.vertex_smooth j.succ) (chain.step j) (chain.step_over j).symm a ha
    (chain.composite j.succ) (chain.composite_step j).symm

private theorem liftSuppliedVertices [IsNoetherian X₁.left]
    (hPr : ∀ j, IsProper (chain.structureMap j))
    (j : Fin (chain.length + 1)) : VertexLift chain hPr j := by
  exact Fin.induction (motive := fun k => VertexLift chain hPr k)
    (liftSuppliedZero chain hPr) (liftSuppliedSuccessor chain hPr) j

end SuppliedChain

end HodgeAtoms.BlowupUp

@[expose] public section

namespace HodgeAtoms

/-- A chain of smooth blowups `g : X' ⟶ X₁` away from `U` is a factor chain from `X₁` up to `X'`
through stages projective over `X₁`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.blowup_up"]
theorem factorChain_blowup_up
    {X₁ : Over 𝐒} [IsIntegral X₁.left] [IsProper X₁.hom] [Smooth X₁.hom]
    (U : X₁.left.Opens)
    {X' : Scheme.{0}} (s' : X' ⟶ 𝐒)
    (hInt : IsIntegral X') (hSep : Scheme.IsSeparated X') (hFT : FiniteType s')
    (hSm : Smooth s') (hPr : IsProper s')
    (h₁sep : Scheme.IsSeparated X₁.left) (h₁ft : FiniteType X₁.hom)
    (g : X' ⟶ X₁.left) (hg : s' = g ≫ X₁.hom)
    (chain : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain X₁.left X' X₁.hom s'
      inferInstance h₁sep h₁ft inferInstance hInt hSep hFT hSm g hg U) :
    ∃ p : X₁.left.PartialIso X',
      FactorChain (fun s : FactorStage 𝐒 X₁ =>
          StageProjectiveTo s.obj X₁ s.fromBase.symm.toRationalMap)
        ⟨X₁, inferInstance, inferInstance, inferInstance, U, .ofIso (Iso.refl _)⟩
        ⟨Over.mk s', hInt, hPr, hSm, g ⁻¹ᵁ U, p⟩ ∧
      p.symm.toRationalMap = g.toRationalMap := by
  let : IsLocallyNoetherian X₁.left := LocallyOfFiniteType.isLocallyNoetherian X₁.hom
  let : CompactSpace X₁.left := QuasiCompact.compactSpace_of_compactSpace X₁.hom
  let : IsNoetherian X₁.left := ⟨⟩
  have hVertexProper (j : Fin (chain.length + 1)) : IsProper (chain.structureMap j) :=
    BlowupUp.suppliedVertex_proper chain inferInstance j
  let last := Fin.last chain.length
  have hLast := BlowupUp.liftSuppliedVertices chain hVertexProper last
  unfold BlowupUp.VertexLift at hLast
  obtain ⟨pLast, hProj, hp, hChain⟩ := hLast
  have hEndpoint : eqToHom chain.finish ≫ g = chain.composite last :=
    BlowupUp.eqToHom_comp_of_transport chain.finish _ _ chain.composite_finish
  exact BlowupUp.closeAtEndpoint U (current := BlowupUp.suppliedStage chain hVertexProper last pLast)
    (chain.composite last) (BlowupUp.suppliedComposite_over chain last) rfl hProj hp hChain
    s' hInt hPr hSm g hg chain.finish hEndpoint

end HodgeAtoms
