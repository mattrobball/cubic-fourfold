module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.unit_inclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.frame_section
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.short_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.degree_one
import Mathlib.Topology.Sheaves.Skyscraper
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- Under the rank-one fiber hypothesis, for a fixed section, point, neighborhood, and restricted local frame, two unit-and-integer expressions of that section have equal integers and equal unit sections. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child4"]
theorem localNormalForm_uniqueness :
    (h_rank_one : ∀ x : Y, Module.finrank ℂ (E x) = 1) →
    ∀ (U : Opens Y) (s : LocalFrame d Y E U),
      ∀ (x : (gradedFrameSheaf d Y E).obj.obj (op U)) (y : U)
        (W : Opens Y) (h : W ≤ U) (hy : y.1 ∈ W)
        (t : LocalFrame d Y E W)
        (ht : ∀ z : W, t.toSection z = s.toSection ⟨z, h z.2⟩)
        (n : ℤ) (u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W)),
        (gradedFrameSheaf d Y E).obj.map (homOfLE h).op x =
          (gradedFrameUnitInclusion d Y E).hom.app (op W) u +
            n • gradedFrameSection d Y E W t →
        ∀ (m : ℤ) (v : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W)),
          (gradedFrameSheaf d Y E).obj.map (homOfLE h).op x =
            (gradedFrameUnitInclusion d Y E).hom.app (op W) v +
              m • gradedFrameSection d Y E W t → n = m ∧ u = v := by
  intro _h_rank_one U s x y W h hy t _ht n u hxu m v hxv
  have heq :
      (gradedFrameUnitInclusion d Y E).hom.app (op W) u + n • gradedFrameSection d Y E W t =
        (gradedFrameUnitInclusion d Y E).hom.app (op W) v + m • gradedFrameSection d Y E W t :=
    hxu.symm.trans hxv
  let J := Opens.grothendieckTopology (TopCat.of Y)
  have hnm : n = m := by
    let A := AddCommGrpCat.of (ULift.{0} ℤ)
    let Q := (Functor.const (Opens Y)ᵒᵖ).obj A
    have hdeg_unit : ∀ w,
        ((gradedFrameDegreeMap d Y E).hom.app (op W)).hom
          (((gradedFrameUnitInclusion d Y E).hom.app (op W)).hom w) = 0 := by
      intro w
      have hz : gradedFrameUnitInclusion d Y E ≫ gradedFrameDegreeMap d Y E = 0 :=
        (gradedFrameShortComplex d Y E).zero
      have hz_app := congrArg (fun f => (f.hom.app (op W)).hom w) hz
      simpa [AddCommGrpCat.hom_comp, AddCommGrpCat.hom_zero] using hz_app
    have hdeg_eq := congrArg ((gradedFrameDegreeMap d Y E).hom.app (op W)).hom heq
    rw [map_add, map_add, map_zsmul, map_zsmul, hdeg_unit u, hdeg_unit v, zero_add, zero_add] at hdeg_eq
    have hconst_one :
        ((constantSheaf J AddCommGrpCat).obj A).obj.map (Limits.terminal.from W).op
          (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app A)
            (ULift.up (1 : ℤ))) =
          (toSheafify J Q).app (op W) (ULift.up (1 : ℤ)) := by
      rw [← sheafificationAdjunction_unit_app]
      dsimp [constantSheafAdj, constantSheaf]
      rw [Adjunction.comp_unit_app]
      simp only [constantPresheafAdj_unit_app]
      exact (NatTrans.naturality_apply
        ((sheafificationAdjunction J AddCommGrpCat).unit.app Q)
        (Limits.terminal.from W).op (ULift.up (1 : ℤ))).symm
    have hdeg_sec :
        ((gradedFrameDegreeMap d Y E).hom.app (op W)).hom (gradedFrameSection d Y E W t) =
          ((toSheafify J Q).app (op W)).hom (ULift.up (1 : ℤ)) :=
      (gradedFrameDegreeOne d Y E W t).trans hconst_one
    rw [hdeg_sec, ← map_zsmul, ← map_zsmul] at hdeg_eq
    have hsmul : ∀ k : ℤ, k • (ULift.up (1 : ℤ) : A) = ULift.up k := by
      intro k
      apply ULift.ext
      simp
    rw [hsmul n, hsmul m] at hdeg_eq
    classical
    let S : Sheaf J AddCommGrpCat := skyscraperSheaf (X := TopCat.of Y) y.1 A
    let f_stalk : TopCat.Presheaf.stalk (X := TopCat.of Y) Q y.1 ⟶ A :=
      Limits.colimit.desc _ (Limits.Cocone.mk A {
        app := fun _ => 𝟙 A
        naturality := fun _ _ _ => by dsimp [Q]
      })
    let φ : Q ⟶ skyscraperPresheaf (X := TopCat.of Y) y.1 A :=
      StalkSkyscraperPresheafAdjunctionAuxs.toSkyscraperPresheaf (X := TopCat.of Y) y.1 f_stalk
    let φ_sheaf : (presheafToSheaf J AddCommGrpCat).obj Q ⟶ S :=
      ((sheafificationAdjunction J AddCommGrpCat).homEquiv Q S).symm φ
    have hfac : toSheafify J Q ≫ φ_sheaf.hom = φ := by
      have h1 := ((sheafificationAdjunction J AddCommGrpCat).homEquiv_unit (f := φ_sheaf)).symm
      have h2 := ((sheafificationAdjunction J AddCommGrpCat).homEquiv Q S).apply_symm_apply φ
      exact h1.trans h2
    have hφ_eq : (φ.app (op W)).hom (ULift.up n) = (φ.app (op W)).hom (ULift.up m) := by
      have h1 := congrArg (fun τ => (τ.app (op W)).hom (ULift.up n)) hfac
      have h2 := congrArg (fun τ => (τ.app (op W)).hom (ULift.up m)) hfac
      simp only [NatTrans.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h1 h2
      exact (h1.symm.trans (congrArg (φ_sheaf.hom.app (op W)).hom hdeg_eq)).trans h2
    have hW : (skyscraperPresheaf (X := TopCat.of Y) y.1 A).obj (op W) = A := ite_eq_left hy
    have hφW : φ.app (op W) = eqToHom hW.symm := by
      have h1 : φ.app (op W) =
          TopCat.Presheaf.germ (X := TopCat.of Y) Q W y.1 hy ≫ f_stalk ≫ eqToHom hW.symm :=
        dite_eq_left (hc := hy)
      have hg : TopCat.Presheaf.germ (X := TopCat.of Y) Q W y.1 hy ≫ f_stalk = 𝟙 A :=
        Limits.colimit.ι_desc _ _
      rw [h1, ← Category.assoc, hg]
      exact Category.id_comp (eqToHom hW.symm)
    rw [hφW] at hφ_eq
    have hinv := congrArg (eqToHom hW :
      (skyscraperPresheaf (X := TopCat.of Y) y.1 A).obj (op W) ⟶ A).hom hφ_eq
    have hcancel : ∀ a : A,
        (eqToHom hW : (skyscraperPresheaf (X := TopCat.of Y) y.1 A).obj (op W) ⟶ A).hom
          ((eqToHom hW.symm :
            A ⟶ (skyscraperPresheaf (X := TopCat.of Y) y.1 A).obj (op W)).hom a) = a := by
      intro a
      have hc : (eqToHom hW.symm :
            A ⟶ (skyscraperPresheaf (X := TopCat.of Y) y.1 A).obj (op W)) ≫
          (eqToHom hW : (skyscraperPresheaf (X := TopCat.of Y) y.1 A).obj (op W) ⟶ A) = 𝟙 A := by
        rw [eqToHom_trans, eqToHom_refl]
      have hca := congrArg (fun f : A ⟶ A => f.hom a) hc
      simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_id,
        AddMonoidHom.id_apply] using hca
    exact congrArg ULift.down (((hcancel (ULift.up n)).symm.trans hinv).trans (hcancel (ULift.up m)))
  refine ⟨hnm, ?_⟩
  subst hnm
  have huv :
      (gradedFrameUnitInclusion d Y E).hom.app (op W) u =
        (gradedFrameUnitInclusion d Y E).hom.app (op W) v :=
    add_right_cancel heq
  let unitSheaf :=
    (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
  have hratio_exists :
      ∀ (V : Opens Y) (a b : LocalFrame d Y E V),
        ∃ c : unitSheaf.obj.obj (op V),
          ∀ z : V, b.toSection z =
            (((Additive.toMul c :
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op V))ˣ).val z) •
                a.toSection z) := by
    intro V a b
    let f : V → ℂ := fun z =>
      (trivializationAt ℂ E z.1 ⟨z.1, b.toSection z⟩).2 / (trivializationAt ℂ E z.1 ⟨z.1, a.toSection z⟩).2
    let g : V → ℂ := fun z =>
      (trivializationAt ℂ E z.1 ⟨z.1, a.toSection z⟩).2 / (trivializationAt ℂ E z.1 ⟨z.1, b.toSection z⟩).2
    have htriv_nz : ∀ (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℂ] (z : V) (hz : z.1 ∈ e.baseSet)
        (c : LocalFrame d Y E V), (e ⟨z.1, c.toSection z⟩).2 ≠ 0 := by
      intro e _ z hz c h0
      let hlin := e.linearEquivAt ℂ z.1 hz
      have h1 : hlin (c.toSection z) = 0 := (e.linearEquivAt_apply (R := ℂ) z.1 hz (c.toSection z)).trans h0
      exact c.ne_zero z (hlin.injective (h1.trans (map_zero hlin).symm))
    have hsmul_f : ∀ z : V, b.toSection z = f z • a.toSection z := by
      intro z
      let e := trivializationAt ℂ E z.1
      have hz : z.1 ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E z.1
      let hlin := e.linearEquivAt ℂ z.1 hz
      apply hlin.injective
      rw [map_smul, smul_eq_mul, e.linearEquivAt_apply z.1 hz (a.toSection z),
        e.linearEquivAt_apply z.1 hz (b.toSection z)]
      exact (div_mul_cancel₀ _ (htriv_nz e z hz a)).symm
    have hfg : ∀ z : V, f z * g z = 1 := by
      intro z
      let e := trivializationAt ℂ E z.1
      have hz : z.1 ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E z.1
      have ha : (e ⟨z.1, a.toSection z⟩).2 ≠ 0 := htriv_nz e z hz a
      have hb : (e ⟨z.1, b.toSection z⟩).2 ≠ 0 := htriv_nz e z hz b
      change (e ⟨z.1, b.toSection z⟩).2 / (e ⟨z.1, a.toSection z⟩).2 *
          ((e ⟨z.1, a.toSection z⟩).2 / (e ⟨z.1, b.toSection z⟩).2) = 1
      field_simp
    have hcont_ratio : ∀ (a' b' : LocalFrame d Y E V)
        (r : V → ℂ) (hr : ∀ z : V, b'.toSection z = r z • a'.toSection z),
        ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω r := by
      intro a' b' r hr z₀
      let e₀ := trivializationAt ℂ E z₀.1
      have hz₀ : z₀.1 ∈ e₀.baseSet := mem_baseSet_trivializationAt ℂ E z₀.1
      have hopen : IsOpen {z : V | z.1 ∈ e₀.baseSet} :=
        e₀.open_baseSet.preimage continuous_subtypeVal
      have hmem : {z : V | z.1 ∈ e₀.baseSet} ∈ nhds z₀ := hopen.mem_nhds hz₀
      have heq_nhds : r =ᶠ[nhds z₀] fun z : V =>
          (e₀ ⟨z.1, b'.toSection z⟩).2 / (e₀ ⟨z.1, a'.toSection z⟩).2 := by
        filter_upwards [hmem] with z hz
        let hlin := e₀.linearEquivAt ℂ z.1 hz
        have hlin_eq := congrArg hlin (hr z)
        rw [map_smul, smul_eq_mul, e₀.linearEquivAt_apply z.1 hz (a'.toSection z),
          e₀.linearEquivAt_apply z.1 hz (b'.toSection z)] at hlin_eq
        exact (eq_div_iff (htriv_nz e₀ z hz a')).2 hlin_eq.symm
      have ha_diff : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω
          (fun z : V => (e₀ ⟨z.1, a'.toSection z⟩).2) z₀ :=
        (Bundle.contMDiffAt_totalSpace_iff.mp (a'.contMDiff z₀)).2
      have hb_diff : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω
          (fun z : V => (e₀ ⟨z.1, b'.toSection z⟩).2) z₀ :=
        (Bundle.contMDiffAt_totalSpace_iff.mp (b'.contMDiff z₀)).2
      exact (hb_diff.div₀ ha_diff (htriv_nz e₀ z₀ hz₀ a')).congr_of_eventuallyEq heq_nhds
    have hsmul_g : ∀ z : V, a.toSection z = g z • b.toSection z := by
      intro z
      rw [hsmul_f z, smul_smul, mul_comm (g z) (f z), hfg z, one_smul]
    let fSec : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op V) :=
      ⟨f, hcont_ratio a b f hsmul_f⟩
    let gSec : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op V) :=
      ⟨g, hcont_ratio b a g hsmul_g⟩
    have hf_mul_g : fSec * gSec = 1 := by
      apply TauCeti.holomorphicStructureSheaf.ext
      intro z
      exact hfg z
    have hg_mul_f : gSec * fSec = 1 := by
      rw [mul_comm]
      exact hf_mul_g
    refine ⟨Additive.ofMul ⟨fSec, gSec, hf_mul_g, hg_mul_f⟩, ?_⟩
    intro z
    exact hsmul_f z
  have hratio_unique :
      ∀ (V : Opens Y) (a b : LocalFrame d Y E V) (c₁ c₂ : unitSheaf.obj.obj (op V)),
        (∀ z : V, b.toSection z =
          (((Additive.toMul c₁ :
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op V))ˣ).val z) •
              a.toSection z)) →
        (∀ z : V, b.toSection z =
          (((Additive.toMul c₂ :
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op V))ˣ).val z) •
              a.toSection z)) →
        c₁ = c₂ := by
    intro V a b c₁ c₂ h₁ h₂
    apply Additive.toMul.injective
    apply Units.ext
    apply TauCeti.holomorphicStructureSheaf.ext
    intro z
    let e := trivializationAt ℂ E z.1
    have hz : z.1 ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E z.1
    let hlin := e.linearEquivAt ℂ z.1 hz
    have hlin_eq := congrArg hlin ((h₁ z).symm.trans (h₂ z))
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hlin_eq
    have ha_nz : hlin (a.toSection z) ≠ 0 := fun h0 =>
      a.ne_zero z (hlin.injective (h0.trans (map_zero hlin).symm))
    exact mul_right_cancel₀ ha_nz hlin_eq
  let ratioUnit : ∀ (V : Opens Y), LocalFrame d Y E V → LocalFrame d Y E V →
      unitSheaf.obj.obj (op V) := fun V a b =>
    Classical.choose (hratio_exists V a b)
  have hratioUnit_spec : ∀ (V : Opens Y) (a b : LocalFrame d Y E V) (z : V),
      b.toSection z =
        (((Additive.toMul (ratioUnit V a b) :
          ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op V))ˣ).val z) •
            a.toSection z) := fun V a b =>
    Classical.choose_spec (hratio_exists V a b)
  let restrictFrame : ∀ {A B : Opens Y}, B ≤ A → LocalFrame d Y E A → LocalFrame d Y E B :=
    fun {A B} hBA a => LocalFrame.mk (fun z => a.toSection (Opens.inclusion hBA z)) (by
      let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
      exact (a.isLocalFrameOn.mono hBA).congr fun _ x hx => by
        have hxB : x ∈ B := hx
        have hxA : x ∈ A := hBA hxB
        simp only [hxB, hxA, ↓reduceDIte])
  let ι : TopCat.of W ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  let ℱ : Sheaf J AddCommGrpCat.{0} :=
    (TopCat.Sheaf.pushforward AddCommGrpCat.{0} ι).obj (W.sheafRestrict.obj unitSheaf)
  let VW : Opens Y → Opens Y := fun V =>
    (show Opens (TopCat.of Y) from W).isOpenEmbedding.isOpenMap.functor.obj ((Opens.map ι).obj V)
  have hVW_le_V : ∀ V : Opens Y, VW V ≤ V := by
    intro V z hz
    rcases hz with ⟨w, hw, rfl⟩
    exact hw
  have hVW_le_W : ∀ V : Opens Y, VW V ≤ W := by
    intro V z hz
    rcases hz with ⟨w, _, rfl⟩
    exact w.2
  have hW_le_VWW : W ≤ VW W := by
    intro z hz
    exact ⟨⟨z, hz⟩, hz, rfl⟩
  let Φ_on : ∀ V : Opens Y,
      (framePresentationPresheaf d Y E).obj (op (VW V)) →+ unitSheaf.obj.obj (op (VW V)) := by
    intro V
    let tV : LocalFrame d Y E (VW V) := restrictFrame (hVW_le_W V) t
    let rawΦ :
        unitSheaf.obj.obj (op (VW V)) × FreeAddCommGroup (LocalFrame d Y E (VW V)) →+
          unitSheaf.obj.obj (op (VW V)) := {
      toFun := fun p => p.1 + FreeAddCommGroup.lift (fun s' => ratioUnit (VW V) tV s') p.2
      map_zero' := by simp
      map_add' := by
        intro p q
        dsimp
        rw [map_add]
        abel
    }
    refine QuotientAddGroup.lift _ rawΦ ?_
    refine (AddSubgroup.closure_le rawΦ.ker).2 ?_
    intro z hz
    rcases hz with ⟨w, s₁, s₂, hframe, rfl⟩
    change rawΦ (-w, FreeAddCommGroup.of s₂ - FreeAddCommGroup.of s₁) = 0
    have hmul : ratioUnit (VW V) tV s₂ = w + ratioUnit (VW V) tV s₁ := by
      apply hratio_unique (VW V) tV s₂
      · exact hratioUnit_spec (VW V) tV s₂
      · intro z
        rw [hframe z, hratioUnit_spec (VW V) tV s₁ z, smul_smul]
        rfl
    dsimp [rawΦ]
    rw [map_sub, FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of, hmul]
    abel
  let ψ : framePresentationPresheaf d Y E ⟶ ℱ.obj := {
    app := fun V =>
      (framePresentationPresheaf d Y E).map (homOfLE (hVW_le_V V.unop)).op ≫
        AddCommGrpCat.ofHom (Φ_on V.unop)
    naturality := by
      intro V₁ V₂ f
      ext z
      induction z using QuotientAddGroup.induction_on with
      | H a =>
          rcases a with ⟨u', F⟩
          have h12 : V₂.unop ≤ V₁.unop := leOfHom f.unop
          have hVW12 : VW V₂.unop ≤ VW V₁.unop := by
            intro z hz
            rcases hz with ⟨w, hw, rfl⟩
            exact ⟨w, h12 hw, rfl⟩
          change Φ_on V₂.unop
            (((framePresentationPresheaf d Y E).map (homOfLE (hVW_le_V V₂.unop)).op).hom
              (((framePresentationPresheaf d Y E).map f).hom (QuotientAddGroup.mk' _ (u', F)))) =
            (unitSheaf.obj.map (homOfLE hVW12).op).hom
              (Φ_on V₁.unop
                (((framePresentationPresheaf d Y E).map (homOfLE (hVW_le_V V₁.unop)).op).hom
                  (QuotientAddGroup.mk' _ (u', F))))
          have hcomp : f ≫ (homOfLE (hVW_le_V V₂.unop)).op =
              (homOfLE (hVW_le_V V₁.unop)).op ≫ (homOfLE hVW12).op := Subsingleton.elim _ _
          have hmap_eq :
              ((framePresentationPresheaf d Y E).map (homOfLE (hVW_le_V V₂.unop)).op).hom
                (((framePresentationPresheaf d Y E).map f).hom (QuotientAddGroup.mk' _ (u', F))) =
              ((framePresentationPresheaf d Y E).map (homOfLE hVW12).op).hom
                (((framePresentationPresheaf d Y E).map (homOfLE (hVW_le_V V₁.unop)).op).hom
                  (QuotientAddGroup.mk' _ (u', F))) := by
            have hthis := congrArg (fun g => ((framePresentationPresheaf d Y E).map g).hom
              (QuotientAddGroup.mk' _ (u', F))) hcomp
            rw [Functor.map_comp, Functor.map_comp, AddCommGrpCat.hom_comp,
              AddCommGrpCat.hom_comp] at hthis
            exact hthis
          rw [hmap_eq]
          generalize ((framePresentationPresheaf d Y E).map (homOfLE (hVW_le_V V₁.unop)).op).hom
              (QuotientAddGroup.mk' _ (u', F)) = q
          induction q using QuotientAddGroup.induction_on with
          | H b =>
              rcases b with ⟨u₁, F₁⟩
              change (unitSheaf.obj.map (homOfLE hVW12).op).hom u₁ +
                  FreeAddCommGroup.lift
                    (fun s' => ratioUnit (VW V₂.unop) (restrictFrame (hVW_le_W V₂.unop) t) s')
                    (FreeAddCommGroup.map (restrictFrame hVW12) F₁) =
                (unitSheaf.obj.map (homOfLE hVW12).op).hom
                  (u₁ + FreeAddCommGroup.lift
                    (fun s' => ratioUnit (VW V₁.unop) (restrictFrame (hVW_le_W V₁.unop) t) s') F₁)
              rw [map_add]
              congr 1
              induction F₁ using FreeAddCommGroup.induction_on with
              | zero => simp
              | of s₁ =>
                  simp only [FreeAddCommGroup.map_of_apply, FreeAddCommGroup.lift_apply_of]
                  apply hratio_unique (VW V₂.unop)
                    (restrictFrame (hVW_le_W V₂.unop) t)
                    (restrictFrame hVW12 s₁)
                  · exact hratioUnit_spec (VW V₂.unop) _ _
                  · intro z
                    have hspec := hratioUnit_spec (VW V₁.unop)
                      (restrictFrame (hVW_le_W V₁.unop) t) s₁ (Opens.inclusion hVW12 z)
                    change s₁.toSection (Opens.inclusion hVW12 z) = _
                    rw [hspec]
                    congr 1
              | neg x ih => simp only [map_neg, ih]
              | add x y ihx ihy => simp only [map_add, ihx, ihy]
  }
  let ψ_sheaf : (presheafToSheaf J AddCommGrpCat).obj (framePresentationPresheaf d Y E) ⟶ ℱ :=
    ((sheafificationAdjunction J AddCommGrpCat).homEquiv (framePresentationPresheaf d Y E) ℱ).symm ψ
  have hψ_fac : toSheafify J (framePresentationPresheaf d Y E) ≫ ψ_sheaf.hom = ψ := by
    have h1 := ((sheafificationAdjunction J AddCommGrpCat).homEquiv_unit (f := ψ_sheaf)).symm
    have h2 := ((sheafificationAdjunction J AddCommGrpCat).homEquiv _ ℱ).apply_symm_apply ψ
    exact h1.trans h2
  have hψ_unit : ∀ w : unitSheaf.obj.obj (op W),
      (ψ_sheaf.hom.app (op W)).hom (((gradedFrameUnitInclusion d Y E).hom.app (op W)).hom w) =
        (unitSheaf.obj.map (homOfLE (hVW_le_V W)).op).hom w := by
    intro w
    let z₀ : (framePresentationPresheaf d Y E).obj (op W) :=
      (Proposed.framePresentationData d Y E).2.1 W w
    have h1 := congrArg (fun τ => (τ.app (op W)).hom z₀) hψ_fac
    simp only [NatTrans.comp_app, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply] at h1
    change (ψ_sheaf.hom.app (op W)).hom
      (((toSheafify J (framePresentationPresheaf d Y E)).app (op W)).hom z₀) = _
    rw [h1]
    change (unitSheaf.obj.map (homOfLE (hVW_le_V W)).op).hom w +
        FreeAddCommGroup.lift
          (fun s' => ratioUnit (VW W) (restrictFrame (hVW_le_W W) t) s')
          (FreeAddCommGroup.map (restrictFrame (hVW_le_V W)) 0) =
      (unitSheaf.obj.map (homOfLE (hVW_le_V W)).op).hom w
    rw [map_zero, map_zero, add_zero]
  have hres_eq :
      (unitSheaf.obj.map (homOfLE (hVW_le_V W)).op).hom u =
        (unitSheaf.obj.map (homOfLE (hVW_le_V W)).op).hom v := by
    rw [← hψ_unit u, ← hψ_unit v]
    exact congrArg (ψ_sheaf.hom.app (op W)).hom huv
  have hback := congrArg (unitSheaf.obj.map (homOfLE hW_le_VWW).op).hom hres_eq
  have hid : (homOfLE (hVW_le_V W)).op ≫ (homOfLE hW_le_VWW).op = 𝟙 (op W) :=
    Subsingleton.elim _ _
  have hmap_id : ∀ w : unitSheaf.obj.obj (op W),
      (unitSheaf.obj.map (homOfLE hW_le_VWW).op).hom
        ((unitSheaf.obj.map (homOfLE (hVW_le_V W)).op).hom w) = w := by
    intro w
    have := congrArg (fun g => (unitSheaf.obj.map g).hom w) hid
    simpa [Functor.map_comp, Functor.map_id, AddCommGrpCat.hom_comp, AddCommGrpCat.hom_id] using this
  rw [hmap_id u, hmap_id v] at hback
  exact hback

end HodgeAtoms

end
