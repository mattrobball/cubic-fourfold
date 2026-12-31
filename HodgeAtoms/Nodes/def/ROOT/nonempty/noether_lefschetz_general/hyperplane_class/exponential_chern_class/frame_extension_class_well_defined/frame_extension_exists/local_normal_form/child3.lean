module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.unit_inclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.degree_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.frame_section
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.short_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.degree_one
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.scale_frame
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import Mathlib.CategoryTheory.Sites.LocallyBijective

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

/-- Under the rank-one fiber hypothesis, every graded frame section at a point has, on a neighborhood with the restricted frame, a local expression as a holomorphic unit plus an integer multiple of the frame section, with the stated degree formula. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child3"]
theorem localNormalForm_local_expression :
    (h_rank_one : ∀ x : Y, Module.finrank ℂ (E x) = 1) →
    ∀ (U : Opens Y) (s : LocalFrame d Y E U),
      ∀ (x : (gradedFrameSheaf d Y E).obj.obj (op U)) (y : U),
        ∃ (W : Opens Y) (h : W ≤ U), y.1 ∈ W ∧
          ∃ (t : LocalFrame d Y E W),
            (∀ z : W, t.toSection z = s.toSection ⟨z, h z.2⟩) ∧
            ∃ (n : ℤ) (u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W)),
              (gradedFrameSheaf d Y E).obj.map (homOfLE h).op x =
                (gradedFrameUnitInclusion d Y E).hom.app (op W) u +
                  n • gradedFrameSection d Y E W t ∧
              (gradedFrameDegreeMap d Y E).hom.app (op W)
                  ((gradedFrameUnitInclusion d Y E).hom.app (op W) u +
                    n • gradedFrameSection d Y E W t) =
                ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
                  (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map
                    (Limits.terminal.from W).op
                      (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y))
                        AddCommGrpCat Limits.terminalIsTerminal).unit.app
                          (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up n)) := by
  intro h_rank_one U s x y
  -- Step 1: Locally lift x to a presheaf section p over some open W ≤ U containing y.1
  have h_lift : ∃ (W : Opens Y) (h : W ≤ U), y.1 ∈ W ∧
      ∃ (p : (framePresentationPresheaf d Y E).obj (op W)),
        (gradedFrameSheaf d Y E).obj.map (homOfLE h).op x =
          (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
            (framePresentationPresheaf d Y E)).app (op W) p := by
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let P := framePresentationPresheaf d Y E
    have hS : Presheaf.imageSieve (toSheafify J P) x ∈ J U :=
      Presheaf.IsLocallySurjective.imageSieve_mem (f := toSheafify J P) x
    obtain ⟨W, f, hf, hyW⟩ := hS y.1 y.2
    obtain ⟨p, hp⟩ := hf
    have h : W ≤ U := leOfHom f
    have hf_eq : f = homOfLE h := Subsingleton.elim _ _
    refine ⟨W, h, hyW, p, ?_⟩
    rw [← hf_eq]
    exact hp.symm
  rcases h_lift with ⟨W, h, hyW, p, hp⟩
  -- Step 2: Restrict the local frame s to W
  let t : LocalFrame d Y E W :=
    LocalFrame.mk (fun z => s.toSection ⟨z.1, h z.2⟩) (by
      let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
      exact (s.isLocalFrameOn.mono h).congr fun _ x hx => by
        have hxW : x ∈ W := hx
        have hxU : x ∈ U := h hxW
        simp only [hxW, hxU, ↓reduceDIte])
  have ht : ∀ z : W, t.toSection z = s.toSection ⟨z, h z.2⟩ := fun _ => rfl
  -- Step 3: Ratio of any two local frames on W is a holomorphic unit on W
  have h_ratio : ∀ (t' : LocalFrame d Y E W),
      ∃ u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W),
        ∀ z : W, t'.toSection z =
          (((Additive.toMul u :
            ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op W))ˣ).val z) •
              t.toSection z) := by
    intro t'
    let c : W → ℂ := fun z =>
      ((trivializationAt ℂ E z.1) ⟨z.1, t'.toSection z⟩).2 /
        ((trivializationAt ℂ E z.1) ⟨z.1, t.toSection z⟩).2
    have h_triv_eq : ∀ (z₀ z : W) (hz : z.1 ∈ (trivializationAt ℂ E z₀.1).baseSet),
        t'.toSection z =
          (((trivializationAt ℂ E z₀.1) ⟨z.1, t'.toSection z⟩).2 /
            ((trivializationAt ℂ E z₀.1) ⟨z.1, t.toSection z⟩).2) • t.toSection z := by
      intro z₀ z hz
      let e₀ := trivializationAt ℂ E z₀.1
      let L : E z.1 ≃ₗ[ℂ] ℂ := e₀.linearEquivAt ℂ z.1 hz
      have hL_apply : ∀ v : E z.1, L v = (e₀ ⟨z.1, v⟩).2 := fun v => by
        simp [L, Trivialization.linearEquivAt_apply]
      have ht_ne : L (t.toSection z) ≠ 0 := by
        intro h0
        exact t.ne_zero z (L.injective (h0.trans (map_zero L).symm))
      apply L.injective
      rw [map_smul, smul_eq_mul, ← hL_apply (t'.toSection z), ← hL_apply (t.toSection z),
        div_mul_cancel₀ _ ht_ne]
    have hc_smul : ∀ z : W, t'.toSection z = c z • t.toSection z := fun z =>
      h_triv_eq z z (mem_baseSet_trivializationAt ℂ E z.1)
    have hc_ne : ∀ z : W, c z ≠ 0 := by
      intro z hz
      have h0 := hc_smul z
      rw [hz, zero_smul] at h0
      exact t'.ne_zero z h0
    have hc_eq_triv : ∀ (z₀ z : W) (hz : z.1 ∈ (trivializationAt ℂ E z₀.1).baseSet),
        c z = ((trivializationAt ℂ E z₀.1) ⟨z.1, t'.toSection z⟩).2 /
          ((trivializationAt ℂ E z₀.1) ⟨z.1, t.toSection z⟩).2 := by
      intro z₀ z hz
      let e₀ := trivializationAt ℂ E z₀.1
      let L : E z.1 ≃ₗ[ℂ] ℂ := e₀.linearEquivAt ℂ z.1 hz
      have hL_apply : ∀ v : E z.1, L v = (e₀ ⟨z.1, v⟩).2 := fun v => by
        simp [L, Trivialization.linearEquivAt_apply]
      have ht_ne : L (t.toSection z) ≠ 0 := by
        intro h0
        exact t.ne_zero z (L.injective (h0.trans (map_zero L).symm))
      have h1 : L (t'.toSection z) = c z * L (t.toSection z) := by
        rw [hc_smul z, map_smul, smul_eq_mul]
      rw [← hL_apply (t'.toSection z), ← hL_apply (t.toSection z), h1, mul_div_cancel_right₀ _ ht_ne]
    have h_sec_mdiff : ∀ (r : LocalFrame d Y E W) (z₀ : W),
        ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω
          (fun z : W => ((trivializationAt ℂ E z₀.1) ⟨z.1, r.toSection z⟩).2) z₀ := by
      classical
      intro r z₀
      let r_ext : ∀ x : Y, E x := fun x => if hx : x ∈ W then r.toSection ⟨x, hx⟩ else 0
      have hr_ext_eq : (fun x : Y => (⟨x, r_ext x⟩ : TotalSpace ℂ E)) =
          Subtype.val.extend (fun w : W => (⟨w.1, r.toSection w⟩ : TotalSpace ℂ E))
            (fun x => (⟨x, 0⟩ : TotalSpace ℂ E)) := by
        funext x
        by_cases hx : x ∈ W
        · have hx' : x = (⟨x, hx⟩ : W).1 := rfl
          conv_rhs => rw [hx']
          rw [Subtype.val_injective.extend_apply]
          simp [r_ext, hx]
        · have hnot : ¬ ∃ w : W, w.1 = x := fun ⟨w, hw⟩ => hx (hw ▸ w.2)
          rw [Function.extend_apply' _ _ _ hnot]
          simp [r_ext, hx]
      have hr_ext_mdiff : ContMDiffAt 𝓘(ℂ, Fin d → ℂ)
          ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, ℂ)) ω
          (fun x : Y => TotalSpace.mk' ℂ x (r_ext x)) z₀.1 := by
        change ContMDiffAt 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, ℂ)) ω
          (fun x : Y => (⟨x, r_ext x⟩ : TotalSpace ℂ E)) z₀.1
        rw [hr_ext_eq]
        exact (r.contMDiff z₀).extend_subtypeVal (fun x => (⟨x, 0⟩ : TotalSpace ℂ E))
      have hr_coord_Y : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω
          (fun x : Y => ((trivializationAt ℂ E z₀.1) ⟨x, r_ext x⟩).2) z₀.1 :=
        (Bundle.contMDiffAt_section_iff (s := r_ext) z₀.1).mp hr_ext_mdiff
      have hcomp : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω
          ((fun x : Y => ((trivializationAt ℂ E z₀.1) ⟨x, r_ext x⟩).2) ∘ Subtype.val) z₀ :=
        hr_coord_Y.comp z₀ (contMDiff_subtypeVal z₀)
      refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
      simp [r_ext, z.2]
    have hc_mdiff : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω c := by
      intro z₀
      have hnum := h_sec_mdiff t' z₀
      have hden := h_sec_mdiff t z₀
      have hden_ne : ((trivializationAt ℂ E z₀.1) ⟨z₀.1, t.toSection z₀⟩).2 ≠ 0 := by
        have hz₀ := mem_baseSet_trivializationAt ℂ E z₀.1
        let L : E z₀.1 ≃ₗ[ℂ] ℂ := (trivializationAt ℂ E z₀.1).linearEquivAt ℂ z₀.1 hz₀
        intro h0
        have hL0 : L (t.toSection z₀) = 0 := by
          simpa [L, Trivialization.linearEquivAt_apply] using h0
        exact t.ne_zero z₀ (L.injective (hL0.trans (map_zero L).symm))
      have hdiv : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω
          (fun z : W => ((trivializationAt ℂ E z₀.1) ⟨z.1, t'.toSection z⟩).2 /
            ((trivializationAt ℂ E z₀.1) ⟨z.1, t.toSection z⟩).2) z₀ :=
        hnum.div₀ hden hden_ne
      have hnhds : {z : W | z.1 ∈ (trivializationAt ℂ E z₀.1).baseSet} ∈ nhds z₀ :=
        ((trivializationAt ℂ E z₀.1).open_baseSet.preimage continuous_subtypeVal).mem_nhds
          (mem_baseSet_trivializationAt ℂ E z₀.1)
      refine hdiv.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun z hz => ?_)
      exact hc_eq_triv z₀ z hz
    have hc_inv_mdiff : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω (fun z => (c z)⁻¹) :=
      hc_mdiff.inv₀ hc_ne
    let f : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op W) := ⟨c, hc_mdiff⟩
    let g : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op W) :=
      ⟨fun z => (c z)⁻¹, hc_inv_mdiff⟩
    let uUnit : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op W))ˣ :=
      ⟨f, g, by ext z; exact mul_inv_cancel₀ (hc_ne z), by ext z; exact inv_mul_cancel₀ (hc_ne z)⟩
    exact ⟨Additive.ofMul uUnit, hc_smul⟩
  -- Step 4: Express the sheafified presheaf section p as unitInclusion u + n • frameSection t
  have h_expr : ∃ (n : ℤ) (u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W)),
      (toSheafify (Opens.grothendieckTopology (TopCat.of Y))
        (framePresentationPresheaf d Y E)).app (op W) p =
        (gradedFrameUnitInclusion d Y E).hom.app (op W) u +
          n • gradedFrameSection d Y E W t := by
    clear hp
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let P := framePresentationPresheaf d Y E
    let G := ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W) ×
      FreeAddCommGroup (LocalFrame d Y E W)
    let mkW : G →+ P.obj (op W) := QuotientAddGroup.mk' _
    let ψ : G →+ (gradedFrameSheaf d Y E).obj.obj (op W) :=
      ((toSheafify J P).app (op W)).hom.comp mkW
    induction p using QuotientAddGroup.induction_on with
    | H a =>
      rcases a with ⟨u₀, F⟩
      have hF : ∃ (n : ℤ) (v : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W)),
          ψ (0, F) =
            (gradedFrameUnitInclusion d Y E).hom.app (op W) v +
              n • gradedFrameSection d Y E W t := by
        induction F using FreeAddCommGroup.induction_on with
        | zero =>
          refine ⟨0, 0, ?_⟩
          change ψ 0 = _
          simp
        | of t' =>
          obtain ⟨v, hv⟩ := h_ratio t'
          refine ⟨1, v, ?_⟩
          rw [one_zsmul]
          exact gradedFrameScale d Y E W t t' v hv
        | neg a ih =>
          obtain ⟨n, v, hna⟩ := ih
          refine ⟨-n, -v, ?_⟩
          have hneg : ((0, -FreeAddCommGroup.of a) : G) = -(0, FreeAddCommGroup.of a) := by
            ext <;> simp
          rw [hneg, map_neg, hna, map_neg, neg_zsmul, neg_add]
        | add a b iha ihb =>
          obtain ⟨na, va, ha⟩ := iha
          obtain ⟨nb, vb, hb⟩ := ihb
          refine ⟨na + nb, va + vb, ?_⟩
          have hadd : ((0, a + b) : G) = (0, a) + (0, b) := by
            ext <;> simp
          rw [hadd, map_add, ha, hb, map_add, add_zsmul]
          abel
      obtain ⟨n, v, hv⟩ := hF
      refine ⟨n, u₀ + v, ?_⟩
      have hsplit : ((u₀, F) : G) = (u₀, 0) + (0, F) := by
        ext <;> simp
      change ψ (u₀, F) = _
      rw [hsplit, map_add, hv, map_add, add_assoc]
      rfl
  rcases h_expr with ⟨n, u, hpu⟩
  refine ⟨W, h, hyW, t, ht, n, u, hp.trans hpu, ?_⟩
  -- Step 5: Compute the degree of unitInclusion u + n • frameSection t
  have h_unit_deg : (gradedFrameDegreeMap d Y E).hom.app (op W)
      ((gradedFrameUnitInclusion d Y E).hom.app (op W) u) = 0 := by
    have hcomp := (gradedFrameShortComplex d Y E).zero
    exact congrArg (fun f => f.hom.app (op W) u) hcomp
  have h_frame_deg := gradedFrameDegreeOne d Y E W t
  rw [map_add, h_unit_deg, zero_add, map_zsmul, h_frame_deg]
  rw [← map_zsmul, ← map_zsmul]
  congr 2
  apply ULift.ext
  simp

end HodgeAtoms

end
