module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.unit_inclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.degree_map
import HodgeConjecture.Lemmas.AlgebraicTopology.Sheaf.OpenSheafification
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian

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

/-- On any open subset `W ≤ U` of an open set carrying a holomorphic local frame `s`, every
holomorphic local frame `t` over `W` differs from the restriction of `s` by a unique holomorphic
unit on `W`. -/
theorem localFrame_ratio_exists (U : Opens Y) (s : LocalFrame d Y E U)
    (W : Opens Y) (hW : W ≤ U) (t : LocalFrame d Y E W) :
    ∃! u : ((CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W),
      ∀ x : W, t.toSection x =
        (((Additive.toMul u :
          ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op W))ˣ).val x) •
          s.toSection ⟨x.1, hW x.2⟩) := by
  let 𝒪 := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y
  let sW : LocalFrame d Y E W :=
    LocalFrame.mk (fun x => s.toSection (Opens.inclusion hW x)) (by
     let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
     exact (s.isLocalFrameOn.mono hW).congr fun _ x hx => by
       have hxW : x ∈ W := hx
       have hxU : x ∈ U := hW hxW
       simp only [hxW, hxU, ↓reduceDIte])
  let c : W → ℂ := fun x =>
    ((trivializationAt ℂ E x.1).linearEquivAt ℂ x.1 (mem_baseSet_trivializationAt ℂ E x.1) (t.toSection x)) /
    ((trivializationAt ℂ E x.1).linearEquivAt ℂ x.1 (mem_baseSet_trivializationAt ℂ E x.1) (sW.toSection x))
  have hs_eval_ne : ∀ x : W,
      (trivializationAt ℂ E x.1).linearEquivAt ℂ x.1 (mem_baseSet_trivializationAt ℂ E x.1) (sW.toSection x) ≠ 0 := by
    intro x h0
    exact sW.ne_zero x (((trivializationAt ℂ E x.1).linearEquivAt ℂ x.1 (mem_baseSet_trivializationAt ℂ E x.1)).map_eq_zero_iff.mp h0)
  have ht_eval_ne : ∀ x : W,
      (trivializationAt ℂ E x.1).linearEquivAt ℂ x.1 (mem_baseSet_trivializationAt ℂ E x.1) (t.toSection x) ≠ 0 := by
    intro x h0
    exact t.ne_zero x (((trivializationAt ℂ E x.1).linearEquivAt ℂ x.1 (mem_baseSet_trivializationAt ℂ E x.1)).map_eq_zero_iff.mp h0)
  have hc_ne : ∀ x : W, c x ≠ 0 := fun x => div_ne_zero (ht_eval_ne x) (hs_eval_ne x)
  have hc_eq : ∀ x : W, t.toSection x = c x • sW.toSection x := by
    intro x
    let ex := (trivializationAt ℂ E x.1).linearEquivAt ℂ x.1 (mem_baseSet_trivializationAt ℂ E x.1)
    apply ex.injective
    rw [map_smul, smul_eq_mul]
    exact (div_mul_cancel₀ _ (hs_eval_ne x)).symm
  have hc_mdiff : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω c := by
    intro x₀
    let triv := trivializationAt ℂ E x₀.1
    have ht_coord : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (fun x : W => (triv ⟨x.1, t.toSection x⟩).2) x₀ :=
      (Bundle.contMDiffAt_totalSpace_iff.mp (t.contMDiff x₀)).2
    have hs_coord : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (fun x : W => (triv ⟨x.1, sW.toSection x⟩).2) x₀ :=
      (Bundle.contMDiffAt_totalSpace_iff.mp (sW.contMDiff x₀)).2
    have hmem : {x : W | x.1 ∈ triv.baseSet} ∈ nhds x₀ :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds
        (triv.open_baseSet.mem_nhds (mem_baseSet_trivializationAt ℂ E x₀.1))
    have hev : c =ᶠ[nhds x₀] (fun x : W => (triv ⟨x.1, t.toSection x⟩).2 / (triv ⟨x.1, sW.toSection x⟩).2) := by
      filter_upwards [hmem] with x hx
      let ex := triv.linearEquivAt ℂ x.1 hx
      have hst : ex (t.toSection x) = c x * ex (sW.toSection x) := by
        rw [hc_eq x, map_smul, smul_eq_mul]
      have hs0 : ex (sW.toSection x) ≠ 0 := by
        intro h0
        exact sW.ne_zero x (ex.map_eq_zero_iff.mp h0)
      have h1 : (triv ⟨x.1, t.toSection x⟩).2 = ex (t.toSection x) := by
        simp [ex, Trivialization.linearEquivAt_apply]
      have h2 : (triv ⟨x.1, sW.toSection x⟩).2 = ex (sW.toSection x) := by
        simp [ex, Trivialization.linearEquivAt_apply]
      rw [h1, h2, hst, mul_div_cancel_right₀ _ hs0]
    have hs0_x₀ : (triv ⟨x₀.1, sW.toSection x₀⟩).2 ≠ 0 := by
      have h2 : (triv ⟨x₀.1, sW.toSection x₀⟩).2 =
          triv.linearEquivAt ℂ x₀.1 (mem_baseSet_trivializationAt ℂ E x₀.1) (sW.toSection x₀) := by
        simp [Trivialization.linearEquivAt_apply]
      rw [h2]
      exact hs_eval_ne x₀
    have hs_inv_coord : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (fun x : W => ((triv ⟨x.1, sW.toSection x⟩).2)⁻¹) x₀ :=
      ((contDiffAt_id.inv hs0_x₀ : ContDiffAt ℂ ω (fun z : ℂ => z⁻¹) _).contMDiffAt).comp x₀ hs_coord
    have hdiv_coord : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (fun x : W => (triv ⟨x.1, t.toSection x⟩).2 / (triv ⟨x.1, sW.toSection x⟩).2) x₀ := by
      convert ht_coord.mul hs_inv_coord using 1
      ext x
      exact div_eq_mul_inv _ _
    exact hdiv_coord.congr_of_eventuallyEq hev
  have hc_inv_mdiff : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun x : W => (c x)⁻¹) :=
    fun x₀ => (show ContDiffAt ℂ ω (fun z : ℂ => z⁻¹) (c x₀) from
      contDiffAt_id.inv (hc_ne x₀)).comp_contMDiffAt (hc_mdiff x₀)
  let val : 𝒪.obj.obj (op W) := TauCeti.holomorphicStructureSheaf.ofContMDiff c hc_mdiff
  let inv : 𝒪.obj.obj (op W) := TauCeti.holomorphicStructureSheaf.ofContMDiff (fun x => (c x)⁻¹) hc_inv_mdiff
  have hmul : val * inv = 1 := by
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    rw [TauCeti.holomorphicStructureSheaf.mul_apply, TauCeti.holomorphicStructureSheaf.one_apply]
    dsimp only [val, inv]
    erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
      TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    exact mul_inv_cancel₀ (hc_ne x)
  let u0 : ((CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj 𝒪).obj.obj (op W) :=
    Additive.ofMul ⟨val, inv, hmul, (mul_comm inv val).trans hmul⟩
  refine ⟨u0, ?_, ?_⟩
  · intro x
    change t.toSection x = (val x) • sW.toSection x
    dsimp only [val]
    erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    exact hc_eq x
  · intro u hu
    apply Additive.toMul.injective
    apply Units.ext
    apply TauCeti.holomorphicStructureSheaf.ext
    intro x
    have h1 : ((Additive.toMul u : (𝒪.obj.obj (op W))ˣ).val x) • sW.toSection x = (val x) • sW.toSection x := by
      rw [← hu x]
      dsimp only [val]
      erw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
      exact hc_eq x
    let ex := (trivializationAt ℂ E x.1).linearEquivAt ℂ x.1 (mem_baseSet_trivializationAt ℂ E x.1)
    have h2 := congrArg ex h1
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
    exact mul_right_cancel₀ (hs_eval_ne x) h2

/-- Over an open subset `U` carrying a holomorphic local frame `s`, the restricted frame
presentation presheaf admits a biproduct splitting into the restricted holomorphic-unit presheaf
and the constant integer presheaf compatible with unit inclusion and degree. -/
theorem localNormalForm_presheaf_splitting (U : Opens Y) (s : LocalFrame d Y E U) :
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let incl : TopCat.of U ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
    let H : Topology.IsOpenEmbedding incl.hom :=
      (show Opens (TopCat.of Y) from U).isOpenEmbedding
    let iU : Opens (↥U) ⥤ Opens (TopCat.of Y) := H.isOpenMap.functor
    let UnitSh := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
    let Zpre : (Opens (TopCat.of Y))ᵒᵖ ⥤ AddCommGrpCat.{0} :=
      (Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ))
    let P := framePresentationPresheaf d Y E
    let uY : UnitSh.obj ⟶ P := {
      app := fun W => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.1 W.unop)
      naturality := fun W₁ W₂ f => by
        ext x
        exact (Proposed.framePresentationUnitNaturality d Y E f x).symm }
    let degY : P ⟶ Zpre := {
      app := fun W => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.2.1 W.unop)
      naturality := fun W₁ W₂ f => by
        ext x
        exact Proposed.framePresentationDegreeNaturality d Y E f x }
    let u_U : iU.op ⋙ UnitSh.obj ⟶ iU.op ⋙ P := Functor.whiskerLeft iU.op uY
    let deg_U : iU.op ⋙ P ⟶ iU.op ⋙ Zpre := Functor.whiskerLeft iU.op degY
    ∃ (s_U : iU.op ⋙ Zpre ⟶ iU.op ⋙ P) (β₁ : iU.op ⋙ P ⟶ iU.op ⋙ UnitSh.obj),
      u_U ≫ β₁ = 𝟙 (iU.op ⋙ UnitSh.obj) ∧
      s_U ≫ β₁ = 0 ∧
      u_U ≫ deg_U = 0 ∧
      s_U ≫ deg_U = 𝟙 (iU.op ⋙ Zpre) ∧
      β₁ ≫ u_U + deg_U ≫ s_U = 𝟙 (iU.op ⋙ P) := by
  intro J incl H iU UnitSh Zpre P uY degY u_U deg_U
  let 𝒪 := TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y
  let restrictFrame : ∀ {W₁ W₂ : Opens Y}, W₂ ≤ W₁ → LocalFrame d Y E W₁ → LocalFrame d Y E W₂ :=
    fun {W₁ W₂} hW r =>
      LocalFrame.mk (fun x => r.toSection (Opens.inclusion hW x)) (by
       let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
       exact (r.isLocalFrameOn.mono hW).congr fun _ x hx => by
         have hx2 : x ∈ W₂ := hx
         have hx1 : x ∈ W₁ := hW hx2
         simp only [hx2, hx1, ↓reduceDIte])
  have hiU_le : ∀ V : Opens (↥U), iU.obj V ≤ U := by
    intro V y hy
    rcases hy with ⟨x, _, rfl⟩
    exact x.2
  let frameRatio : ∀ (W : Opens Y) (hW : W ≤ U) (t : LocalFrame d Y E W), UnitSh.obj.obj (op W) :=
    fun W hW t => Classical.choose (localFrame_ratio_exists d Y E U s W hW t)
  have hframeRatio_spec : ∀ (W : Opens Y) (hW : W ≤ U) (t : LocalFrame d Y E W) (x : W),
      t.toSection x = (((Additive.toMul (frameRatio W hW t) : (𝒪.obj.obj (op W))ˣ).val x) • s.toSection ⟨x.1, hW x.2⟩) :=
    fun W hW t => (Classical.choose_spec (localFrame_ratio_exists d Y E U s W hW t)).1
  have hframeRatio_unique : ∀ (W : Opens Y) (hW : W ≤ U) (t : LocalFrame d Y E W) (u : UnitSh.obj.obj (op W)),
      (∀ x : W, t.toSection x = (((Additive.toMul u : (𝒪.obj.obj (op W))ˣ).val x) • s.toSection ⟨x.1, hW x.2⟩)) →
      u = frameRatio W hW t :=
    fun W hW t u hu => (Classical.choose_spec (localFrame_ratio_exists d Y E U s W hW t)).2 u hu
  have hframeRatio_self : ∀ (W : Opens Y) (hW : W ≤ U),
      frameRatio W hW (restrictFrame hW s) = 0 := by
    intro W hW
    symm
    apply hframeRatio_unique
    intro x
    change s.toSection ⟨x.1, hW x.2⟩ = ((1 : 𝒪.obj.obj (op W)) x) • s.toSection ⟨x.1, hW x.2⟩
    rw [TauCeti.holomorphicStructureSheaf.one_apply, one_smul]
  have hframeRatio_scale : ∀ (W : Opens Y) (hW : W ≤ U) (t r : LocalFrame d Y E W)
      (v : UnitSh.obj.obj (op W)),
      (∀ x : W, t.toSection x = (((Additive.toMul v : (𝒪.obj.obj (op W))ˣ).val x) • r.toSection x)) →
      frameRatio W hW t = v + frameRatio W hW r := by
    intro W hW t r v hv
    symm
    apply hframeRatio_unique
    intro x
    rw [hv x, hframeRatio_spec W hW r x]
    have hmul_val : ((Additive.toMul (v + frameRatio W hW r) : (𝒪.obj.obj (op W))ˣ).val x) =
        ((Additive.toMul v : (𝒪.obj.obj (op W))ˣ).val x) *
        ((Additive.toMul (frameRatio W hW r) : (𝒪.obj.obj (op W))ˣ).val x) := by
      have htm : (Additive.toMul (v + frameRatio W hW r) : (𝒪.obj.obj (op W))ˣ) =
          (Additive.toMul v : (𝒪.obj.obj (op W))ˣ) *
            (Additive.toMul (frameRatio W hW r) : (𝒪.obj.obj (op W))ˣ) :=
        toMul_add (α := (𝒪.obj.obj (op W))ˣ) v (frameRatio W hW r)
      rw [htm, Units.val_mul, TauCeti.holomorphicStructureSheaf.mul_apply]
    rw [hmul_val, mul_smul]
  have hframeRatio_restrict : ∀ {W₁ W₂ : Opens Y} (hW₁ : W₁ ≤ U) (hW₂ : W₂ ≤ U) (h : W₂ ≤ W₁)
      (t : LocalFrame d Y E W₁),
      (UnitSh.obj.map (homOfLE h).op).hom (frameRatio W₁ hW₁ t) =
        frameRatio W₂ hW₂ (restrictFrame h t) := by
    intro W₁ W₂ hW₁ hW₂ h t
    apply hframeRatio_unique
    intro x
    have hunit_map := CategoryTheory.Sheaf.additiveUnitsFunctor_obj_map_apply
      (J := J) (F := 𝒪) (i := (homOfLE h).op) (frameRatio W₁ hW₁ t)
    have heval : ((Additive.toMul ((UnitSh.obj.map (homOfLE h).op).hom (frameRatio W₁ hW₁ t)) :
        (𝒪.obj.obj (op W₂))ˣ).val x) =
      ((Additive.toMul (frameRatio W₁ hW₁ t) : (𝒪.obj.obj (op W₁))ˣ).val (Opens.inclusion h x)) := by
      erw [hunit_map]
      change ((Units.map ((𝒪.obj.map (homOfLE h).op).hom.toMonoidHom)
        (Additive.toMul (frameRatio W₁ hW₁ t))).val x) = _
      rw [Units.coe_map]
      exact TauCeti.holomorphicStructureSheaf.map_apply _ _ x
    rw [heval]
    exact hframeRatio_spec W₁ hW₁ t (Opens.inclusion h x)
  let s_U : iU.op ⋙ Zpre ⟶ iU.op ⋙ P := {
    app := fun V => AddCommGrpCat.ofHom
      { toFun := fun n => n.down • (Proposed.framePresentationData d Y E).2.2.2 (iU.obj V.unop)
          (restrictFrame (hiU_le V.unop) s)
        map_zero' := zero_zsmul _
        map_add' := fun a b => add_zsmul _ a.down b.down }
    naturality := fun V₁ V₂ f => by
      ext n
      change n.down • (Proposed.framePresentationData d Y E).2.2.2 (iU.obj V₂.unop)
          (restrictFrame (hiU_le V₂.unop) s) =
        (P.map (iU.map f.unop).op).hom
          (n.down • (Proposed.framePresentationData d Y E).2.2.2 (iU.obj V₁.unop)
            (restrictFrame (hiU_le V₁.unop) s))
      erw [AddMonoidHom.map_zsmul]
      congr 1
      symm
      let W₁ := iU.obj V₁.unop
      let W₂ := iU.obj V₂.unop
      let h12 : W₂ ≤ W₁ := CategoryTheory.leOfHom (iU.map f.unop)
      dsimp only [P, framePresentationPresheaf, Proposed.framePresentationData]
      rw [AddCommGrpCat.hom_ofHom]
      erw [QuotientAddGroup.lift_mk']
      simp only [AddMonoidHom.comp_apply]
      apply congrArg (QuotientAddGroup.mk' _)
      apply Prod.ext
      · exact map_zero _
      · change FreeAddCommGroup.map (restrictFrame h12) (FreeAddCommGroup.of (restrictFrame (hiU_le V₁.unop) s)) =
          FreeAddCommGroup.of (restrictFrame (hiU_le V₂.unop) s)
        rw [FreeAddCommGroup.map_of_apply] }
  let β₁_hom : ∀ (V : (Opens (↥U))ᵒᵖ),
      (iU.op ⋙ P).obj V →+ (iU.op ⋙ UnitSh.obj).obj V := fun V => by
    let W := iU.obj V.unop
    let hW : W ≤ U := hiU_le V.unop
    let G := UnitSh.obj.obj (op W) × FreeAddCommGroup (LocalFrame d Y E W)
    let R : AddSubgroup G := AddSubgroup.closure
      { z : G |
          ∃ (u : UnitSh.obj.obj (op W)) (r t : LocalFrame d Y E W),
            (∀ x : W, t.toSection x = (((Additive.toMul u : (𝒪.obj.obj (op W))ˣ).val x) • r.toSection x)) ∧
            z = (-u, FreeAddCommGroup.of t - FreeAddCommGroup.of r) }
    let φ : G →+ UnitSh.obj.obj (op W) :=
      { toFun := fun z => z.1 + FreeAddCommGroup.lift (frameRatio W hW) z.2
        map_zero' := by simp
        map_add' := fun a b => by
          rcases a with ⟨a₁, a₂⟩
          rcases b with ⟨b₁, b₂⟩
          change (a₁ + b₁) + FreeAddCommGroup.lift (frameRatio W hW) (a₂ + b₂) =
            (a₁ + FreeAddCommGroup.lift (frameRatio W hW) a₂) +
              (b₁ + FreeAddCommGroup.lift (frameRatio W hW) b₂)
          rw [map_add]
          abel }
    have hker : R ≤ φ.ker := by
      refine (AddSubgroup.closure_le φ.ker).2 ?_
      intro z hz
      rcases hz with ⟨v, r, t, hrt, rfl⟩
      change -v + FreeAddCommGroup.lift (frameRatio W hW) (FreeAddCommGroup.of t - FreeAddCommGroup.of r) = 0
      rw [map_sub, FreeAddCommGroup.lift_apply_of, FreeAddCommGroup.lift_apply_of,
        hframeRatio_scale W hW t r v hrt]
      abel
    exact QuotientAddGroup.lift R φ hker
  let β₁ : iU.op ⋙ P ⟶ iU.op ⋙ UnitSh.obj := {
    app := fun V => AddCommGrpCat.ofHom (β₁_hom V)
    naturality := fun V₁ V₂ f => by
      ext z
      induction z using QuotientAddGroup.induction_on with
      | H a =>
        rcases a with ⟨u, F⟩
        let W₁ := iU.obj V₁.unop
        let W₂ := iU.obj V₂.unop
        let h12 : W₂ ≤ W₁ := CategoryTheory.leOfHom (iU.map f.unop)
        have hf_eq : (iU.map f.unop).op = (homOfLE h12).op := Subsingleton.elim _ _
        let u' : UnitSh.obj.obj (op W₁) := u
        have hβ1 : β₁_hom V₁ (QuotientAddGroup.mk' _ (u', F)) =
            u' + FreeAddCommGroup.lift (frameRatio W₁ (hiU_le V₁.unop)) F :=
          QuotientAddGroup.lift_mk' _ _ _
        have hβ2 : ∀ (v' : UnitSh.obj.obj (op W₂)) (F' : FreeAddCommGroup (LocalFrame d Y E W₂)),
            β₁_hom V₂ (QuotientAddGroup.mk' _ (v', F')) =
              v' + FreeAddCommGroup.lift (frameRatio W₂ (hiU_le V₂.unop)) F' :=
          fun v' F' => QuotientAddGroup.lift_mk' _ _ _
        have hPmap : (P.map (iU.map f.unop).op).hom (QuotientAddGroup.mk' _ (u', F)) =
            QuotientAddGroup.mk' _
              ((UnitSh.obj.map (homOfLE h12).op).hom u',
               FreeAddCommGroup.map (restrictFrame h12) F) := by
          dsimp only [P, framePresentationPresheaf, Proposed.framePresentationData]
          rw [AddCommGrpCat.hom_ofHom]
          erw [QuotientAddGroup.lift_mk']
        change β₁_hom V₂ ((P.map (iU.map f.unop).op).hom (QuotientAddGroup.mk' _ (u', F))) =
          (UnitSh.obj.map (iU.map f.unop).op).hom (β₁_hom V₁ (QuotientAddGroup.mk' _ (u', F)))
        rw [hPmap]
        erw [hβ2, hβ1]
        rw [AddMonoidHom.map_add ((UnitSh.obj.map (iU.map f.unop).op).hom)]
        rw [hf_eq]
        congr 1
        have hlift_eq :
            (FreeAddCommGroup.lift (frameRatio W₂ (hiU_le V₂.unop))).comp
              (FreeAddCommGroup.map (restrictFrame h12)) =
            ((UnitSh.obj.map (homOfLE h12).op).hom).comp
              (FreeAddCommGroup.lift (frameRatio W₁ (hiU_le V₁.unop))) := by
          apply FreeAddCommGroup.lift_ext
          intro t
          simp only [AddMonoidHom.comp_apply, FreeAddCommGroup.map_of_apply,
            FreeAddCommGroup.lift_apply_of]
          exact (hframeRatio_restrict (hiU_le V₁.unop) (hiU_le V₂.unop) h12 t).symm
        exact congrArg (fun g : FreeAddCommGroup (LocalFrame d Y E W₁) →+ _ => g F) hlift_eq }
  refine ⟨s_U, β₁, ?_, ?_, ?_, ?_, ?_⟩
  · ext V u
    change β₁_hom V (QuotientAddGroup.mk' _ (u, 0)) = u
    dsimp only [β₁_hom]
    erw [QuotientAddGroup.lift_mk']
    simp
  · ext V n
    change β₁_hom V (n.down • QuotientAddGroup.mk' _ (0, FreeAddCommGroup.of (restrictFrame (hiU_le V.unop) s))) = 0
    erw [AddMonoidHom.map_zsmul]
    dsimp only [β₁_hom]
    erw [QuotientAddGroup.lift_mk']
    simp [hframeRatio_self]
  · ext V u
    exact Proposed.framePresentationUnitDegreeZero d Y E (iU.obj V.unop) u
  · ext V n
    change (Proposed.framePresentationData d Y E).2.2.1 (iU.obj V.unop)
      (n.down • (Proposed.framePresentationData d Y E).2.2.2 (iU.obj V.unop)
        (restrictFrame (hiU_le V.unop) s)) = n
    rw [AddMonoidHom.map_zsmul]
    have h1 : (Proposed.framePresentationData d Y E).2.2.1 (iU.obj V.unop)
        ((Proposed.framePresentationData d Y E).2.2.2 (iU.obj V.unop)
          (restrictFrame (hiU_le V.unop) s)) = ULift.up (1 : ℤ) := rfl
    rw [h1]
    apply ULift.ext
    simp
  · ext V z
    let W := iU.obj V.unop
    let hW : W ≤ U := hiU_le V.unop
    let G := UnitSh.obj.obj (op W) × FreeAddCommGroup (LocalFrame d Y E W)
    let R : AddSubgroup G := AddSubgroup.closure
      { z : G |
          ∃ (u : UnitSh.obj.obj (op W)) (r t : LocalFrame d Y E W),
            (∀ x : W, t.toSection x = (((Additive.toMul u : (𝒪.obj.obj (op W))ˣ).val x) • r.toSection x)) ∧
            z = (-u, FreeAddCommGroup.of t - FreeAddCommGroup.of r) }
    have hgen : ∀ (t : LocalFrame d Y E W),
        (Proposed.framePresentationData d Y E).2.1 W (frameRatio W hW t) +
          (Proposed.framePresentationData d Y E).2.2.2 W (restrictFrame hW s) =
        (Proposed.framePresentationData d Y E).2.2.2 W t := by
      intro t
      change QuotientAddGroup.mk' R (frameRatio W hW t, 0) +
          QuotientAddGroup.mk' R (0, FreeAddCommGroup.of (restrictFrame hW s)) =
        QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t)
      rw [← (QuotientAddGroup.mk' R).map_add, QuotientAddGroup.mk'_eq_mk']
      have hrel : (-frameRatio W hW t, FreeAddCommGroup.of t - FreeAddCommGroup.of (restrictFrame hW s)) ∈ R :=
        AddSubgroup.subset_closure ⟨frameRatio W hW t, restrictFrame hW s, t, hframeRatio_spec W hW t, rfl⟩
      refine ⟨(-frameRatio W hW t, FreeAddCommGroup.of t - FreeAddCommGroup.of (restrictFrame hW s)), hrel, ?_⟩
      apply Prod.ext
      · change (frameRatio W hW t + 0) + -frameRatio W hW t = 0
        rw [add_zero, add_neg_cancel]
      · change 0 + FreeAddCommGroup.of (restrictFrame hW s) +
            (FreeAddCommGroup.of t - FreeAddCommGroup.of (restrictFrame hW s)) =
          FreeAddCommGroup.of t
        abel
    let lhsHom : P.obj (op W) →+ P.obj (op W) := ((β₁ ≫ u_U + deg_U ≫ s_U).app V).hom
    have hadd : ∀ a b : G ⧸ R, lhsHom (a + b) = lhsHom a + lhsHom b := lhsHom.map_add
    have hneg : ∀ a : G ⧸ R, lhsHom (-a) = -lhsHom a := lhsHom.map_neg
    have hmk_zero : ∀ (u : UnitSh.obj.obj (op W)),
        lhsHom (QuotientAddGroup.mk' R (u, 0)) = QuotientAddGroup.mk' R (u, 0) := by
      intro u
      change (Proposed.framePresentationData d Y E).2.1 W (β₁_hom V (QuotientAddGroup.mk' R (u, 0))) +
        ((Proposed.framePresentationData d Y E).2.2.1 W (QuotientAddGroup.mk' R (u, 0))).down •
          (Proposed.framePresentationData d Y E).2.2.2 W (restrictFrame hW s) =
        QuotientAddGroup.mk' R (u, 0)
      have hβ : β₁_hom V (QuotientAddGroup.mk' R (u, 0)) = u := by
        dsimp only [β₁_hom]; erw [QuotientAddGroup.lift_mk']; simp
      have hdeg0 : (Proposed.framePresentationData d Y E).2.2.1 W (QuotientAddGroup.mk' R (u, 0)) = 0 :=
        Proposed.framePresentationUnitDegreeZero d Y E W u
      rw [hβ, hdeg0]
      change QuotientAddGroup.mk' R (u, 0) + (0 : ℤ) • _ = QuotientAddGroup.mk' R (u, 0)
      erw [zero_zsmul, add_zero]
    have hmk_of : ∀ (t : LocalFrame d Y E W),
        lhsHom (QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t)) =
          QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t) := by
      intro t
      change (Proposed.framePresentationData d Y E).2.1 W (β₁_hom V (QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t))) +
        ((Proposed.framePresentationData d Y E).2.2.1 W (QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t))).down •
          (Proposed.framePresentationData d Y E).2.2.2 W (restrictFrame hW s) =
        QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t)
      have hβ : β₁_hom V (QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t)) = frameRatio W hW t := by
        dsimp only [β₁_hom]; erw [QuotientAddGroup.lift_mk']; simp; rfl
      have hdeg1 : (Proposed.framePresentationData d Y E).2.2.1 W (QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t)) =
          ULift.up (1 : ℤ) := rfl
      rw [hβ, hdeg1, one_zsmul]
      exact hgen t
    have hmk : ∀ (u : UnitSh.obj.obj (op W)) (F : FreeAddCommGroup (LocalFrame d Y E W)),
        lhsHom (QuotientAddGroup.mk' R (u, F)) = QuotientAddGroup.mk' R (u, F) := by
      intro u F
      induction F using FreeAddCommGroup.induction_on generalizing u with
      | zero => exact hmk_zero u
      | of t =>
        have hsplit : QuotientAddGroup.mk' R (u, FreeAddCommGroup.of t) =
            QuotientAddGroup.mk' R (u, 0) + QuotientAddGroup.mk' R (0, FreeAddCommGroup.of t) := by
          rw [← (QuotientAddGroup.mk' R).map_add]
          exact congrArg (QuotientAddGroup.mk' R) (Prod.ext (add_zero u).symm (zero_add _).symm)
        rw [hsplit, hadd, hmk_zero u, hmk_of t]
        rfl
      | neg x ih =>
        have hsplit : QuotientAddGroup.mk' R (u, -FreeAddCommGroup.of x) =
            -QuotientAddGroup.mk' R (-u, FreeAddCommGroup.of x) := by
          rw [← map_neg]
          exact congrArg (QuotientAddGroup.mk' R) (Prod.ext (neg_neg u).symm rfl)
        rw [hsplit, hneg, ih (-u)]
        rfl
      | add x y ihx ihy =>
        have hsplit : QuotientAddGroup.mk' R (u, x + y) =
            QuotientAddGroup.mk' R (u, x) + QuotientAddGroup.mk' R (0, y) := by
          rw [← (QuotientAddGroup.mk' R).map_add]
          exact congrArg (QuotientAddGroup.mk' R) (Prod.ext (add_zero u).symm rfl)
        rw [hsplit, hadd, ihx u, ihy 0]
        rfl
    induction z using QuotientAddGroup.induction_on with
    | H a =>
      rcases a with ⟨u, F⟩
      exact hmk u F

/-- Under the rank-one fiber hypothesis, each open set with a local frame admits a sheaf isomorphism from the product of the holomorphic-unit and integer sheaves to the graded frame sheaf, carrying unit inclusion and degree projection to their canonical maps. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child1"]
theorem localNormalForm_existence :
    (h_rank_one : ∀ x : Y, Module.finrank ℂ (E x) = 1) →
    ∀ (U : Opens Y) (s : LocalFrame d Y E U),
      let unitOnU := U.sheafRestrict.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y))
      let integerOnU := U.sheafRestrict.obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
          (AddCommGrpCat.of (ULift.{0} ℤ)))
      let frameOnU := U.sheafRestrict.obj (gradedFrameSheaf d Y E)
      ∃ e : unitOnU ⨯ integerOnU ≅ frameOnU,
        (Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU)) ≫ e.hom =
          U.sheafRestrict.map (gradedFrameUnitInclusion d Y E) ∧
        e.hom ≫ U.sheafRestrict.map (gradedFrameDegreeMap d Y E) = Limits.prod.snd := by
  intro _h_rank_one U s
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let JU := Opens.grothendieckTopology (↥U)
  let incl : TopCat.of U ⟶ TopCat.of Y := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩
  let H : Topology.IsOpenEmbedding incl.hom :=
    (show Opens (TopCat.of Y) from U).isOpenEmbedding
  let iU : Opens (↥U) ⥤ Opens (TopCat.of Y) := H.isOpenMap.functor
  let UnitSh := (CategoryTheory.Sheaf.additiveUnitsFunctor J).obj
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)
  let A := AddCommGrpCat.of (ULift.{0} ℤ)
  let Zpre : (Opens (TopCat.of Y))ᵒᵖ ⥤ AddCommGrpCat.{0} := (Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj A
  let IntSh := (constantSheaf J AddCommGrpCat).obj A
  let P := framePresentationPresheaf d Y E
  let FrameSh := gradedFrameSheaf d Y E
  let unitOnU := U.sheafRestrict.obj UnitSh
  let integerOnU := U.sheafRestrict.obj IntSh
  let frameOnU := U.sheafRestrict.obj FrameSh
  let uY : UnitSh.obj ⟶ P := {
    app := fun W => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.1 W.unop)
    naturality := fun W₁ W₂ f => by
      ext x
      exact (Proposed.framePresentationUnitNaturality d Y E f x).symm }
  let degY : P ⟶ Zpre := {
    app := fun W => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.2.1 W.unop)
    naturality := fun W₁ W₂ f => by
      ext x
      exact Proposed.framePresentationDegreeNaturality d Y E f x }
  let u_U : unitOnU.obj ⟶ iU.op ⋙ P := Functor.whiskerLeft iU.op uY
  let deg_U : iU.op ⋙ P ⟶ iU.op ⋙ Zpre := Functor.whiskerLeft iU.op degY
  obtain ⟨s_U, β₁_raw, hu_β₁_raw, hs_β₁_raw, hu_deg_raw, hs_deg_raw, hdecomp_raw⟩ :=
    localNormalForm_presheaf_splitting d Y E U s
  let β₁ : iU.op ⋙ P ⟶ unitOnU.obj := β₁_raw
  have hu_β₁ : u_U ≫ β₁ = 𝟙 unitOnU.obj := hu_β₁_raw
  have hs_β₁ : s_U ≫ β₁ = 0 := hs_β₁_raw
  have hu_deg : u_U ≫ deg_U = 0 := hu_deg_raw
  have hs_deg : s_U ≫ deg_U = 𝟙 (iU.op ⋙ Zpre) := hs_deg_raw
  have hdecomp : β₁ ≫ u_U + deg_U ≫ s_U = 𝟙 (iU.op ⋙ P) := hdecomp_raw
  let qZ : (presheafToSheaf JU AddCommGrpCat).obj (iU.op ⋙ Zpre) ≅ integerOnU :=
    TopCat.Sheaf.openRestrictionSheafificationIso (TopCat.of Y) U Zpre
  let qP : (presheafToSheaf JU AddCommGrpCat).obj (iU.op ⋙ P) ≅ frameOnU :=
    TopCat.Sheaf.openRestrictionSheafificationIso (TopCat.of Y) U P
  let liftβ₁ : (presheafToSheaf JU AddCommGrpCat).obj (iU.op ⋙ P) ⟶ unitOnU :=
    ⟨sheafifyLift JU β₁ unitOnU.property⟩
  let f₁ : unitOnU ⟶ frameOnU := U.sheafRestrict.map (gradedFrameUnitInclusion d Y E)
  let f₂ : integerOnU ⟶ frameOnU := qZ.inv ≫ (presheafToSheaf JU AddCommGrpCat).map s_U ≫ qP.hom
  let g₁ : frameOnU ⟶ unitOnU := qP.inv ≫ liftβ₁
  let g₂ : frameOnU ⟶ integerOnU := U.sheafRestrict.map (gradedFrameDegreeMap d Y E)
  have hf₁_hom : f₁.hom = u_U ≫ toSheafify JU (iU.op ⋙ P) ≫ qP.hom.hom := by
    have hqP : toSheafify JU (iU.op ⋙ P) ≫ qP.hom.hom = Functor.whiskerLeft iU.op (toSheafify J P) :=
      TopCat.Sheaf.toSheafify_openRestrictionSheafificationIso (TopCat.of Y) U P
    rw [hqP]
    ext V : 2
    rfl
  have hqP_g₂ : qP.hom ≫ g₂ = (presheafToSheaf JU AddCommGrpCat).map deg_U ≫ qZ.hom := by
    apply CategoryTheory.Sheaf.hom_ext_iff.mpr
    apply sheafify_hom_ext JU _ _ integerOnU.property
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      ← Category.assoc, ← Category.assoc]
    have hqP : toSheafify JU (iU.op ⋙ P) ≫ qP.hom.hom = Functor.whiskerLeft iU.op (toSheafify J P) :=
      TopCat.Sheaf.toSheafify_openRestrictionSheafificationIso (TopCat.of Y) U P
    have hqZ : toSheafify JU (iU.op ⋙ Zpre) ≫ qZ.hom.hom = Functor.whiskerLeft iU.op (toSheafify J Zpre) :=
      TopCat.Sheaf.toSheafify_openRestrictionSheafificationIso (TopCat.of Y) U Zpre
    rw [hqP]
    have hnat_deg : toSheafify JU (iU.op ⋙ P) ≫ ((presheafToSheaf JU AddCommGrpCat).map deg_U).hom =
        deg_U ≫ toSheafify JU (iU.op ⋙ Zpre) := (toSheafify_naturality JU deg_U).symm
    rw [hnat_deg, Category.assoc, hqZ]
    ext V : 2
    let εY : P ⟶ Zpre := {
      app := fun W => AddCommGrpCat.ofHom ((Proposed.framePresentationData d Y E).2.2.1 W.unop)
      naturality := fun W₁ W₂ f => by
        ext x
        exact Proposed.framePresentationDegreeNaturality d Y E f x }
    have hnatY := congrArg (fun τ => τ.app (op (iU.obj V.unop))) (toSheafify_naturality J εY)
    exact hnatY.symm
  have hliftβ₁ : toSheafify JU (iU.op ⋙ P) ≫ liftβ₁.hom = β₁ :=
    toSheafify_sheafifyLift JU β₁ unitOnU.property
  have hf₁_g₁ : f₁ ≫ g₁ = 𝟙 unitOnU := by
    apply CategoryTheory.Sheaf.hom_ext_iff.mpr
    rw [ObjectProperty.FullSubcategory.comp_hom, hf₁_hom]
    simp only [g₁, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have hinv : qP.hom.hom ≫ qP.inv.hom = 𝟙 _ := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, qP.hom_inv_id]
      rfl
    rw [← Category.assoc qP.hom.hom qP.inv.hom, hinv, Category.id_comp, hliftβ₁, hu_β₁]
    rfl
  have hf₂_g₁ : f₂ ≫ g₁ = 0 := by
    have hmid : (presheafToSheaf JU AddCommGrpCat).map s_U ≫ liftβ₁ = 0 := by
      apply CategoryTheory.Sheaf.hom_ext_iff.mpr
      apply sheafify_hom_ext JU _ _ unitOnU.property
      rw [ObjectProperty.FullSubcategory.comp_hom, ← Category.assoc,
        ← toSheafify_naturality JU s_U, Category.assoc, hliftβ₁, hs_β₁]
      change (0 : iU.op ⋙ Zpre ⟶ unitOnU.obj) =
        toSheafify JU (iU.op ⋙ Zpre) ≫ (0 : ((presheafToSheaf JU AddCommGrpCat).obj (iU.op ⋙ Zpre)).obj ⟶ unitOnU.obj)
      rw [Limits.comp_zero]
    calc
      f₂ ≫ g₁ = qZ.inv ≫ ((presheafToSheaf JU AddCommGrpCat).map s_U ≫
          (qP.hom ≫ qP.inv) ≫ liftβ₁) := by
        simp only [f₂, g₁, Category.assoc]
      _ = qZ.inv ≫ ((presheafToSheaf JU AddCommGrpCat).map s_U ≫ liftβ₁) := by
        rw [qP.hom_inv_id, Category.id_comp]
      _ = 0 := by rw [hmid, Limits.comp_zero]
  have hf₁_g₂ : f₁ ≫ g₂ = 0 := by
    apply CategoryTheory.Sheaf.hom_ext_iff.mpr
    rw [ObjectProperty.FullSubcategory.comp_hom, hf₁_hom, Category.assoc u_U,
      Category.assoc (toSheafify JU (iU.op ⋙ P))]
    have hqP_g₂_hom : qP.hom.hom ≫ g₂.hom = ((presheafToSheaf JU AddCommGrpCat).map deg_U).hom ≫ qZ.hom.hom := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, hqP_g₂]
      rfl
    rw [hqP_g₂_hom, ← Category.assoc (toSheafify JU (iU.op ⋙ P)),
      ← toSheafify_naturality JU deg_U, Category.assoc deg_U,
      ← Category.assoc u_U deg_U, hu_deg, Limits.zero_comp]
    rfl
  have hf₂_g₂ : f₂ ≫ g₂ = 𝟙 integerOnU := by
    calc
      f₂ ≫ g₂ = qZ.inv ≫ (presheafToSheaf JU AddCommGrpCat).map s_U ≫ (qP.hom ≫ g₂) := by
        simp only [f₂, Category.assoc]
      _ = qZ.inv ≫ ((presheafToSheaf JU AddCommGrpCat).map s_U ≫
          (presheafToSheaf JU AddCommGrpCat).map deg_U) ≫ qZ.hom := by
        rw [hqP_g₂]; simp only [Category.assoc]
      _ = qZ.inv ≫ (presheafToSheaf JU AddCommGrpCat).map (s_U ≫ deg_U) ≫ qZ.hom := by
        rw [← CategoryTheory.Functor.map_comp]
      _ = 𝟙 integerOnU := by
        rw [hs_deg, CategoryTheory.Functor.map_id, Category.id_comp, qZ.inv_hom_id]
  have hg_f : g₁ ≫ f₁ + g₂ ≫ f₂ = 𝟙 frameOnU := by
    rw [← Iso.cancel_iso_hom_left qP, Preadditive.comp_add, Category.comp_id]
    apply CategoryTheory.Sheaf.hom_ext_iff.mpr
    apply sheafify_hom_ext JU _ _ frameOnU.property
    have h1 : qP.hom ≫ g₁ ≫ f₁ = liftβ₁ ≫ f₁ := by
      rw [← Category.assoc, show qP.hom ≫ g₁ = liftβ₁ by
        rw [← Category.assoc, qP.hom_inv_id, Category.id_comp]]
    have h2 : qP.hom ≫ g₂ ≫ f₂ = (presheafToSheaf JU AddCommGrpCat).map deg_U ≫
        (presheafToSheaf JU AddCommGrpCat).map s_U ≫ qP.hom := by
      rw [← Category.assoc, hqP_g₂]
      change ((presheafToSheaf JU AddCommGrpCat).map deg_U ≫ qZ.hom) ≫
          qZ.inv ≫ (presheafToSheaf JU AddCommGrpCat).map s_U ≫ qP.hom = _
      rw [Category.assoc, Iso.hom_inv_id_assoc]
    rw [h1, h2]
    change toSheafify JU (iU.op ⋙ P) ≫
        (liftβ₁.hom ≫ f₁.hom +
          ((presheafToSheaf JU AddCommGrpCat).map deg_U).hom ≫
            ((presheafToSheaf JU AddCommGrpCat).map s_U).hom ≫ qP.hom.hom) =
      toSheafify JU (iU.op ⋙ P) ≫ qP.hom.hom
    rw [Preadditive.comp_add,
      ← Category.assoc (toSheafify JU (iU.op ⋙ P)) liftβ₁.hom, hliftβ₁, hf₁_hom,
      ← Category.assoc (toSheafify JU (iU.op ⋙ P)) ((presheafToSheaf JU AddCommGrpCat).map deg_U).hom,
      ← toSheafify_naturality JU deg_U,
      Category.assoc deg_U,
      ← Category.assoc (toSheafify JU (iU.op ⋙ Zpre)) ((presheafToSheaf JU AddCommGrpCat).map s_U).hom,
      ← toSheafify_naturality JU s_U,
      Category.assoc s_U, ← Category.assoc deg_U s_U,
      ← Category.assoc β₁ u_U, ← Preadditive.add_comp,
      hdecomp, Category.id_comp]
  let e : unitOnU ⨯ integerOnU ≅ frameOnU := {
    hom := Limits.prod.fst ≫ f₁ + Limits.prod.snd ≫ f₂
    inv := Limits.prod.lift g₁ g₂
    hom_inv_id := by
      apply Limits.prod.hom_ext
      · rw [Category.assoc, Limits.prod.lift_fst, Preadditive.add_comp,
          Category.assoc, hf₁_g₁, Category.comp_id,
          Category.assoc, hf₂_g₁, Limits.comp_zero, add_zero, Category.id_comp]
      · rw [Category.assoc, Limits.prod.lift_snd, Preadditive.add_comp,
          Category.assoc, hf₁_g₂, Limits.comp_zero, zero_add,
          Category.assoc, hf₂_g₂, Category.comp_id, Category.id_comp]
    inv_hom_id := by
      rw [Preadditive.comp_add, ← Category.assoc, Limits.prod.lift_fst,
        ← Category.assoc, Limits.prod.lift_snd, hg_f] }
  refine ⟨e, ?_, ?_⟩
  · change Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU) ≫
        (Limits.prod.fst ≫ f₁ + Limits.prod.snd ≫ f₂) = f₁
    rw [Preadditive.comp_add, ← Category.assoc, Limits.prod.lift_fst, Category.id_comp,
      ← Category.assoc, Limits.prod.lift_snd, Limits.zero_comp, add_zero]
  · change (Limits.prod.fst ≫ f₁ + Limits.prod.snd ≫ f₂) ≫ g₂ = Limits.prod.snd
    rw [Preadditive.add_comp, Category.assoc, hf₁_g₂, Limits.comp_zero, zero_add,
      Category.assoc, hf₂_g₂, Category.comp_id]

end HodgeAtoms

end
