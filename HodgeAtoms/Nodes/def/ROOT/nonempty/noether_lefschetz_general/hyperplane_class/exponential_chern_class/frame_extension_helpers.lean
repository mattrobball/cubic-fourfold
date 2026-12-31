module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension
import Mathlib.Topology.Sheaves.Sheafify
import Mathlib.Topology.Sheaves.Sheafify
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.short_exact
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.degree_one
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.restrict_frame
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.scale_frame

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [manifold : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

local notation "𝒪" => TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y

section LineBundle

variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists"]
theorem frameExtension_exists : Nonempty (FrameExtension d Y E) := by
  refine ⟨{
    extension :=
      { obj := gradedFrameSheaf d Y E
        f := gradedFrameUnitInclusion d Y E
        g := gradedFrameDegreeMap d Y E
        zero := (gradedFrameShortComplex d Y E).zero
        conflation := (TauCeti.ExactStructure.abelian_conflation _).mpr
          (gradedFrameShortExact d Y E) }
    frameSection := gradedFrameSection d Y E
    degree_one := gradedFrameDegreeOne d Y E
    restrict_frame := gradedFrameRestrict d Y E
    scale_frame := gradedFrameScale d Y E
    manifold := inferInstance
    vectorBundle := inferInstance
    holomorphicVectorBundle := inferInstance
  }⟩

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extensions_unique.isomorphism"]
theorem frameExtensions_unique_isomorphism :
    ∀ F F' : FrameExtension d Y E,
      ∃! e : F.X ≅ F'.X,
        F.f ≫ e.hom = F'.f ∧
          e.hom ≫ F'.g = F.g ∧
            ∀ (U : Opens Y) (s : LocalFrame d Y E U),
              e.hom.hom.app (op U) (F.frameSection U s) = F'.frameSection U s := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let A := AddCommGrpCat.of (ULift.{0} ℤ)
  let Zpre := (Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj A
  let Z : Sheaf J AddCommGrpCat.{0} := (constantSheaf J AddCommGrpCat).obj A
  let U_sh : Sheaf J AddCommGrpCat.{0} := (Sheaf.additiveUnitsFunctor J).obj (𝒪)
  let const1 : ∀ W : Opens Y, Z.obj.obj (op W) := fun W =>
    Z.obj.map (Limits.terminal.from W).op
      (((constantSheafAdj J AddCommGrpCat Limits.terminalIsTerminal).unit.app A) (ULift.up 1))
  -- Helper: const1 W equals (toSheafify J Zpre).app (op W) (ULift.up 1)
  have hconst_eq : ∀ (W : Opens Y) (n : ℤ),
      n • const1 W = (toSheafify J Zpre).app (op W) (ULift.up n) := by
    intro W n
    have h1 : const1 W = (toSheafify J Zpre).app (op W) (ULift.up 1) := by
      dsimp only [const1, Z, constantSheafAdj, constantSheaf]
      rw [Adjunction.comp_unit_app]
      simp only [constantPresheafAdj_unit_app, sheafificationAdjunction_unit_app]
      have hnat := NatTrans.naturality_apply (toSheafify J Zpre)
        (Limits.terminal.from W).op (ULift.up (1 : ℤ))
      exact hnat.symm
    rw [h1, ← map_zsmul]
    congr 1
    apply ULift.ext
    change n • (1 : ℤ) = n
    exact zsmul_one n
  -- Helper: on a nonempty open W, n₁ • const1 W = n₂ • const1 W implies n₁ = n₂
  have hconst_inj : ∀ (W : Opens Y) (x : Y), x ∈ W → ∀ n₁ n₂ : ℤ,
      n₁ • const1 W = n₂ • const1 W → n₁ = n₂ := by
    intro W x hx n₁ n₂ h
    rw [hconst_eq W n₁, hconst_eq W n₂] at h
    have hf := congrArg ((exponentialSequence d Y).f.hom.app (op W)) h
    rw [exponentialSequence_f_on_constant d Y W (ULift.up n₁),
      exponentialSequence_f_on_constant d Y W (ULift.up n₂)] at hf
    have hpt := congrArg (fun g : (𝒪).obj.obj (op W) => g ⟨x, hx⟩) hf
    simp only [TauCeti.holomorphicStructureSheaf.algebraMap_apply] at hpt
    exact Int.cast_injective hpt
  -- Helper: restrict a LocalFrame to a smaller open
  let restrictFrame : ∀ {U V : Opens Y} (_ : V ≤ U), LocalFrame d Y E U → LocalFrame d Y E V :=
    fun {U V} h s =>
      LocalFrame.mk (fun x => s.toSection (Opens.inclusion h x)) (by
        let _ : ∀ x, AddCommGroup (E x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
        exact (s.isLocalFrameOn.mono h).congr fun _ x hx => by
          have hxV : x ∈ V := hx
          have hxU : x ∈ U := h hxV
          simp only [hxV, hxU, ↓reduceDIte])
  -- Helper: left-exactness of F.f and F.g on sections over any open W
  have hf_inj_ker : ∀ (F : FrameExtension d Y E) (W : Opens Y),
      Function.Injective (F.f.hom.app (op W)) ∧
        ∀ b : F.X.obj.obj (op W), F.g.hom.app (op W) b = 0 →
          ∃ u, F.f.hom.app (op W) u = b := by
    intro F W
    let G : Sheaf J AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
      sheafToPresheaf J AddCommGrpCat ⋙ (evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat).obj (op W)
    have hlim : Limits.IsLimit (G.mapCone (Limits.KernelFork.ofι F.f F.zero)) :=
      Limits.isLimitOfPreserves G F.shortExact.fIsKernel
    let mkCone : ∀ (k : AddCommGrpCat.of ℤ ⟶ F.X.obj.obj (op W)),
        k ≫ F.g.hom.app (op W) = 0 →
        Limits.Cone (Limits.parallelPair F.g 0 ⋙ G) := fun k hkg =>
      Limits.Cone.mk (AddCommGrpCat.of ℤ)
        { app := fun j => match j with
            | Limits.WalkingParallelPair.zero => k
            | Limits.WalkingParallelPair.one => 0
          naturality := fun i j f => by
            cases f with
            | left => simpa [G] using hkg.symm
            | right => simp [G]
            | id => cases i <;> simp }
    constructor
    · intro u₁ u₂ hu
      let k₁ : AddCommGrpCat.of ℤ ⟶ U_sh.obj.obj (op W) := AddCommGrpCat.ofHom (zmultiplesHom _ u₁)
      let k₂ : AddCommGrpCat.of ℤ ⟶ U_sh.obj.obj (op W) := AddCommGrpCat.ofHom (zmultiplesHom _ u₂)
      have heq : k₁ ≫ F.f.hom.app (op W) = k₂ ≫ F.f.hom.app (op W) := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext_int
        change F.f.hom.app (op W) ((1 : ℤ) • u₁) = F.f.hom.app (op W) ((1 : ℤ) • u₂)
        rw [one_zsmul, one_zsmul]
        exact hu
      have hfg : F.f.hom.app (op W) ≫ F.g.hom.app (op W) = 0 :=
        congrArg (fun τ => τ.hom.app (op W)) F.zero
      have hk1g : (k₁ ≫ F.f.hom.app (op W)) ≫ F.g.hom.app (op W) = 0 := by
        rw [Category.assoc, hfg, Limits.comp_zero]
      let c := mkCone (k₁ ≫ F.f.hom.app (op W)) hk1g
      have h1 : k₁ = hlim.lift c := by
        apply hlim.uniq c k₁
        intro j
        cases j
        · rfl
        · simp [c, mkCone, G, Limits.KernelFork.ofι, hfg]
      have h2 : k₂ = hlim.lift c := by
        apply hlim.uniq c k₂
        intro j
        cases j
        · exact heq.symm
        · simp [c, mkCone, G, Limits.KernelFork.ofι, hfg]
      have hk12 : k₁ = k₂ := h1.trans h2.symm
      have hval := congrArg (fun m => m.hom (1 : ℤ)) hk12
      change (1 : ℤ) • u₁ = (1 : ℤ) • u₂ at hval
      rwa [one_zsmul, one_zsmul] at hval
    · intro b hb
      let k : AddCommGrpCat.of ℤ ⟶ F.X.obj.obj (op W) := AddCommGrpCat.ofHom (zmultiplesHom _ b)
      have hkg : k ≫ F.g.hom.app (op W) = 0 := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext_int
        change F.g.hom.app (op W) ((1 : ℤ) • b) = 0
        rw [one_zsmul]
        exact hb
      let c := mkCone k hkg
      let l := hlim.lift c
      refine ⟨l.hom 1, ?_⟩
      have hl : l ≫ F.f.hom.app (op W) = k := hlim.fac c Limits.WalkingParallelPair.zero
      have hval := congrArg (fun m => m.hom (1 : ℤ)) hl
      change F.f.hom.app (op W) (l.hom 1) = (1 : ℤ) • b at hval
      rwa [one_zsmul] at hval
  -- Step 1: local frame exists near every point
  have hexFrame : ∀ (U : Opens Y) (x : U),
      ∃ (V : Opens Y) (hVU : V ≤ U), x.1 ∈ V ∧ Nonempty (LocalFrame d Y E V) := by
    intro U x
    let e := trivializationAt ℂ E x.1
    let V : Opens Y := U ⊓ ⟨e.baseSet, e.open_baseSet⟩
    have hVU : V ≤ U := inf_le_left
    have hxV : x.1 ∈ V := ⟨x.2, mem_baseSet_trivializationAt ℂ E x.1⟩
    refine ⟨V, hVU, hxV, ⟨LocalFrame.mk (fun y => (e.linearEquivAt ℂ y.1 y.2.2).symm (1 : ℂ)) (
      LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (fun y : V => (e.linearEquivAt ℂ y.1 y.2.2).symm (1 : ℂ)) ?_ ?_)⟩⟩
    · intro y
      exact (map_ne_zero_iff (e.linearEquivAt ℂ y.1 y.2.2).symm
        (e.linearEquivAt ℂ y.1 y.2.2).symm.injective).mpr one_ne_zero
    · rw [e.contMDiff_iff (fun y : V => e.mem_source.mpr y.2.2)]
      constructor
      · exact contMDiff_subtypeVal
      · have hconst_fn :
            (fun y : V => (e ⟨y.1, (e.linearEquivAt ℂ y.1 y.2.2).symm (1 : ℂ)⟩).2) =
              fun _ => (1 : ℂ) := by
          funext y
          rw [← e.linearEquivAt_apply (R := ℂ) y.1 y.2.2]
          exact (e.linearEquivAt ℂ y.1 y.2.2).apply_symm_apply (1 : ℂ)
        rw [hconst_fn]
        exact contMDiff_const
  -- Step 2: ratio of two local frames on V is a holomorphic unit
  have hratio : ∀ (V : Opens Y) (s t : LocalFrame d Y E V),
      ∃ u : U_sh.obj.obj (op V),
        ∀ x : V, t.toSection x = (((Additive.toMul (u : Additive ((𝒪).obj.obj (op V))ˣ) :
          ((𝒪).obj.obj (op V))ˣ) : (𝒪).obj.obj (op V)) x) • s.toSection x := by
    intro V s t
    let f : V → ℂ := fun y =>
      ((trivializationAt ℂ E y.1) ⟨y.1, t.toSection y⟩).2 / ((trivializationAt ℂ E y.1) ⟨y.1, s.toSection y⟩).2
    have hcoord_ne : ∀ (e : Trivialization ℂ (TotalSpace.proj : TotalSpace ℂ E → Y))
        [e.IsLinear ℂ] (y : V) (hy : y.1 ∈ e.baseSet) (r : LocalFrame d Y E V),
        (e ⟨y.1, r.toSection y⟩).2 ≠ 0 := by
      intro e _ y hy r h0
      let hlin := e.linearEquivAt ℂ y.1 hy
      have hker : hlin (r.toSection y) = 0 := h0
      exact r.ne_zero y ((map_eq_zero_iff hlin hlin.injective).mp hker)
    have hscale : ∀ y : V, t.toSection y = f y • s.toSection y := by
      intro y
      let e := trivializationAt ℂ E y.1
      have hy : y.1 ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E y.1
      let L := e.linearEquivAt ℂ y.1 hy
      apply L.injective
      rw [map_smul]
      change (e ⟨y.1, t.toSection y⟩).2 = f y * (e ⟨y.1, s.toSection y⟩).2
      exact (div_mul_cancel₀ _ (hcoord_ne e y hy s)).symm
    have hf_ne : ∀ y : V, f y ≠ 0 := by
      intro y
      let e := trivializationAt ℂ E y.1
      have hy : y.1 ∈ e.baseSet := mem_baseSet_trivializationAt ℂ E y.1
      exact div_ne_zero (hcoord_ne e y hy t) (hcoord_ne e y hy s)
    have hf_hol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω f := by
      intro y₀
      let e₀ := trivializationAt ℂ E y₀.1
      have hy₀ : y₀.1 ∈ e₀.baseSet := mem_baseSet_trivializationAt ℂ E y₀.1
      have hopen : IsOpen ((Subtype.val : V → Y) ⁻¹' e₀.baseSet) :=
        e₀.open_baseSet.preimage continuous_subtypeVal
      have heq : f =ᶠ[nhds y₀] fun y : V =>
          (e₀ ⟨y.1, t.toSection y⟩).2 * ((e₀ ⟨y.1, s.toSection y⟩).2)⁻¹ := by
        filter_upwards [hopen.mem_nhds hy₀] with y hy
        let hlin := e₀.linearEquivAt ℂ y.1 hy
        have h1 := congrArg hlin (hscale y)
        rw [map_smul] at h1
        change (e₀ ⟨y.1, t.toSection y⟩).2 = f y * (e₀ ⟨y.1, s.toSection y⟩).2 at h1
        rw [← div_eq_mul_inv]
        exact (eq_div_iff (hcoord_ne e₀ y hy s)).mpr h1.symm
      have hs_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun y : V => (e₀ ⟨y.1, s.toSection y⟩).2) y₀ :=
        ((e₀.contMDiffAt_iff (e₀.mem_source.mpr hy₀)).mp (s.contMDiff y₀)).2
      have ht_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun y : V => (e₀ ⟨y.1, t.toSection y⟩).2) y₀ :=
        ((e₀.contMDiffAt_iff (e₀.mem_source.mpr hy₀)).mp (t.contMDiff y₀)).2
      have hinv_at : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
          (fun y : V => ((e₀ ⟨y.1, s.toSection y⟩).2)⁻¹) y₀ := by
        let cs : V → ℂ := fun y => (e₀ ⟨y.1, s.toSection y⟩).2
        have hinvC : ContDiffAt ℂ ω (fun z : ℂ => z⁻¹) (cs y₀) :=
          contDiffAt_inv ℂ (hcoord_ne e₀ y₀ hy₀ s)
        have hcomp : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω ((fun z : ℂ => z⁻¹) ∘ cs) y₀ :=
          hinvC.comp_contMDiffAt hs_at
        exact hcomp
      have hquot : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
          (fun y : V => (e₀ ⟨y.1, t.toSection y⟩).2 * ((e₀ ⟨y.1, s.toSection y⟩).2)⁻¹) y₀ :=
        ht_at.mul hinv_at
      exact hquot.congr_of_eventuallyEq heq
    have hfinv_hol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun y : V => (f y)⁻¹) := fun y => by
      change ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω ((fun z : ℂ => z⁻¹) ∘ f) y
      exact (contDiffAt_inv (𝕜 := ℂ) (hf_ne y)).comp_contMDiffAt (hf_hol y)
    let val : (𝒪).obj.obj (op V) := TauCeti.holomorphicStructureSheaf.ofContMDiff f hf_hol
    let inv : (𝒪).obj.obj (op V) :=
      TauCeti.holomorphicStructureSheaf.ofContMDiff (fun y => (f y)⁻¹) hfinv_hol
    have hmul : val * inv = 1 := by
      apply TauCeti.holomorphicStructureSheaf.ext
      intro y
      rw [TauCeti.holomorphicStructureSheaf.mul_apply, TauCeti.holomorphicStructureSheaf.one_apply]
      dsimp only [val, inv]
      rw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
        TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
      exact mul_inv_cancel₀ (hf_ne y)
    let uUnit : ((𝒪).obj.obj (op V))ˣ := ⟨val, inv, hmul, (mul_comm inv val).trans hmul⟩
    refine ⟨Additive.ofMul uUnit, fun y => ?_⟩
    change t.toSection y = val y • s.toSection y
    dsimp only [val]
    rw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
    exact hscale y
  -- Step 3: local normal form for any FrameExtension F
  have hlocal : ∀ (F : FrameExtension d Y E) (U : Opens Y) (a : F.X.obj.obj (op U)) (x : U),
      ∃ (W : Opens Y) (hWU : W ≤ U), x.1 ∈ W ∧
        ∃ (s : LocalFrame d Y E W) (n : ℤ) (u : U_sh.obj.obj (op W)),
          F.X.obj.map (homOfLE hWU).op a = F.f.hom.app (op W) u + n • F.frameSection W s := by
    intro F U a x
    obtain ⟨V, hVU, hxV, ⟨s₀⟩⟩ := hexFrame U x
    let z : Z.obj.obj (op V) := F.g.hom.app (op V) (F.X.obj.map (homOfLE hVU).op a)
    let η := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x.1).map (toSheafify J Zpre)
    have hηIso : IsIso η :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x.1 AddCommGrpCat.{0} Zpre
    have hηSurj : Function.Surjective (η : _ → _) := by
      let _ : IsIso η := hηIso
      exact (ConcreteCategory.bijective_of_isIso η).2
    obtain ⟨gpre, hgpre⟩ := hηSurj (TopCat.Presheaf.germ Z.obj V x.1 hxV z)
    obtain ⟨V', hxV', nUp, rfl⟩ := TopCat.Presheaf.exists_germ_eq Zpre gpre
    have hgerm_eta : η (TopCat.Presheaf.germ Zpre V' x.1 hxV' nUp) =
        TopCat.Presheaf.germ Z.obj V' x.1 hxV' ((toSheafify J Zpre).app (op V') nUp) :=
      TopCat.Presheaf.stalkFunctor_map_germ_apply V' x.1 hxV' (toSheafify J Zpre) nUp
    have hgerm_eq : TopCat.Presheaf.germ Z.obj V x.1 hxV z =
        TopCat.Presheaf.germ Z.obj V' x.1 hxV' ((toSheafify J Zpre).app (op V') nUp) :=
      hgpre.symm.trans hgerm_eta
    obtain ⟨W, hxW, iWV, iWV', hWeq⟩ :=
      TopCat.Presheaf.germ_eq Z.obj x.1 hxV hxV' z ((toSheafify J Zpre).app (op V') nUp) hgerm_eq
    have hWV : W ≤ V := leOfHom iWV
    have hWU : W ≤ U := hWV.trans hVU
    let s : LocalFrame d Y E W := restrictFrame hWV s₀
    let n : ℤ := nUp.down
    have hzW : Z.obj.map (homOfLE hWV).op z = n • const1 W := by
      have hi : (homOfLE hWV).op = iWV.op := Subsingleton.elim _ _
      rw [hi, hWeq]
      have hnat := NatTrans.naturality_apply (toSheafify J Zpre) iWV'.op nUp
      have hconstW : Z.obj.map iWV'.op ((toSheafify J Zpre).app (op V') nUp) =
          (toSheafify J Zpre).app (op W) nUp := by
        exact hnat.symm
      rw [hconstW, hconst_eq W n]
      rfl
    have hgaW : F.g.hom.app (op W) (F.X.obj.map (homOfLE hWU).op a - n • F.frameSection W s) = 0 := by
      rw [map_sub, map_zsmul, F.degree_one W s]
      have hnat := NatTrans.naturality_apply F.g.hom (homOfLE hWV).op
        (F.X.obj.map (homOfLE hVU).op a)
      have hcomp : F.X.obj.map (homOfLE hWU).op a =
          F.X.obj.map (homOfLE hWV).op (F.X.obj.map (homOfLE hVU).op a) := by
        rw [← ConcreteCategory.comp_apply, ← F.X.obj.map_comp]
        rfl
      rw [hcomp, hnat]
      change Z.obj.map (homOfLE hWV).op z - n • const1 W = 0
      rw [hzW, sub_self]
    obtain ⟨u, hu⟩ := (hf_inj_ker F W).2 _ hgaW
    refine ⟨W, hWU, hxW, s, n, u, ?_⟩
    exact (eq_add_of_sub_eq hu.symm)
  -- Step 4: uniqueness of morphisms preserving f, g, frameSection
  have huniq : ∀ (F F' : FrameExtension d Y E) (φ₁ φ₂ : F.X ⟶ F'.X),
      (F.f ≫ φ₁ = F'.f ∧ φ₁ ≫ F'.g = F.g ∧
        ∀ (U : Opens Y) (s : LocalFrame d Y E U),
          φ₁.hom.app (op U) (F.frameSection U s) = F'.frameSection U s) →
      (F.f ≫ φ₂ = F'.f ∧ φ₂ ≫ F'.g = F.g ∧
        ∀ (U : Opens Y) (s : LocalFrame d Y E U),
          φ₂.hom.app (op U) (F.frameSection U s) = F'.frameSection U s) →
      φ₁ = φ₂ := by
    intro F F' φ₁ φ₂ h₁ h₂
    apply Sheaf.hom_ext
    ext U a
    classical
    let Uo : Opens Y := U.unop
    let W : Uo → Opens Y := fun x => (hlocal F Uo a x).choose
    have hWU : ∀ x : Uo, W x ≤ Uo := fun x => (hlocal F Uo a x).choose_spec.choose
    have hxW : ∀ x : Uo, x.1 ∈ W x := fun x => (hlocal F Uo a x).choose_spec.choose_spec.1
    have hcover : Uo ≤ iSup W := by
      intro y hy
      exact Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
    apply TopCat.Sheaf.eq_of_locally_eq' (F := F'.X) W Uo (fun x => homOfLE (hWU x)) hcover
    intro x
    obtain ⟨s, n, u, ha⟩ := (hlocal F Uo a x).choose_spec.choose_spec.2
    have heval : ∀ (φ : F.X ⟶ F'.X),
        (F.f ≫ φ = F'.f ∧ φ ≫ F'.g = F.g ∧
          ∀ (V : Opens Y) (r : LocalFrame d Y E V),
            φ.hom.app (op V) (F.frameSection V r) = F'.frameSection V r) →
        F'.X.obj.map (homOfLE (hWU x)).op (φ.hom.app U a) =
          F'.f.hom.app (op (W x)) u + n • F'.frameSection (W x) s := by
      intro φ hφ
      have hnat := NatTrans.naturality_apply φ.hom (homOfLE (hWU x)).op a
      rw [← hnat, ha, map_add, map_zsmul, hφ.2.2 (W x) s]
      have hf := congrArg (fun τ => τ.hom.app (op (W x)) u) hφ.1
      change (F.f ≫ φ).hom.app (op (W x)) u + _ = _
      rw [hf]
    exact (heval φ₁ h₁).trans (heval φ₂ h₂).symm
  -- Step 5: well-definedness of local normal form transfer
  have hindep : ∀ (F F' : FrameExtension d Y E) (W : Opens Y)
      (s₁ s₂ : LocalFrame d Y E W) (n₁ n₂ : ℤ) (u₁ u₂ : U_sh.obj.obj (op W)),
      F.f.hom.app (op W) u₁ + n₁ • F.frameSection W s₁ =
        F.f.hom.app (op W) u₂ + n₂ • F.frameSection W s₂ →
      F'.f.hom.app (op W) u₁ + n₁ • F'.frameSection W s₁ =
        F'.f.hom.app (op W) u₂ + n₂ • F'.frameSection W s₂ := by
    intro F F' W s₁ s₂ n₁ n₂ u₁ u₂ heq
    by_cases hW : (W : Set Y).Nonempty
    · rcases hW with ⟨x, hx⟩
      obtain ⟨v, hv⟩ := hratio W s₁ s₂
      have hg0 : ∀ u : U_sh.obj.obj (op W), F.g.hom.app (op W) (F.f.hom.app (op W) u) = 0 := by
        intro u
        have h := congrArg (fun τ => τ.hom.app (op W) u) F.zero
        exact h
      have hdeg := congrArg (F.g.hom.app (op W)) heq
      rw [map_add, map_add, map_zsmul, map_zsmul, hg0, hg0, zero_add, zero_add,
        F.degree_one W s₁, F.degree_one W s₂] at hdeg
      have hn : n₁ = n₂ := hconst_inj W x hx n₁ n₂ hdeg
      subst hn
      rw [F.scale_frame W s₁ s₂ v hv, smul_add, ← add_assoc, ← map_zsmul, ← map_add] at heq
      have hu_img : F.f.hom.app (op W) u₁ = F.f.hom.app (op W) (u₂ + n₁ • v) :=
        add_right_cancel heq
      have hu : u₁ = u₂ + n₁ • v := (hf_inj_ker F W).1 hu_img
      rw [hu, F'.scale_frame W s₁ s₂ v hv, map_add, map_zsmul, smul_add, add_assoc]
    · apply TopCat.Sheaf.eq_of_locally_eq' (F := F'.X) (ι := Empty) Empty.elim W (fun i => i.elim)
      · intro y hy
        exact False.elim (hW ⟨y, hy⟩)
      · intro i
        exact Empty.elim i
  -- Step 6: existence of a morphism preserving f, g, frameSection
  have hexHom : ∀ (F F' : FrameExtension d Y E),
      ∃ φ : F.X ⟶ F'.X,
        F.f ≫ φ = F'.f ∧ φ ≫ F'.g = F.g ∧
          ∀ (U : Opens Y) (s : LocalFrame d Y E U),
            φ.hom.app (op U) (F.frameSection U s) = F'.frameSection U s := by
    intro F F'
    classical
    let glueData : ∀ (U : Opens Y) (a : F.X.obj.obj (op U)),
        { b : F'.X.obj.obj (op U) //
          ∀ (V : Opens Y) (hVU : V ≤ U) (s : LocalFrame d Y E V) (n : ℤ) (u : U_sh.obj.obj (op V)),
            F.X.obj.map (homOfLE hVU).op a = F.f.hom.app (op V) u + n • F.frameSection V s →
            F'.X.obj.map (homOfLE hVU).op b = F'.f.hom.app (op V) u + n • F'.frameSection V s } := by
      intro U a
      let W : U → Opens Y := fun x => (hlocal F U a x).choose
      have hWU : ∀ x : U, W x ≤ U := fun x => (hlocal F U a x).choose_spec.choose
      have hxW : ∀ x : U, x.1 ∈ W x := fun x => (hlocal F U a x).choose_spec.choose_spec.1
      let s : ∀ x : U, LocalFrame d Y E (W x) := fun x =>
        (hlocal F U a x).choose_spec.choose_spec.2.choose
      let n : U → ℤ := fun x =>
        (hlocal F U a x).choose_spec.choose_spec.2.choose_spec.choose
      let u : ∀ x : U, U_sh.obj.obj (op (W x)) := fun x =>
        (hlocal F U a x).choose_spec.choose_spec.2.choose_spec.choose_spec.choose
      have haW : ∀ x : U, F.X.obj.map (homOfLE (hWU x)).op a =
          F.f.hom.app (op (W x)) (u x) + n x • F.frameSection (W x) (s x) := fun x =>
        (hlocal F U a x).choose_spec.choose_spec.2.choose_spec.choose_spec.choose_spec
      let sf : ∀ x : U, F'.X.obj.obj (op (W x)) := fun x =>
        F'.f.hom.app (op (W x)) (u x) + n x • F'.frameSection (W x) (s x)
      have hcpt : TopCat.Presheaf.IsCompatible F'.X.obj W sf := by
        intro x y
        let Wxy : Opens Y := W x ⊓ W y
        have hxl : Wxy ≤ W x := inf_le_left
        have hxr : Wxy ≤ W y := inf_le_right
        have hres : ∀ (G : FrameExtension d Y E) (z : U) (h : Wxy ≤ W z),
            G.X.obj.map (homOfLE h).op (G.f.hom.app (op (W z)) (u z) + n z • G.frameSection (W z) (s z)) =
              G.f.hom.app (op Wxy) (U_sh.obj.map (homOfLE h).op (u z)) +
                n z • G.frameSection Wxy (restrictFrame h (s z)) := by
          intro G z h
          rw [map_add, map_zsmul, G.restrict_frame (W z) Wxy h (s z) (restrictFrame h (s z)) (fun _ => rfl)]
          have hnat := NatTrans.naturality_apply G.f.hom (homOfLE h).op (u z)
          rw [← hnat]
        have heqF : F.f.hom.app (op Wxy) (U_sh.obj.map (homOfLE hxl).op (u x)) +
              n x • F.frameSection Wxy (restrictFrame hxl (s x)) =
            F.f.hom.app (op Wxy) (U_sh.obj.map (homOfLE hxr).op (u y)) +
              n y • F.frameSection Wxy (restrictFrame hxr (s y)) := by
          rw [← hres F x hxl, ← hres F y hxr, ← haW x, ← haW y]
          rw [← ConcreteCategory.comp_apply, ← F.X.obj.map_comp,
            ← ConcreteCategory.comp_apply, ← F.X.obj.map_comp]
          rfl
        change F'.X.obj.map (homOfLE hxl).op (sf x) = F'.X.obj.map (homOfLE hxr).op (sf y)
        dsimp only [sf]
        rw [hres F' x hxl, hres F' y hxr]
        exact hindep F F' Wxy _ _ (n x) (n y) _ _ heqF
      have hcover : U ≤ iSup W := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
      have hglue :=
        TopCat.Sheaf.existsUnique_gluing' (F := F'.X) W U (fun x => homOfLE (hWU x)) hcover sf hcpt
      let b := hglue.choose
      have hb_glue : ∀ x : U, F'.X.obj.map (homOfLE (hWU x)).op b = sf x := hglue.choose_spec.1
      refine ⟨b, ?_⟩
      intro V hVU sV nV uV haV
      let WV : U → Opens Y := fun x => V ⊓ W x
      have hWV_V : ∀ x : U, WV x ≤ V := fun _ => inf_le_left
      have hWV_W : ∀ x : U, WV x ≤ W x := fun _ => inf_le_right
      have hcoverV : V ≤ iSup WV := by
        intro y hy
        have hyU : y ∈ U := hVU hy
        exact Opens.mem_iSup.mpr ⟨⟨y, hyU⟩, ⟨hy, hxW ⟨y, hyU⟩⟩⟩
      apply TopCat.Sheaf.eq_of_locally_eq' (F := F'.X) WV V (fun x => homOfLE (hWV_V x)) hcoverV
      intro x
      have hresV : ∀ (G : FrameExtension d Y E),
          G.X.obj.map (homOfLE (hWV_V x)).op (G.f.hom.app (op V) uV + nV • G.frameSection V sV) =
            G.f.hom.app (op (WV x)) (U_sh.obj.map (homOfLE (hWV_V x)).op uV) +
              nV • G.frameSection (WV x) (restrictFrame (hWV_V x) sV) := by
        intro G
        rw [map_add, map_zsmul,
          G.restrict_frame V (WV x) (hWV_V x) sV (restrictFrame (hWV_V x) sV) (fun _ => rfl)]
        rw [← NatTrans.naturality_apply G.f.hom (homOfLE (hWV_V x)).op uV]
      have hresW : ∀ (G : FrameExtension d Y E),
          G.X.obj.map (homOfLE (hWV_W x)).op (G.f.hom.app (op (W x)) (u x) + n x • G.frameSection (W x) (s x)) =
            G.f.hom.app (op (WV x)) (U_sh.obj.map (homOfLE (hWV_W x)).op (u x)) +
              n x • G.frameSection (WV x) (restrictFrame (hWV_W x) (s x)) := by
        intro G
        rw [map_add, map_zsmul,
          G.restrict_frame (W x) (WV x) (hWV_W x) (s x) (restrictFrame (hWV_W x) (s x)) (fun _ => rfl)]
        rw [← NatTrans.naturality_apply G.f.hom (homOfLE (hWV_W x)).op (u x)]
      have hlhs : F'.X.obj.map (homOfLE (hWV_V x)).op (F'.X.obj.map (homOfLE hVU).op b) =
          F'.X.obj.map (homOfLE (hWV_W x)).op (sf x) := by
        rw [← hb_glue x, ← ConcreteCategory.comp_apply, ← F'.X.obj.map_comp,
          ← ConcreteCategory.comp_apply, ← F'.X.obj.map_comp]
        rfl
      rw [hlhs, hresV F']
      dsimp only [sf]
      rw [hresW F']
      apply hindep F F' (WV x)
      rw [← hresW F, ← hresV F, ← haW x, ← haV,
        ← ConcreteCategory.comp_apply, ← F.X.obj.map_comp,
        ← ConcreteCategory.comp_apply, ← F.X.obj.map_comp]
      rfl
    let φ_fun : ∀ U : Opens Y, F.X.obj.obj (op U) → F'.X.obj.obj (op U) := fun U a =>
      (glueData U a).1
    have hφ_loc : ∀ (U : Opens Y) (a : F.X.obj.obj (op U)) (V : Opens Y) (hVU : V ≤ U)
        (s : LocalFrame d Y E V) (n : ℤ) (u : U_sh.obj.obj (op V)),
        F.X.obj.map (homOfLE hVU).op a = F.f.hom.app (op V) u + n • F.frameSection V s →
        F'.X.obj.map (homOfLE hVU).op (φ_fun U a) = F'.f.hom.app (op V) u + n • F'.frameSection V s :=
      fun U a => (glueData U a).2
    let φ_hom : ∀ U : Opens Y, F.X.obj.obj (op U) →+ F'.X.obj.obj (op U) := fun U =>
      { toFun := φ_fun U
        map_zero' := by
          let W : U → Opens Y := fun x => (hexFrame U x).choose
          have hWU : ∀ x : U, W x ≤ U := fun x => (hexFrame U x).choose_spec.choose
          have hxW : ∀ x : U, x.1 ∈ W x := fun x => (hexFrame U x).choose_spec.choose_spec.1
          have hcover : U ≤ iSup W := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
          apply TopCat.Sheaf.eq_of_locally_eq' (F := F'.X) W U (fun x => homOfLE (hWU x)) hcover
          intro x
          obtain ⟨s⟩ := (hexFrame U x).choose_spec.choose_spec.2
          have h0 : F.X.obj.map (homOfLE (hWU x)).op (0 : F.X.obj.obj (op U)) =
              F.f.hom.app (op (W x)) 0 + (0 : ℤ) • F.frameSection (W x) s := by
            simp
          rw [hφ_loc U 0 (W x) (hWU x) s 0 0 h0]
          simp
        map_add' := fun a₁ a₂ => by
          let W₁ : U → Opens Y := fun x => (hlocal F U a₁ x).choose
          let W₂ : U → Opens Y := fun x => (hlocal F U a₂ x).choose
          let W : U → Opens Y := fun x => W₁ x ⊓ W₂ x
          have hW₁ : ∀ x : U, W x ≤ W₁ x := fun _ => inf_le_left
          have hW₂ : ∀ x : U, W x ≤ W₂ x := fun _ => inf_le_right
          have hW₁U : ∀ x : U, W₁ x ≤ U := fun x => (hlocal F U a₁ x).choose_spec.choose
          have hW₂U : ∀ x : U, W₂ x ≤ U := fun x => (hlocal F U a₂ x).choose_spec.choose
          have hWU : ∀ x : U, W x ≤ U := fun x => (hW₁ x).trans (hW₁U x)
          have hxW : ∀ x : U, x.1 ∈ W x := fun x =>
            ⟨(hlocal F U a₁ x).choose_spec.choose_spec.1, (hlocal F U a₂ x).choose_spec.choose_spec.1⟩
          have hcover : U ≤ iSup W := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
          apply TopCat.Sheaf.eq_of_locally_eq' (F := F'.X) W U (fun x => homOfLE (hWU x)) hcover
          intro x
          obtain ⟨s₁, n₁, u₁, ha₁⟩ := (hlocal F U a₁ x).choose_spec.choose_spec.2
          obtain ⟨s₂, n₂, u₂, ha₂⟩ := (hlocal F U a₂ x).choose_spec.choose_spec.2
          let s₁' := restrictFrame (hW₁ x) s₁
          let s₂' := restrictFrame (hW₂ x) s₂
          obtain ⟨v, hv⟩ := hratio (W x) s₁' s₂'
          let u₁' : U_sh.obj.obj (op (W x)) := U_sh.obj.map (homOfLE (hW₁ x)).op u₁
          let u₂' : U_sh.obj.obj (op (W x)) := U_sh.obj.map (homOfLE (hW₂ x)).op u₂
          have ha₁' : F.X.obj.map (homOfLE (hWU x)).op a₁ =
              F.f.hom.app (op (W x)) u₁' + n₁ • F.frameSection (W x) s₁' := by
            have hcomp : F.X.obj.map (homOfLE (hWU x)).op a₁ =
                F.X.obj.map (homOfLE (hW₁ x)).op (F.X.obj.map (homOfLE (hW₁U x)).op a₁) := by
              rw [← ConcreteCategory.comp_apply, ← F.X.obj.map_comp]; rfl
            rw [hcomp, ha₁, map_add, map_zsmul,
              F.restrict_frame (W₁ x) (W x) (hW₁ x) s₁ s₁' (fun _ => rfl),
              ← NatTrans.naturality_apply F.f.hom (homOfLE (hW₁ x)).op u₁]
          have ha₂' : F.X.obj.map (homOfLE (hWU x)).op a₂ =
              F.f.hom.app (op (W x)) (u₂' + n₂ • v) + n₂ • F.frameSection (W x) s₁' := by
            have hcomp : F.X.obj.map (homOfLE (hWU x)).op a₂ =
                F.X.obj.map (homOfLE (hW₂ x)).op (F.X.obj.map (homOfLE (hW₂U x)).op a₂) := by
              rw [← ConcreteCategory.comp_apply, ← F.X.obj.map_comp]; rfl
            rw [hcomp, ha₂, map_add, map_zsmul,
              F.restrict_frame (W₂ x) (W x) (hW₂ x) s₂ s₂' (fun _ => rfl),
              ← NatTrans.naturality_apply F.f.hom (homOfLE (hW₂ x)).op u₂,
              F.scale_frame (W x) s₁' s₂' v hv, smul_add, map_add, map_zsmul, add_assoc]
          have ha12 : F.X.obj.map (homOfLE (hWU x)).op (a₁ + a₂) =
              F.f.hom.app (op (W x)) (u₁' + (u₂' + n₂ • v)) + (n₁ + n₂) • F.frameSection (W x) s₁' := by
            rw [map_add, ha₁', ha₂', add_zsmul]
            rw [map_add (F.f.hom.app (op (W x))).hom u₁' (u₂' + n₂ • v)]
            abel
          rw [hφ_loc U (a₁ + a₂) (W x) (hWU x) s₁' (n₁ + n₂) (u₁' + (u₂' + n₂ • v)) ha12,
            map_add (F'.X.obj.map (homOfLE (hWU x)).op).hom,
            hφ_loc U a₁ (W x) (hWU x) s₁' n₁ u₁' ha₁',
            hφ_loc U a₂ (W x) (hWU x) s₁' n₂ (u₂' + n₂ • v) ha₂',
            map_add (F'.f.hom.app (op (W x))).hom u₁' (u₂' + n₂ • v), add_zsmul]
          abel }
    let φ : F.X ⟶ F'.X :=
      ⟨{ app := fun U => AddCommGrpCat.ofHom (φ_hom U.unop)
         naturality := fun U V i => by
           apply AddCommGrpCat.hom_ext
           apply AddMonoidHom.ext
           intro a
           let Uo := U.unop
           let Vo := V.unop
           have hVU : Vo ≤ Uo := leOfHom i.unop
           let W : Vo → Opens Y := fun x => (hlocal F Vo (F.X.obj.map i a) x).choose
           have hWV : ∀ x : Vo, W x ≤ Vo := fun x => (hlocal F Vo (F.X.obj.map i a) x).choose_spec.choose
           have hxW : ∀ x : Vo, x.1 ∈ W x := fun x => (hlocal F Vo (F.X.obj.map i a) x).choose_spec.choose_spec.1
           have hcover : Vo ≤ iSup W := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
           apply TopCat.Sheaf.eq_of_locally_eq' (F := F'.X) W Vo (fun x => homOfLE (hWV x)) hcover
           intro x
           obtain ⟨s, n, u, ha⟩ := (hlocal F Vo (F.X.obj.map i a) x).choose_spec.choose_spec.2
           have haU : F.X.obj.map (homOfLE ((hWV x).trans hVU)).op a =
               F.f.hom.app (op (W x)) u + n • F.frameSection (W x) s := by
             have hcomp : F.X.obj.map (homOfLE ((hWV x).trans hVU)).op a =
                 F.X.obj.map (homOfLE (hWV x)).op (F.X.obj.map i a) := by
               rw [← ConcreteCategory.comp_apply, ← F.X.obj.map_comp]
               rfl
             rw [hcomp, ha]
           have h1 : F'.X.obj.map (homOfLE (hWV x)).op (F'.X.obj.map i (φ_fun Uo a)) =
               F'.f.hom.app (op (W x)) u + n • F'.frameSection (W x) s := by
             have hcomp : F'.X.obj.map (homOfLE (hWV x)).op (F'.X.obj.map i (φ_fun Uo a)) =
                 F'.X.obj.map (homOfLE ((hWV x).trans hVU)).op (φ_fun Uo a) := by
               rw [← ConcreteCategory.comp_apply, ← F'.X.obj.map_comp]
               rfl
             rw [hcomp]
             exact hφ_loc Uo a (W x) ((hWV x).trans hVU) s n u haU
           have h2 : F'.X.obj.map (homOfLE (hWV x)).op (φ_fun Vo (F.X.obj.map i a)) =
               F'.f.hom.app (op (W x)) u + n • F'.frameSection (W x) s :=
             hφ_loc Vo (F.X.obj.map i a) (W x) (hWV x) s n u ha
           exact h2.trans h1.symm }⟩
    refine ⟨φ, ?_, ?_, ?_⟩
    · apply Sheaf.hom_ext
      ext U u
      let Uo := U.unop
      let W : Uo → Opens Y := fun x => (hexFrame Uo x).choose
      have hWU : ∀ x : Uo, W x ≤ Uo := fun x => (hexFrame Uo x).choose_spec.choose
      have hxW : ∀ x : Uo, x.1 ∈ W x := fun x => (hexFrame Uo x).choose_spec.choose_spec.1
      have hcover : Uo ≤ iSup W := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
      apply TopCat.Sheaf.eq_of_locally_eq' (F := F'.X) W Uo (fun x => homOfLE (hWU x)) hcover
      intro x
      obtain ⟨s⟩ := (hexFrame Uo x).choose_spec.choose_spec.2
      let uW : U_sh.obj.obj (op (W x)) := U_sh.obj.map (homOfLE (hWU x)).op u
      have hfW : F.X.obj.map (homOfLE (hWU x)).op (F.f.hom.app U u) =
          F.f.hom.app (op (W x)) uW + (0 : ℤ) • F.frameSection (W x) s := by
        rw [zero_smul, add_zero]
        exact (NatTrans.naturality_apply F.f.hom (homOfLE (hWU x)).op u).symm
      change F'.X.obj.map (homOfLE (hWU x)).op (φ_fun Uo (F.f.hom.app U u)) =
        F'.X.obj.map (homOfLE (hWU x)).op (F'.f.hom.app U u)
      rw [hφ_loc Uo (F.f.hom.app U u) (W x) (hWU x) s 0 uW hfW, zero_smul, add_zero]
      exact NatTrans.naturality_apply F'.f.hom (homOfLE (hWU x)).op u
    · apply Sheaf.hom_ext
      ext U a
      let Uo := U.unop
      let W : Uo → Opens Y := fun x => (hlocal F Uo a x).choose
      have hWU : ∀ x : Uo, W x ≤ Uo := fun x => (hlocal F Uo a x).choose_spec.choose
      have hxW : ∀ x : Uo, x.1 ∈ W x := fun x => (hlocal F Uo a x).choose_spec.choose_spec.1
      have hcover : Uo ≤ iSup W := fun y hy => Opens.mem_iSup.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
      apply TopCat.Sheaf.eq_of_locally_eq' (F := Z) W Uo (fun x => homOfLE (hWU x)) hcover
      intro x
      obtain ⟨s, n, u, ha⟩ := (hlocal F Uo a x).choose_spec.choose_spec.2
      have hnat' := NatTrans.naturality_apply F'.g.hom (homOfLE (hWU x)).op (φ_fun Uo a)
      have hnat := NatTrans.naturality_apply F.g.hom (homOfLE (hWU x)).op a
      change Z.obj.map (homOfLE (hWU x)).op (F'.g.hom.app U (φ_fun Uo a)) =
        Z.obj.map (homOfLE (hWU x)).op (F.g.hom.app U a)
      rw [← hnat', ← hnat, hφ_loc Uo a (W x) (hWU x) s n u ha, ha,
        map_add, map_add, map_zsmul, map_zsmul, F'.degree_one (W x) s, F.degree_one (W x) s]
      have hg0' : F'.g.hom.app (op (W x)) (F'.f.hom.app (op (W x)) u) = 0 :=
        congrArg (fun τ => τ.hom.app (op (W x)) u) F'.zero
      have hg0 : F.g.hom.app (op (W x)) (F.f.hom.app (op (W x)) u) = 0 :=
        congrArg (fun τ => τ.hom.app (op (W x)) u) F.zero
      rw [hg0', hg0]
    · intro U s
      have hs : F.X.obj.map (homOfLE (le_refl U)).op (F.frameSection U s) =
          F.f.hom.app (op U) 0 + (1 : ℤ) • F.frameSection U s := by
        have hid : (homOfLE (le_refl U)).op = 𝟙 (op U) := rfl
        rw [hid, F.X.obj.map_id, ConcreteCategory.id_apply, map_zero, zero_add, one_zsmul]
      have hres := hφ_loc U (F.frameSection U s) U (le_refl U) s 1 0 hs
      have hid : (homOfLE (le_refl U)).op = 𝟙 (op U) := rfl
      rw [hid, F'.X.obj.map_id, ConcreteCategory.id_apply, map_zero, zero_add, one_zsmul] at hres
      exact hres
  intro F F'
  obtain ⟨φ, hφ⟩ := hexHom F F'
  obtain ⟨ψ, hψ⟩ := hexHom F' F
  have hφψ : φ ≫ ψ = 𝟙 F.X := by
    apply huniq F F (φ ≫ ψ) (𝟙 F.X)
    · refine ⟨by rw [← Category.assoc, hφ.1, hψ.1], by rw [Category.assoc, hψ.2.1, hφ.2.1], ?_⟩
      intro U s
      change ψ.hom.app (op U) (φ.hom.app (op U) (F.frameSection U s)) = F.frameSection U s
      rw [hφ.2.2 U s, hψ.2.2 U s]
    · exact ⟨by simp, by simp, fun U s => rfl⟩
  have hψφ : ψ ≫ φ = 𝟙 F'.X := by
    apply huniq F' F' (ψ ≫ φ) (𝟙 F'.X)
    · refine ⟨by rw [← Category.assoc, hψ.1, hφ.1], by rw [Category.assoc, hφ.2.1, hψ.2.1], ?_⟩
      intro U s
      change φ.hom.app (op U) (ψ.hom.app (op U) (F'.frameSection U s)) = F'.frameSection U s
      rw [hψ.2.2 U s, hφ.2.2 U s]
    · exact ⟨by simp, by simp, fun U s => rfl⟩
  refine ⟨⟨φ, ψ, hφψ, hψφ⟩, hφ, ?_⟩
  intro e' he'
  ext : 1
  exact huniq F F' e'.hom φ he' hφ

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extensions_unique"]
theorem frameExtensions_unique :
    (∀ F F' : FrameExtension d Y E,
      ∃! e : F.X ≅ F'.X,
        F.f ≫ e.hom = F'.f ∧
          e.hom ≫ F'.g = F.g ∧
            ∀ (U : Opens Y) (s : LocalFrame d Y E U),
              e.hom.hom.app (op U) (F.frameSection U s) = F'.frameSection U s) ∧
      ∀ F F' : FrameExtension d Y E, F.shortExact.extClass = F'.shortExact.extClass := by
  constructor
  · exact frameExtensions_unique_isomorphism d Y E
  · intro F F'
    obtain ⟨e, he, _⟩ := frameExtensions_unique_isomorphism d Y E F F'
    let S : ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}) :=
      ShortComplex.mk F.f F.g F.zero
    let S' : ShortComplex (Sheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}) :=
      ShortComplex.mk F'.f F'.g F'.zero
    let φ : S ⟶ S' :=
      { τ₁ := 𝟙 _
        τ₂ := e.hom
        τ₃ := 𝟙 _
        comm₁₂ := by simpa [S, S'] using he.1.symm
        comm₂₃ := by simpa [S, S'] using he.2.1 }
    have hnat := F.shortExact.extClass_naturality F'.shortExact φ
    simpa [S, S', φ] using hnat

/-- Every holomorphic line bundle has a frame extension, and any two frame extensions have the same
Yoneda class in `Ext¹ (Z_Y, O_Y^*) = H¹ (Y, O_Y^*)`. Existence: take for `X (U)` the pairs `(n, σ)`
of a locally constant integer `n` on `U` and a nowhere-zero holomorphic section `σ` of the `n`-th
tensor power of the bundle over `U` (negative powers are powers of the dual), with `O_Y^*` acting
by multiplication and degree `(n, σ) ↦ n`. Uniqueness: two frame extensions are canonically
isomorphic as extensions, since a section of degree `n` is locally `u + n σ_s` for a unit `u`, and
the change of frame `σ_{v s} = v + σ_s` shows that `u + n σ_s ↦ u + n σ'_s` is independent of the
frame. Isomorphic extensions have equal Yoneda classes. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined"]
theorem frameExtension_class_well_defined :
    Nonempty (FrameExtension d Y E) ∧
      (∀ F F' : FrameExtension d Y E,
        ∃! e : F.X ≅ F'.X,
          F.f ≫ e.hom = F'.f ∧
            e.hom ≫ F'.g = F.g ∧
              ∀ (U : Opens Y) (s : LocalFrame d Y E U),
                e.hom.hom.app (op U) (F.frameSection U s) = F'.frameSection U s) ∧
      ∀ F F' : FrameExtension d Y E, F.shortExact.extClass = F'.shortExact.extClass := by
  constructor
  · exact frameExtension_exists d Y E
  · constructor
    · exact (frameExtensions_unique d Y E).1
    · exact (frameExtensions_unique d Y E).2


end LineBundle

end HodgeAtoms
