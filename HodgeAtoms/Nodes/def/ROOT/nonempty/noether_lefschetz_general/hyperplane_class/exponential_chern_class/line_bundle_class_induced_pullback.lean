module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.local_frame.bridge
public import HodgeAtoms.Nodes.Concepts.AnalyticExponentialSequencePullbackNaturalityChild1
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.exponential_sequence_helpers
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers
import Mathlib.Topology.Sheaves.Sheafify

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle Abelian Limits
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- Transport of Ext classes along pullback by a holomorphic map, adjusted by the canonical
constant-sheaf isomorphism and by precomposition of units, sends the transition class of `L`
to the transition class of the pullback bundle. -/
@[blueprint "line_bundle_class_induced_pullback"]
theorem line_bundle_class_induced_pullback
    (d e : ℕ) (Y X : Type)
    [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
    [TopologicalSpace X] [ChartedSpace (Fin e → ℂ) X]
    [IsManifold 𝓘(ℂ, Fin e → ℂ) ω X]
    (f : ContMDiffMap 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin d → ℂ) X Y ω)
    (L : Y → Type) [∀ y, AddCommMonoid (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
    [ContMDiffVectorBundle ω ℂ L 𝓘(ℂ, Fin d → ℂ)] :
    let fTop : TopCat.of X ⟶ TopCat.of Y :=
      TopCat.ofHom ⟨(f : X → Y), f.contMDiff.continuous⟩
    let JX := Opens.grothendieckTopology (TopCat.of X)
    let JY := Opens.grothendieckTopology (TopCat.of Y)
    let ZY : Sheaf JY AddCommGrpCat.{0} :=
      (constantSheaf JY AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))
    let ZX : Sheaf JX AddCommGrpCat.{0} :=
      (constantSheaf JX AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift ℤ))
    let P : Sheaf JY AddCommGrpCat.{0} ⥤ Sheaf JX AddCommGrpCat.{0} :=
      TopCat.Sheaf.pullback AddCommGrpCat.{0} fTop
    letI : RepresentablyFlat (Opens.map fTop) :=
      (fun {A B : TopCat.{0}} (g : A ⟶ B) => (inferInstance : RepresentablyFlat (Opens.map g))) fTop
    letI : (Opens.map fTop).IsContinuous JY JX :=
      (fun {A B : TopCat.{0}} (g : A ⟶ B) =>
        (inferInstance : (Opens.map g).IsContinuous (Opens.grothendieckTopology B)
          (Opens.grothendieckTopology A))) fTop
    letI : PreservesFiniteLimits P :=
      Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
        (Opens.map fTop) AddCommGrpCat.{0} JY JX
    letI : P.IsLeftAdjoint := TopCat.Sheaf.instIsLeftAdjointPullback fTop AddCommGrpCat.{0}
    letI : PreservesColimits P :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop).leftAdjoint_preservesColimits
    letI : P.Additive := Functor.additive_of_preserves_binary_products P
    letI : PreservesFiniteColimits P := inferInstance
    let α : P.obj ZY ≅ ZX :=
      (Adjunction.leftAdjointUniq
        ((constantSheafAdj JY AddCommGrpCat.{0} Limits.isTerminalTop).comp
          (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop))
        (constantSheafAdj JX AddCommGrpCat.{0} Limits.isTerminalTop)).app
          (AddCommGrpCat.of (ULift ℤ))
    let uPull : P.obj ((Sheaf.additiveUnitsFunctor JY).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)) ⟶
        (Sheaf.additiveUnitsFunctor JX).obj
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X) :=
      holomorphicUnitPullback (d := e) (e := d) (Y := X) (X := Y) f
    (((Ext.mk₀ α.inv).comp ((lineBundleClass d Y L).mapExactFunctor P) (zero_add 1)).comp
        (Ext.mk₀ uPull) (add_zero 1)) =
      lineBundleClass e X ((f : X → Y) *ᵖ L) := by
  set_option backward.isDefEq.respectTransparency false in
  intro fTop JX JY ZY ZX P α uPull
  have : RepresentablyFlat (Opens.map fTop) :=
    (fun {A B : TopCat.{0}} (g : A ⟶ B) => (inferInstance : RepresentablyFlat (Opens.map g))) fTop
  have : (Opens.map fTop).IsContinuous JY JX :=
    (fun {A B : TopCat.{0}} (g : A ⟶ B) =>
      (inferInstance : (Opens.map g).IsContinuous (Opens.grothendieckTopology B)
        (Opens.grothendieckTopology A))) fTop
  have : PreservesFiniteLimits P :=
    Functor.SmallCategories.instPreservesFiniteLimitsSheafSheafPullbackOfRepresentablyFlat
      (Opens.map fTop) AddCommGrpCat.{0} JY JX
  have : P.IsLeftAdjoint := TopCat.Sheaf.instIsLeftAdjointPullback fTop AddCommGrpCat.{0}
  have : PreservesColimits P :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop).leftAdjoint_preservesColimits
  have : P.Additive := Functor.additive_of_preserves_binary_products P
  have : PreservesFiniteColimits P := inferInstance
  let F : FrameExtension d Y L :=
    Classical.choice (frameExtension_class_well_defined d Y L).1
  let F' : FrameExtension e X ((f : X → Y) *ᵖ L) :=
    Classical.choice (frameExtension_class_well_defined e X ((f : X → Y) *ᵖ L)).1
  let SY : ShortComplex (Sheaf JY AddCommGrpCat.{0}) := ShortComplex.mk F.f F.g F.zero
  let SX : ShortComplex (Sheaf JX AddCommGrpCat.{0}) := ShortComplex.mk F'.f F'.g F'.zero
  let hY : SY.ShortExact := F.shortExact
  let hX : SX.ShortExact := F'.shortExact
  let SP : ShortComplex (Sheaf JX AddCommGrpCat.{0}) := SY.map P
  let hP : SP.ShortExact := hY.map_of_exact P
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} fTop
  let fPush := TopCat.Sheaf.pushforward AddCommGrpCat.{0} fTop
  let uDirect : SY.X₁ ⟶ fPush.obj SX.X₁ := adj.homEquiv _ _ uPull
  let αDirect : ZY ⟶ fPush.obj ZX := adj.homEquiv _ _ α.hom
  have hψ : ∃ ψ : F.X ⟶ fPush.obj F'.X,
      F.f ≫ ψ = uDirect ≫ fPush.map F'.f ∧
      ψ ≫ fPush.map F'.g = F.g ≫ αDirect := by
    let restrictFrame : ∀ {U V : Opens Y} (_ : V ≤ U),
        LocalFrame d Y L U → LocalFrame d Y L V :=
      fun {U V} h s =>
        LocalFrame.mk (fun x => s.toSection ⟨x.1, h x.2⟩) (by
          let _ : ∀ x, AddCommGroup (L x) := fun _ => Module.addCommMonoidToAddCommGroup ℂ
          exact (s.isLocalFrameOn.mono h).congr fun _ x hx => by
            have hxV : x ∈ V := hx
            have hxU : x ∈ U := h hxV
            simp only [hxV, hxU, ↓reduceDIte])
    let pullFrame (U : Opens Y) (s : LocalFrame d Y L U) :
        LocalFrame e X ((f : X → Y) *ᵖ L) ((Opens.map fTop).obj U) :=
      LocalFrame.mk (fun x => s.toSection ⟨f x.1, x.2⟩) (
        LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := e) (E := (f : X → Y) *ᵖ L) (fun x : (Opens.map fTop).obj U => s.toSection ⟨f x.1, x.2⟩) (fun x => s.ne_zero ⟨f x.1, x.2⟩) (by
        intro x₀
        rw [Bundle.contMDiffAt_totalSpace_iff]
        constructor
        · exact contMDiff_subtypeVal.contMDiffAt
        · have hmap : ContMDiff 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ, Fin d → ℂ) ω
              (fun x : (Opens.map fTop).obj U => (⟨f x.1, x.2⟩ : U)) :=
            (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp
              (f.contMDiff.comp contMDiff_subtypeVal)
          have hs : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
              (fun y : U => (trivializationAt ℂ L (f x₀.1) ⟨y.1, s.toSection y⟩).2) ⟨f x₀.1, x₀.2⟩ :=
            (Bundle.contMDiffAt_totalSpace_iff.mp (s.contMDiff ⟨f x₀.1, x₀.2⟩)).2
          have htriv :
              (fun x : (Opens.map fTop).obj U =>
                (trivializationAt ℂ ((f : X → Y) *ᵖ L) x₀.1 ⟨x.1, s.toSection ⟨f x.1, x.2⟩⟩).2) =
              (fun x : (Opens.map fTop).obj U =>
                (trivializationAt ℂ L (f x₀.1) ⟨f x.1, s.toSection ⟨f x.1, x.2⟩⟩).2) := by
            funext x
            change (((trivializationAt ℂ L (f x₀.1)).pullback f) ⟨x.1, s.toSection ⟨f x.1, x.2⟩⟩).2 = _
            rfl
          change ContMDiffAt 𝓘(ℂ, Fin e → ℂ) 𝓘(ℂ) ω
            (fun x : (Opens.map fTop).obj U =>
              (trivializationAt ℂ ((f : X → Y) *ᵖ L) x₀.1 ⟨x.1, s.toSection ⟨f x.1, x.2⟩⟩).2) x₀
          rw [htriv]
          exact ContMDiffAt.comp
            (g := fun y : U => (trivializationAt ℂ L (f x₀.1) ⟨y.1, s.toSection y⟩).2)
            (f := fun x : (Opens.map fTop).obj U => (⟨f x.1, x.2⟩ : U))
            x₀ hs hmap.contMDiffAt))
    have uDirect_val : ∀ (U : Opens Y) (u : SY.X₁.obj.obj (op U))
        (x : (Opens.map fTop).obj U),
        ((Additive.toMul (uDirect.hom.app (op U) u) :
          ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X).obj.obj
            (op ((Opens.map fTop).obj U)))ˣ) :
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) X).obj.obj
            (op ((Opens.map fTop).obj U))) x =
        ((Additive.toMul (u : Additive ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ) :
          ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ) :
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))
          ⟨f x.1, x.2⟩ := by
      intro U u x
      dsimp only [uDirect, uPull]
      unfold holomorphicUnitPullback
      rw [Equiv.apply_symm_apply]
      dsimp only [holomorphicFunctionPullback]
      rw [Equiv.apply_symm_apply]
      rw [ConcreteCategory.hom_ofHom, TauCeti.holomorphicStructureSheaf.homOfContMDiff_app]
      exact TauCeti.holomorphicStructureSheaf.precomp_apply 𝓘(ℂ, Fin e → ℂ) X f f.contMDiff
        (op U) (Additive.toMul (u : Additive ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ)).val x
    have frame_exists_around : ∀ (U : Opens Y) (y : Y), y ∈ U →
        ∃ (V : Opens Y) (_ : V ≤ U) (_ : y ∈ V), Nonempty (LocalFrame d Y L V) := by
      intro U y hy
      let eTriv := trivializationAt ℂ L y
      let V : Opens Y := U ⊓ ⟨eTriv.baseSet, eTriv.open_baseSet⟩
      have hVU : V ≤ U := inf_le_left
      have hyV : y ∈ V := ⟨hy, mem_baseSet_trivializationAt ℂ L y⟩
      have hcoord : ∀ z : V, (eTriv ⟨z.1, eTriv.symm z.1 (1 : ℂ)⟩).2 = 1 := by
        intro z
        have h1 : (eTriv.continuousLinearEquivAt ℂ z.1 z.2.2)
            ((eTriv.continuousLinearEquivAt ℂ z.1 z.2.2).symm (1 : ℂ)) = 1 :=
          (eTriv.continuousLinearEquivAt ℂ z.1 z.2.2).apply_symm_apply 1
        simpa [Bundle.Trivialization.continuousLinearEquivAt_apply,
          Bundle.Trivialization.symm_continuousLinearEquivAt_eq] using h1
      refine ⟨V, hVU, hyV, ⟨LocalFrame.mk (fun z => eTriv.symm z.1 (1 : ℂ)) (
        LocalFrame.isLocalFrameOn_of_ne_zero_contMDiff (d := d) (fun z : V => eTriv.symm z.1 (1 : ℂ)) ?_ ?_)⟩⟩
      · intro z h0
        have h1 := hcoord z
        have h2 : (eTriv ⟨z.1, (0 : L z.1)⟩).2 = 0 := by
          have := (eTriv.continuousLinearEquivAt ℂ z.1 z.2.2).map_zero
          simpa [Bundle.Trivialization.continuousLinearEquivAt_apply] using this
        rw [h0] at h1
        exact one_ne_zero (h1.symm.trans h2)
      · rw [eTriv.contMDiff_iff (fun z => eTriv.mem_source.mpr z.2.2)]
        constructor
        · exact contMDiff_subtypeVal
        · have hconst : (fun z : V => (eTriv ⟨z.1, eTriv.symm z.1 (1 : ℂ)⟩).2) = fun _ => (1 : ℂ) :=
            funext hcoord
          rw [hconst]
          exact contMDiff_const
    have frame_ratio : ∀ (U : Opens Y) (s t : LocalFrame d Y L U),
        ∃ u : SY.X₁.obj.obj (op U),
          ∀ y : U, t.toSection y =
            (((Additive.toMul (u : Additive ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ) :
              ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ) :
              (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U)) y) • s.toSection y := by
      intro U s t
      have hcoord_ne : ∀ (y : U) (y₀ : Y) (hy : y.1 ∈ (trivializationAt ℂ L y₀).baseSet),
          ((trivializationAt ℂ L y₀) ⟨y.1, s.toSection y⟩).2 ≠ 0 := by
        intro y y₀ hy h0
        apply s.ne_zero y
        apply ((trivializationAt ℂ L y₀).continuousLinearEquivAt ℂ y.1 hy).injective
        rw [map_zero, Bundle.Trivialization.continuousLinearEquivAt_apply]
        exact h0
      have hcoord_ne_t : ∀ (y : U) (y₀ : Y) (hy : y.1 ∈ (trivializationAt ℂ L y₀).baseSet),
          ((trivializationAt ℂ L y₀) ⟨y.1, t.toSection y⟩).2 ≠ 0 := by
        intro y y₀ hy h0
        apply t.ne_zero y
        apply ((trivializationAt ℂ L y₀).continuousLinearEquivAt ℂ y.1 hy).injective
        rw [map_zero, Bundle.Trivialization.continuousLinearEquivAt_apply]
        exact h0
      let φ : U → ℂ := fun y =>
        ((trivializationAt ℂ L y.1) ⟨y.1, t.toSection y⟩).2 / ((trivializationAt ℂ L y.1) ⟨y.1, s.toSection y⟩).2
      have hφ_ne : ∀ y : U, φ y ≠ 0 := fun y =>
        div_ne_zero (hcoord_ne_t y y.1 (mem_baseSet_trivializationAt ℂ L y.1))
          (hcoord_ne y y.1 (mem_baseSet_trivializationAt ℂ L y.1))
      have ht_eq : ∀ y : U, t.toSection y = φ y • s.toSection y := by
        intro y
        have hy := mem_baseSet_trivializationAt ℂ L y.1
        apply ((trivializationAt ℂ L y.1).continuousLinearEquivAt ℂ y.1 hy).injective
        rw [map_smul, Bundle.Trivialization.continuousLinearEquivAt_apply]
        change ((trivializationAt ℂ L y.1) ⟨y.1, t.toSection y⟩).2 =
          φ y * ((trivializationAt ℂ L y.1) ⟨y.1, s.toSection y⟩).2
        exact (div_mul_cancel₀ _ (hcoord_ne y y.1 hy)).symm
      have hφ_smooth : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω φ := by
        intro y₀
        let e₀ := trivializationAt ℂ L y₀.1
        have hopen : IsOpen {y : U | y.1 ∈ e₀.baseSet} :=
          e₀.open_baseSet.preimage continuous_subtypeVal
        have hmem : y₀ ∈ {y : U | y.1 ∈ e₀.baseSet} := mem_baseSet_trivializationAt ℂ L y₀.1
        have hev : φ =ᶠ[nhds y₀] fun y : U => (e₀ ⟨y.1, t.toSection y⟩).2 * ((e₀ ⟨y.1, s.toSection y⟩).2)⁻¹ := by
          filter_upwards [hopen.mem_nhds hmem] with y hy
          have hlin := congrArg (e₀.continuousLinearEquivAt ℂ y.1 hy) (ht_eq y)
          rw [map_smul, Bundle.Trivialization.continuousLinearEquivAt_apply] at hlin
          change (e₀ ⟨y.1, t.toSection y⟩).2 = φ y * (e₀ ⟨y.1, s.toSection y⟩).2 at hlin
          rw [← div_eq_mul_inv]
          exact (eq_div_iff (hcoord_ne y y₀.1 hy)).mpr hlin.symm
        have hnum : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun y : U => (e₀ ⟨y.1, t.toSection y⟩).2) y₀ :=
          (Bundle.contMDiffAt_totalSpace_iff.mp (t.contMDiff y₀)).2
        have hden : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun y : U => (e₀ ⟨y.1, s.toSection y⟩).2) y₀ :=
          (Bundle.contMDiffAt_totalSpace_iff.mp (s.contMDiff y₀)).2
        have hinv : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun y : U => ((e₀ ⟨y.1, s.toSection y⟩).2)⁻¹) y₀ :=
          ContDiffAt.comp_contMDiffAt (f := fun y : U => (e₀ ⟨y.1, s.toSection y⟩).2)
            (contDiffAt_inv ℂ (hcoord_ne y₀ y₀.1 hmem)) hden
        exact (hnum.mul hinv).congr_of_eventuallyEq hev
      have hφ_inv_smooth : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun y : U => (φ y)⁻¹) :=
        fun y => (contDiffAt_inv ℂ (hφ_ne y)).comp_contMDiffAt (hφ_smooth y)
      let gval := TauCeti.holomorphicStructureSheaf.ofContMDiff φ hφ_smooth
      let ginv := TauCeti.holomorphicStructureSheaf.ofContMDiff (fun y => (φ y)⁻¹) hφ_inv_smooth
      have hmul : gval * ginv = 1 := by
        apply TauCeti.holomorphicStructureSheaf.ext
        intro y
        rw [TauCeti.holomorphicStructureSheaf.mul_apply, TauCeti.holomorphicStructureSheaf.one_apply]
        dsimp only [gval, ginv]
        rw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply,
          TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
        exact mul_inv_cancel₀ (hφ_ne y)
      let uUnit : ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U))ˣ :=
        ⟨gval, ginv, hmul, (mul_comm ginv gval).trans hmul⟩
      refine ⟨Additive.ofMul uUnit, fun y => ?_⟩
      change t.toSection y = gval y • s.toSection y
      dsimp only [gval]
      rw [TauCeti.holomorphicStructureSheaf.ofContMDiff_apply]
      exact ht_eq y
    let A := AddCommGrpCat.of (ULift.{0} ℤ)
    let ZpreY := (Functor.const (Opens (TopCat.of Y))ᵒᵖ).obj A
    let ZpreX := (Functor.const (Opens (TopCat.of X))ᵒᵖ).obj A
    let constY (U : Opens Y) (n : ℤ) : ZY.obj.obj (op U) :=
      ZY.obj.map (Limits.terminal.from U).op
        (((constantSheafAdj JY AddCommGrpCat.{0} Limits.terminalIsTerminal).unit.app A)
          (ULift.up n))
    let constX (V : Opens X) (n : ℤ) : ZX.obj.obj (op V) :=
      ZX.obj.map (Limits.terminal.from V).op
        (((constantSheafAdj JX AddCommGrpCat.{0} Limits.terminalIsTerminal).unit.app A)
          (ULift.up n))
    have constY_eq_toSheafify : ∀ (U : Opens Y) (n : ℤ),
        constY U n = (toSheafify JY ZpreY).app (op U) (ULift.up n) := by
      intro U n
      dsimp only [constY]
      have hunit : (constantSheafAdj JY AddCommGrpCat.{0} Limits.terminalIsTerminal).unit.app A =
          (toSheafify JY ZpreY).app (op (⊤_ (Opens (TopCat.of Y)))) := by
        simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
          sheafificationAdjunction_unit_app]
        rfl
      rw [hunit]
      have hη := congrArg
        (fun m : A ⟶ ZY.obj.obj (op U) => m (ULift.up n))
        ((toSheafify JY ZpreY).naturality (Limits.terminal.from U).op)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hη
      exact hη.symm
    have constX_eq_toSheafify : ∀ (V : Opens X) (n : ℤ),
        constX V n = (toSheafify JX ZpreX).app (op V) (ULift.up n) := by
      intro V n
      dsimp only [constX]
      have hunit : (constantSheafAdj JX AddCommGrpCat.{0} Limits.terminalIsTerminal).unit.app A =
          (toSheafify JX ZpreX).app (op (⊤_ (Opens (TopCat.of X)))) := by
        simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
          sheafificationAdjunction_unit_app]
        rfl
      rw [hunit]
      have hη := congrArg
        (fun m : A ⟶ ZX.obj.obj (op V) => m (ULift.up n))
        ((toSheafify JX ZpreX).naturality (Limits.terminal.from V).op)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hη
      exact hη.symm
    have constY_zsmul : ∀ (U : Opens Y) (n : ℤ), n • constY U 1 = constY U n := by
      intro U n
      dsimp only [constY]
      rw [← map_zsmul]
      congr 1
      exact (map_zsmul
        ((constantSheafAdj JY AddCommGrpCat.{0} Limits.terminalIsTerminal).unit.app A).hom
        n (ULift.up (1 : ℤ))).symm.trans (congrArg _ (ULift.ext (by simp)))
    have constX_zsmul : ∀ (V : Opens X) (n : ℤ), n • constX V 1 = constX V n := by
      intro V n
      dsimp only [constX]
      rw [← map_zsmul]
      congr 1
      exact (map_zsmul
        ((constantSheafAdj JX AddCommGrpCat.{0} Limits.terminalIsTerminal).unit.app A).hom
        n (ULift.up (1 : ℤ))).symm.trans (congrArg _ (ULift.ext (by simp)))
    have constY_injective_of_mem : ∀ {U : Opens Y} {y : Y}, y ∈ U →
        ∀ {n m : ℤ}, constY U n = constY U m → n = m := by
      intro U y hy n m h
      rw [constY_eq_toSheafify, constY_eq_toSheafify] at h
      have hf := congrArg ((exponentialSequence d Y).f.hom.app (op U)) h
      rw [exponentialSequence_f_on_constant d Y U ⟨n⟩,
        exponentialSequence_f_on_constant d Y U ⟨m⟩] at hf
      have hpt := congrArg (fun g : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y).obj.obj (op U) =>
        g ⟨y, hy⟩) hf
      rw [TauCeti.holomorphicStructureSheaf.algebraMap_apply,
        TauCeti.holomorphicStructureSheaf.algebraMap_apply] at hpt
      exact Int.cast_injective hpt
    have constY_locally : ∀ {U : Opens Y} (z : ZY.obj.obj (op U)) {y : Y}, y ∈ U →
        ∃ (V : Opens Y) (hVU : V ≤ U) (_ : y ∈ V) (n : ℤ),
          ZY.obj.map (homOfLE hVU).op z = constY V n := by
      intro U z y hy
      have hηIso : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
          (toSheafify JY ZpreY)) :=
        TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{0} ZpreY
      have hsurj : Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (toSheafify JY ZpreY)) :=
        (ConcreteCategory.bijective_of_isIso _).2
      obtain ⟨g, hg⟩ := hsurj (TopCat.Presheaf.germ ZY.obj U y hy z)
      obtain ⟨W, hyW, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq ZpreY g
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply] at hg
      obtain ⟨V, hyV, iV_W, iV_U, heq⟩ :=
        TopCat.Presheaf.germ_eq ZY.obj y hyW hy _ _ hg
      refine ⟨V, iV_U.le, hyV, n.down, ?_⟩
      have hres : ZY.obj.map iV_W.op ((toSheafify JY ZpreY).app (op W) n) =
          (toSheafify JY ZpreY).app (op V) n := by
        have hη := congrArg
          (fun m : A ⟶ ZY.obj.obj (op V) => m n)
          ((toSheafify JY ZpreY).naturality iV_W.op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hη
        exact hη.symm
      rw [constY_eq_toSheafify]
      exact heq.symm.trans hres
    have αDirect_const : ∀ (U : Opens Y) (n : ℤ),
        αDirect.hom.app (op U) (constY U n) = constX ((Opens.map fTop).obj U) n := by
      intro U n
      let adjYtop := constantSheafAdj JY AddCommGrpCat.{0} Limits.isTerminalTop
      let adjXtop := constantSheafAdj JX AddCommGrpCat.{0} Limits.isTerminalTop
      have htop_hom : (adjYtop.comp adj).homEquiv A ZX α.hom = adjXtop.unit.app A :=
        Adjunction.homEquiv_leftAdjointUniq_hom_app (adjYtop.comp adj) adjXtop A
      have htop_eq : adjYtop.unit.app A ≫ αDirect.hom.app (op (⊤ : Opens Y)) =
          adjXtop.unit.app A := by
        change ((adjYtop.homEquiv A (fPush.obj ZX)) ((adj.homEquiv ZY ZX) α.hom)) =
          adjXtop.unit.app A at htop_hom
        rw [Adjunction.homEquiv_apply] at htop_hom
        exact htop_hom
      have hunitY : adjYtop.unit.app A = (toSheafify JY ZpreY).app (op (⊤ : Opens Y)) := by
        simp only [adjYtop, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
          sheafificationAdjunction_unit_app]
        rfl
      have hunitX : adjXtop.unit.app A = (toSheafify JX ZpreX).app (op (⊤ : Opens X)) := by
        simp only [adjXtop, constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj,
          sheafificationAdjunction_unit_app]
        rfl
      rw [constY_eq_toSheafify, constX_eq_toSheafify]
      have hshiftY : (toSheafify JY ZpreY).app (op U) (ULift.up n) =
          ZY.obj.map (Limits.isTerminalTop.from U).op
            ((toSheafify JY ZpreY).app (op (⊤ : Opens Y)) (ULift.up n)) := by
        have hη := congrArg
          (fun m : A ⟶ ZY.obj.obj (op U) => m (ULift.up n))
          ((toSheafify JY ZpreY).naturality (Limits.isTerminalTop.from U).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hη
        exact hη
      have hshiftX : (toSheafify JX ZpreX).app (op ((Opens.map fTop).obj U)) (ULift.up n) =
          ZX.obj.map ((Opens.map fTop).map (Limits.isTerminalTop.from U)).op
            ((toSheafify JX ZpreX).app (op (⊤ : Opens X)) (ULift.up n)) := by
        have hη := congrArg
          (fun m : A ⟶ ZX.obj.obj (op ((Opens.map fTop).obj U)) => m (ULift.up n))
          ((toSheafify JX ZpreX).naturality ((Opens.map fTop).map (Limits.isTerminalTop.from U)).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hη
        exact hη
      rw [hshiftY, hshiftX]
      have hnat : αDirect.hom.app (op U)
            (ZY.obj.map (Limits.isTerminalTop.from U).op
              ((toSheafify JY ZpreY).app (op (⊤ : Opens Y)) (ULift.up n))) =
          ZX.obj.map ((Opens.map fTop).map (Limits.isTerminalTop.from U)).op
            (αDirect.hom.app (op (⊤ : Opens Y))
              ((toSheafify JY ZpreY).app (op (⊤ : Opens Y)) (ULift.up n))) := by
        have h := congrArg
          (fun m : ZY.obj.obj (op (⊤ : Opens Y)) ⟶ ZX.obj.obj (op ((Opens.map fTop).obj U)) =>
            m ((toSheafify JY ZpreY).app (op (⊤ : Opens Y)) (ULift.up n)))
          (αDirect.hom.naturality (Limits.isTerminalTop.from U).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
        exact h
      have htop_pt := congrArg (fun m : A ⟶ ZX.obj.obj (op (⊤ : Opens X)) => m (ULift.up n)) htop_eq
      rw [ConcreteCategory.comp_apply, hunitY, hunitX] at htop_pt
      exact hnat.trans
        (congrArg (ZX.obj.map ((Opens.map fTop).map (Limits.isTerminalTop.from U)).op) htop_pt)
    have F_f_injective : ∀ (U : Opens Y), Function.Injective (F.f.hom.app (op U)) := by
      intro U
      let ev : Sheaf JY AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
        sheafToPresheaf JY AddCommGrpCat.{0} ⋙
          (evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat.{0}).obj (op U)
      have : Mono F.f := hY.mono_f
      have hmono : Mono (ev.map F.f) := inferInstance
      exact (AddCommGrpCat.mono_iff_injective (F.f.hom.app (op U))).mp hmono
    have F_exact_sections : ∀ (U : Opens Y) (ξ : F.X.obj.obj (op U)),
        F.g.hom.app (op U) ξ = 0 → ∃ u, F.f.hom.app (op U) u = ξ := by
      intro U ξ hξ
      let ev : Sheaf JY AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} :=
        sheafToPresheaf JY AddCommGrpCat.{0} ⋙
          (evaluation (Opens (TopCat.of Y))ᵒᵖ AddCommGrpCat.{0}).obj (op U)
      have hc : IsLimit (Fork.ofι (ev.map F.f)
          (by simp only [← ev.map_comp, F.zero, Functor.map_zero, comp_zero]) : Fork (ev.map F.g) 0) :=
        (isLimitMapConeForkEquiv' ev F.zero).toFun (isLimitOfPreserves ev hY.fIsKernel)
      let φhom : ULift.{0} ℤ →+ F.X.obj.obj (op U) :=
        AddMonoidHom.mk' (fun n => n.down • ξ) (fun a b => add_zsmul ξ a.down b.down)
      let φ : A ⟶ F.X.obj.obj (op U) := AddCommGrpCat.ofHom φhom
      have hφ0 : φ ≫ ev.map F.g = 0 := by
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro n
        change F.g.hom.app (op U) (n.down • ξ) = 0
        rw [map_zsmul, hξ, smul_zero]
      let c : Fork (ev.map F.g) 0 :=
        Fork.ofι φ (by rw [hφ0, comp_zero])
      let l : A ⟶ SY.X₁.obj.obj (op U) := hc.lift c
      refine ⟨l (ULift.up 1), ?_⟩
      have hfac := congrArg (fun m : A ⟶ F.X.obj.obj (op U) => m (ULift.up 1))
        (hc.fac c WalkingParallelPair.zero)
      rw [ConcreteCategory.comp_apply] at hfac
      exact hfac.trans (one_zsmul ξ)
    -- Local compatibility relation characterizing `ψ`
    let Rel (U : Opens Y) (ξ : F.X.obj.obj (op U))
        (η : F'.X.obj.obj (op ((Opens.map fTop).obj U))) : Prop :=
      ∀ y : Y, y ∈ U →
        ∃ (V : Opens Y) (hVU : V ≤ U) (_ : y ∈ V) (s : LocalFrame d Y L V) (n : ℤ)
          (u : SY.X₁.obj.obj (op V)),
          F.X.obj.map (homOfLE hVU).op ξ = F.f.hom.app (op V) u + n • F.frameSection V s ∧
          F'.X.obj.map ((Opens.map fTop).map (homOfLE hVU)).op η =
            F'.f.hom.app (op ((Opens.map fTop).obj V)) (uDirect.hom.app (op V) u) +
              n • F'.frameSection ((Opens.map fTop).obj V) (pullFrame V s)
    -- Step A: On a single open `W` containing a point `y`, two frame representations of the same
    -- section `ξ` yield the same image in `F'.X(f⁻¹ W)`.
    have rep_unique : ∀ (W : Opens Y) (y : Y), y ∈ W →
        ∀ (s₁ s₂ : LocalFrame d Y L W) (n₁ n₂ : ℤ) (u₁ u₂ : SY.X₁.obj.obj (op W)),
          F.f.hom.app (op W) u₁ + n₁ • F.frameSection W s₁ =
            F.f.hom.app (op W) u₂ + n₂ • F.frameSection W s₂ →
          F'.f.hom.app (op ((Opens.map fTop).obj W)) (uDirect.hom.app (op W) u₁) +
              n₁ • F'.frameSection ((Opens.map fTop).obj W) (pullFrame W s₁) =
            F'.f.hom.app (op ((Opens.map fTop).obj W)) (uDirect.hom.app (op W) u₂) +
              n₂ • F'.frameSection ((Opens.map fTop).obj W) (pullFrame W s₂) := by
      intro W y hyW s₁ s₂ n₁ n₂ u₁ u₂ heq
      have hfg0 : ∀ u, F.g.hom.app (op W) (F.f.hom.app (op W) u) = 0 := by
        intro u
        have hz := congrArg (fun m : SY.X₁ ⟶ ZY => m.hom.app (op W) u) F.zero
        rw [← ConcreteCategory.comp_apply]
        exact hz
      have hn : n₁ = n₂ := by
        have hg := congrArg (F.g.hom.app (op W)) heq
        rw [map_add, map_add, map_zsmul, map_zsmul, hfg0 u₁, hfg0 u₂, zero_add, zero_add] at hg
        rw [F.degree_one W s₁, F.degree_one W s₂] at hg
        change n₁ • constY W 1 = n₂ • constY W 1 at hg
        rw [constY_zsmul, constY_zsmul] at hg
        exact constY_injective_of_mem hyW hg
      subst hn
      obtain ⟨v, hv⟩ := frame_ratio W s₁ s₂
      have hscaleY : F.frameSection W s₂ = F.f.hom.app (op W) v + F.frameSection W s₁ :=
        F.scale_frame W s₁ s₂ v hv
      have hscaleX :
          F'.frameSection ((Opens.map fTop).obj W) (pullFrame W s₂) =
            F'.f.hom.app (op ((Opens.map fTop).obj W)) (uDirect.hom.app (op W) v) +
              F'.frameSection ((Opens.map fTop).obj W) (pullFrame W s₁) := by
        apply F'.scale_frame ((Opens.map fTop).obj W) (pullFrame W s₁) (pullFrame W s₂)
          (uDirect.hom.app (op W) v)
        intro x
        rw [uDirect_val W v x]
        exact hv ⟨f x.1, x.2⟩
      rw [hscaleY, smul_add, ← add_assoc] at heq
      have hrhs : F.f.hom.app (op W) u₂ + n₁ • F.f.hom.app (op W) v =
          F.f.hom.app (op W) (u₂ + n₁ • v) := by
        rw [map_add, map_zsmul]
      rw [hrhs] at heq
      have hu : u₁ = u₂ + n₁ • v := F_f_injective W (add_right_cancel heq)
      rw [hu, hscaleX, map_add, map_zsmul, map_add, map_zsmul, smul_add, add_assoc]
    -- Helper: restricting a local representation from `V` to `W ≤ V`
    have rep_restrict : ∀ {V W : Opens Y} (hWV : W ≤ V) (s : LocalFrame d Y L V) (n : ℤ)
        (u : SY.X₁.obj.obj (op V)),
        F.X.obj.map (homOfLE hWV).op (F.f.hom.app (op V) u + n • F.frameSection V s) =
          F.f.hom.app (op W) (SY.X₁.obj.map (homOfLE hWV).op u) +
            n • F.frameSection W (restrictFrame hWV s) ∧
        F'.X.obj.map ((Opens.map fTop).map (homOfLE hWV)).op
            (F'.f.hom.app (op ((Opens.map fTop).obj V)) (uDirect.hom.app (op V) u) +
              n • F'.frameSection ((Opens.map fTop).obj V) (pullFrame V s)) =
          F'.f.hom.app (op ((Opens.map fTop).obj W))
            (uDirect.hom.app (op W) (SY.X₁.obj.map (homOfLE hWV).op u)) +
            n • F'.frameSection ((Opens.map fTop).obj W) (pullFrame W (restrictFrame hWV s)) := by
      intro V W hWV s n u
      constructor
      · rw [map_add, map_zsmul, F.restrict_frame V W hWV s (restrictFrame hWV s) (fun _ => rfl)]
        have hnat := congrArg (fun m : SY.X₁.obj.obj (op V) ⟶ F.X.obj.obj (op W) => m u)
          (F.f.hom.naturality (homOfLE hWV).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        rw [hnat]
      · have hresF' : F'.X.obj.map ((Opens.map fTop).map (homOfLE hWV)).op
            (F'.frameSection ((Opens.map fTop).obj V) (pullFrame V s)) =
            F'.frameSection ((Opens.map fTop).obj W) (pullFrame W (restrictFrame hWV s)) :=
          F'.restrict_frame ((Opens.map fTop).obj V) ((Opens.map fTop).obj W)
            ((Opens.map fTop).map (homOfLE hWV)).le (pullFrame V s)
            (pullFrame W (restrictFrame hWV s)) (fun _ => rfl)
        rw [map_add, map_zsmul, hresF']
        have hnatF' := congrArg
          (fun m : SX.X₁.obj.obj (op ((Opens.map fTop).obj V)) ⟶
            F'.X.obj.obj (op ((Opens.map fTop).obj W)) => m (uDirect.hom.app (op V) u))
          (F'.f.hom.naturality ((Opens.map fTop).map (homOfLE hWV)).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatF'
        have hnatU : uDirect.hom.app (op W) (SY.X₁.obj.map (homOfLE hWV).op u) =
            SX.X₁.obj.map ((Opens.map fTop).map (homOfLE hWV)).op (uDirect.hom.app (op V) u) := by
          have h := congrArg
            (fun m : SY.X₁.obj.obj (op V) ⟶ SX.X₁.obj.obj (op ((Opens.map fTop).obj W)) => m u)
            (uDirect.hom.naturality (homOfLE hWV).op)
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
          exact h
        rw [← hnatF', ← hnatU]
    -- Step B: Uniqueness of `η` satisfying `Rel U ξ η`
    have Rel_unique : ∀ (U : Opens Y) (ξ : F.X.obj.obj (op U))
        (η₁ η₂ : F'.X.obj.obj (op ((Opens.map fTop).obj U))),
        Rel U ξ η₁ → Rel U ξ η₂ → η₁ = η₂ := by
      intro U ξ η₁ η₂ h₁ h₂
      have hpair : ∀ y : U,
          ∃ (W : Opens Y) (hWU : W ≤ U) (_ : y.1 ∈ W),
            F'.X.obj.map ((Opens.map fTop).map (homOfLE hWU)).op η₁ =
              F'.X.obj.map ((Opens.map fTop).map (homOfLE hWU)).op η₂ := by
        intro y
        obtain ⟨V₁, hV₁U, hyV₁, s₁, n₁, u₁, hξ₁, hη₁⟩ := h₁ y.1 y.2
        obtain ⟨V₂, hV₂U, hyV₂, s₂, n₂, u₂, hξ₂, hη₂⟩ := h₂ y.1 y.2
        let W : Opens Y := V₁ ⊓ V₂
        have hWV₁ : W ≤ V₁ := inf_le_left
        have hWV₂ : W ≤ V₂ := inf_le_right
        have hWU : W ≤ U := le_trans hWV₁ hV₁U
        have hyW : y.1 ∈ W := ⟨hyV₁, hyV₂⟩
        refine ⟨W, hWU, hyW, ?_⟩
        have hresξ₁ : F.X.obj.map (homOfLE hWU).op ξ =
            F.f.hom.app (op W) (SY.X₁.obj.map (homOfLE hWV₁).op u₁) +
              n₁ • F.frameSection W (restrictFrame hWV₁ s₁) := by
          have hcomp : (homOfLE hWU : W ⟶ U) = homOfLE hWV₁ ≫ homOfLE hV₁U := rfl
          rw [hcomp, op_comp, F.X.obj.map_comp, ConcreteCategory.comp_apply, hξ₁]
          exact (rep_restrict hWV₁ s₁ n₁ u₁).1
        have hresξ₂ : F.X.obj.map (homOfLE hWU).op ξ =
            F.f.hom.app (op W) (SY.X₁.obj.map (homOfLE hWV₂).op u₂) +
              n₂ • F.frameSection W (restrictFrame hWV₂ s₂) := by
          have hcomp : (homOfLE hWU : W ⟶ U) = homOfLE hWV₂ ≫ homOfLE hV₂U := rfl
          rw [hcomp, op_comp, F.X.obj.map_comp, ConcreteCategory.comp_apply, hξ₂]
          exact (rep_restrict hWV₂ s₂ n₂ u₂).1
        have hresη₁ : F'.X.obj.map ((Opens.map fTop).map (homOfLE hWU)).op η₁ =
            F'.f.hom.app (op ((Opens.map fTop).obj W))
              (uDirect.hom.app (op W) (SY.X₁.obj.map (homOfLE hWV₁).op u₁)) +
              n₁ • F'.frameSection ((Opens.map fTop).obj W) (pullFrame W (restrictFrame hWV₁ s₁)) := by
          have hcomp : ((Opens.map fTop).map (homOfLE hWU)) =
              (Opens.map fTop).map (homOfLE hWV₁) ≫ (Opens.map fTop).map (homOfLE hV₁U) := rfl
          rw [hcomp, op_comp, F'.X.obj.map_comp, ConcreteCategory.comp_apply, hη₁]
          exact (rep_restrict hWV₁ s₁ n₁ u₁).2
        have hresη₂ : F'.X.obj.map ((Opens.map fTop).map (homOfLE hWU)).op η₂ =
            F'.f.hom.app (op ((Opens.map fTop).obj W))
              (uDirect.hom.app (op W) (SY.X₁.obj.map (homOfLE hWV₂).op u₂)) +
              n₂ • F'.frameSection ((Opens.map fTop).obj W) (pullFrame W (restrictFrame hWV₂ s₂)) := by
          have hcomp : ((Opens.map fTop).map (homOfLE hWU)) =
              (Opens.map fTop).map (homOfLE hWV₂) ≫ (Opens.map fTop).map (homOfLE hV₂U) := rfl
          rw [hcomp, op_comp, F'.X.obj.map_comp, ConcreteCategory.comp_apply, hη₂]
          exact (rep_restrict hWV₂ s₂ n₂ u₂).2
        rw [hresη₁, hresη₂]
        exact rep_unique W y.1 hyW _ _ _ _ _ _ (hresξ₁.symm.trans hresξ₂)
      classical
      let W : U → Opens Y := fun y => Classical.choose (hpair y)
      let hWU : ∀ y : U, W y ≤ U := fun y => Classical.choose (Classical.choose_spec (hpair y))
      let hyW : ∀ y : U, y.1 ∈ W y := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hpair y)))
      let heqW : ∀ y : U,
          F'.X.obj.map ((Opens.map fTop).map (homOfLE (hWU y))).op η₁ =
            F'.X.obj.map ((Opens.map fTop).map (homOfLE (hWU y))).op η₂ := fun y =>
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpair y)))
      apply TopCat.Sheaf.eq_of_locally_eq' F'.X
        (fun y : U => (Opens.map fTop).obj (W y)) ((Opens.map fTop).obj U)
        (fun y : U => (Opens.map fTop).map (homOfLE (hWU y)))
      · intro x hx
        exact Opens.mem_iSup.mpr ⟨⟨f x, hx⟩, hyW ⟨f x, hx⟩⟩
      · exact heqW
    -- Step C: Existence of `η` satisfying `Rel U ξ η`
    have Rel_exists : ∀ (U : Opens Y) (ξ : F.X.obj.obj (op U)),
        ∃ η, Rel U ξ η := by
      intro U ξ
      have hloc : ∀ y : U,
          ∃ (V : Opens Y) (hVU : V ≤ U) (_ : y.1 ∈ V) (s : LocalFrame d Y L V) (n : ℤ)
            (u : SY.X₁.obj.obj (op V)),
            F.X.obj.map (homOfLE hVU).op ξ = F.f.hom.app (op V) u + n • F.frameSection V s := by
        intro y
        obtain ⟨V₁, hV₁U, hyV₁, ⟨s₁⟩⟩ := frame_exists_around U y.1 y.2
        let ξ₁ := F.X.obj.map (homOfLE hV₁U).op ξ
        obtain ⟨V, hVV₁, hyV, n, hn⟩ := constY_locally (F.g.hom.app (op V₁) ξ₁) hyV₁
        have hVU : V ≤ U := le_trans hVV₁ hV₁U
        let s := restrictFrame hVV₁ s₁
        let ξV := F.X.obj.map (homOfLE hVU).op ξ
        have hgξV : F.g.hom.app (op V) ξV = constY V n := by
          have hcomp : (homOfLE hVU : V ⟶ U) = homOfLE hVV₁ ≫ homOfLE hV₁U := rfl
          have hnat := congrArg (fun m : F.X.obj.obj (op V₁) ⟶ ZY.obj.obj (op V) => m ξ₁)
            (F.g.hom.naturality (homOfLE hVV₁).op)
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
          dsimp only [ξV, ξ₁]
          rw [hcomp, op_comp, F.X.obj.map_comp, ConcreteCategory.comp_apply, hnat]
          exact hn
        have hker : F.g.hom.app (op V) (ξV - n • F.frameSection V s) = 0 := by
          rw [map_sub, map_zsmul, hgξV, F.degree_one V s]
          change constY V n - n • constY V 1 = 0
          rw [constY_zsmul, sub_self]
        obtain ⟨u, hu⟩ := F_exact_sections V (ξV - n • F.frameSection V s) hker
        refine ⟨V, hVU, hyV, s, n, u, ?_⟩
        exact (eq_add_of_sub_eq hu.symm)
      classical
      let V : U → Opens Y := fun y => Classical.choose (hloc y)
      let hVU : ∀ y : U, V y ≤ U := fun y => Classical.choose (Classical.choose_spec (hloc y))
      let hyV : ∀ y : U, y.1 ∈ V y := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc y)))
      let s : ∀ y : U, LocalFrame d Y L (V y) := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc y))))
      let n : U → ℤ := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc y)))))
      let u : ∀ y : U, SY.X₁.obj.obj (op (V y)) := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc y))))))
      let hξV : ∀ y : U,
          F.X.obj.map (homOfLE (hVU y)).op ξ = F.f.hom.app (op (V y)) (u y) + n y • F.frameSection (V y) (s y) := fun y =>
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc y))))))
      let sf : ∀ y : U, F'.X.obj.obj (op ((Opens.map fTop).obj (V y))) := fun y =>
        F'.f.hom.app (op ((Opens.map fTop).obj (V y))) (uDirect.hom.app (op (V y)) (u y)) +
          n y • F'.frameSection ((Opens.map fTop).obj (V y)) (pullFrame (V y) (s y))
      have hcompat : TopCat.Presheaf.IsCompatible F'.X.obj (fun y : U => (Opens.map fTop).obj (V y)) sf := by
        intro y₁ y₂
        let W : Opens Y := V y₁ ⊓ V y₂
        have hW₁ : W ≤ V y₁ := inf_le_left
        have hW₂ : W ≤ V y₂ := inf_le_right
        have hWU : W ≤ U := le_trans hW₁ (hVU y₁)
        have hRel_of : ∀ (y : U) (hWy : W ≤ V y),
            Rel W (F.X.obj.map (homOfLE hWU).op ξ)
              (F'.X.obj.map ((Opens.map fTop).map (homOfLE hWy)).op (sf y)) := by
          intro y hWy z hz
          refine ⟨W, le_refl W, hz, restrictFrame hWy (s y), n y,
            SY.X₁.obj.map (homOfLE hWy).op (u y), ?_, ?_⟩
          · have hid : (homOfLE (le_refl W) : W ⟶ W).op = 𝟙 (op W) := rfl
            have hcomp : (homOfLE hWU : W ⟶ U) = homOfLE hWy ≫ homOfLE (hVU y) := rfl
            rw [hid, F.X.obj.map_id, ConcreteCategory.id_apply, hcomp, op_comp, F.X.obj.map_comp,
              ConcreteCategory.comp_apply, hξV y]
            exact (rep_restrict hWy (s y) (n y) (u y)).1
          · have hid : ((Opens.map fTop).map (homOfLE (le_refl W))).op =
                𝟙 (op ((Opens.map fTop).obj W)) := rfl
            rw [hid, F'.X.obj.map_id, ConcreteCategory.id_apply]
            exact (rep_restrict hWy (s y) (n y) (u y)).2
        exact Rel_unique W (F.X.obj.map (homOfLE hWU).op ξ) _ _
          (hRel_of y₁ hW₁) (hRel_of y₂ hW₂)
      obtain ⟨η, hη_glue, _⟩ := TopCat.Sheaf.existsUnique_gluing' F'.X
        (fun y : U => (Opens.map fTop).obj (V y)) ((Opens.map fTop).obj U)
        (fun y : U => (Opens.map fTop).map (homOfLE (hVU y)))
        (fun x hx => Opens.mem_iSup.mpr ⟨⟨f x, hx⟩, hyV ⟨f x, hx⟩⟩)
        sf hcompat
      refine ⟨η, fun y hy => ⟨V ⟨y, hy⟩, hVU ⟨y, hy⟩, hyV ⟨y, hy⟩, s ⟨y, hy⟩, n ⟨y, hy⟩, u ⟨y, hy⟩,
        hξV ⟨y, hy⟩, hη_glue ⟨y, hy⟩⟩⟩
    -- Step D: Assemble `ψ : F.X ⟶ fPush.obj F'.X`
    let ψFun (U : Opens Y) (ξ : F.X.obj.obj (op U)) :
        F'.X.obj.obj (op ((Opens.map fTop).obj U)) :=
      Classical.choose (Rel_exists U ξ)
    have ψSpec (U : Opens Y) (ξ : F.X.obj.obj (op U)) : Rel U ξ (ψFun U ξ) :=
      Classical.choose_spec (Rel_exists U ξ)
    have ψ_add : ∀ (U : Opens Y) (ξ₁ ξ₂ : F.X.obj.obj (op U)),
        ψFun U (ξ₁ + ξ₂) = ψFun U ξ₁ + ψFun U ξ₂ := by
      intro U ξ₁ ξ₂
      apply Rel_unique U (ξ₁ + ξ₂) _ _ (ψSpec U (ξ₁ + ξ₂))
      intro y hy
      obtain ⟨V₁, hV₁U, hyV₁, s₁, n₁, u₁, hξ₁, hη₁⟩ := ψSpec U ξ₁ y hy
      obtain ⟨V₂, hV₂U, hyV₂, s₂, n₂, u₂, hξ₂, hη₂⟩ := ψSpec U ξ₂ y hy
      let W : Opens Y := V₁ ⊓ V₂
      have hW₁ : W ≤ V₁ := inf_le_left
      have hW₂ : W ≤ V₂ := inf_le_right
      have hWU : W ≤ U := le_trans hW₁ hV₁U
      have hyW : y ∈ W := ⟨hyV₁, hyV₂⟩
      let s₁' := restrictFrame hW₁ s₁
      let s₂' := restrictFrame hW₂ s₂
      let u₁' : SY.X₁.obj.obj (op W) := SY.X₁.obj.map (homOfLE hW₁).op u₁
      let u₂' : SY.X₁.obj.obj (op W) := SY.X₁.obj.map (homOfLE hW₂).op u₂
      obtain ⟨v, hv⟩ := frame_ratio W s₁' s₂'
      have hscaleY : F.frameSection W s₂' = F.f.hom.app (op W) v + F.frameSection W s₁' :=
        F.scale_frame W s₁' s₂' v hv
      have hscaleX : F'.frameSection ((Opens.map fTop).obj W) (pullFrame W s₂') =
          F'.f.hom.app (op ((Opens.map fTop).obj W)) (uDirect.hom.app (op W) v) +
            F'.frameSection ((Opens.map fTop).obj W) (pullFrame W s₁') := by
        apply F'.scale_frame _ _ _ _ (fun x => by rw [uDirect_val W v x]; exact hv ⟨f x.1, x.2⟩)
      refine ⟨W, hWU, hyW, s₁', n₁ + n₂, u₁' + (u₂' + n₂ • v), ?_, ?_⟩
      · have hcomp₁ : (homOfLE hWU : W ⟶ U) = homOfLE hW₁ ≫ homOfLE hV₁U := rfl
        have hcomp₂ : (homOfLE hWU : W ⟶ U) = homOfLE hW₂ ≫ homOfLE hV₂U := rfl
        have h1 : F.X.obj.map (homOfLE hWU).op ξ₁ =
            F.f.hom.app (op W) u₁' + n₁ • F.frameSection W s₁' := by
          rw [hcomp₁, op_comp, F.X.obj.map_comp, ConcreteCategory.comp_apply, hξ₁]
          exact (rep_restrict hW₁ s₁ n₁ u₁).1
        have h2 : F.X.obj.map (homOfLE hWU).op ξ₂ =
            F.f.hom.app (op W) u₂' + n₂ • F.frameSection W s₂' := by
          rw [hcomp₂, op_comp, F.X.obj.map_comp, ConcreteCategory.comp_apply, hξ₂]
          exact (rep_restrict hW₂ s₂ n₂ u₂).1
        rw [map_add, h1, h2, hscaleY, smul_add, add_zsmul, map_add, map_add, map_zsmul]
        abel
      · have hcomp₁ : ((Opens.map fTop).map (homOfLE hWU)) =
            (Opens.map fTop).map (homOfLE hW₁) ≫ (Opens.map fTop).map (homOfLE hV₁U) := rfl
        have hcomp₂ : ((Opens.map fTop).map (homOfLE hWU)) =
            (Opens.map fTop).map (homOfLE hW₂) ≫ (Opens.map fTop).map (homOfLE hV₂U) := rfl
        have h1 : F'.X.obj.map ((Opens.map fTop).map (homOfLE hWU)).op (ψFun U ξ₁) =
            F'.f.hom.app (op ((Opens.map fTop).obj W)) (uDirect.hom.app (op W) u₁') +
              n₁ • F'.frameSection ((Opens.map fTop).obj W) (pullFrame W s₁') := by
          rw [hcomp₁, op_comp, F'.X.obj.map_comp, ConcreteCategory.comp_apply, hη₁]
          exact (rep_restrict hW₁ s₁ n₁ u₁).2
        have h2 : F'.X.obj.map ((Opens.map fTop).map (homOfLE hWU)).op (ψFun U ξ₂) =
            F'.f.hom.app (op ((Opens.map fTop).obj W)) (uDirect.hom.app (op W) u₂') +
              n₂ • F'.frameSection ((Opens.map fTop).obj W) (pullFrame W s₂') := by
          rw [hcomp₂, op_comp, F'.X.obj.map_comp, ConcreteCategory.comp_apply, hη₂]
          exact (rep_restrict hW₂ s₂ n₂ u₂).2
        rw [map_add, h1, h2, hscaleX]
        simp only [map_add, map_zsmul, smul_add, add_zsmul]
        abel
    let ψ : F.X ⟶ fPush.obj F'.X :=
      ⟨{ app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk' (ψFun U.unop) (ψ_add U.unop))
         naturality := fun U V i => by
           apply AddCommGrpCat.hom_ext
           apply AddMonoidHom.ext
           intro ξ
           change ψFun V.unop (F.X.obj.map i ξ) =
             F'.X.obj.map ((Opens.map fTop).map i.unop).op (ψFun U.unop ξ)
           apply Rel_unique V.unop (F.X.obj.map i ξ) _ _ (ψSpec V.unop _)
           intro y hy
           obtain ⟨W, hWU, hyW, s, n, u, hξ, hη⟩ := ψSpec U.unop ξ y (i.unop.le hy)
           let W' : Opens Y := W ⊓ V.unop
           have hW'W : W' ≤ W := inf_le_left
           have hW'V : W' ≤ V.unop := inf_le_right
           refine ⟨W', hW'V, ⟨hyW, hy⟩, restrictFrame hW'W s, n,
             SY.X₁.obj.map (homOfLE hW'W).op u, ?_, ?_⟩
           · have hcomp : i ≫ (homOfLE hW'V).op = (homOfLE hWU).op ≫ (homOfLE hW'W).op := rfl
             rw [← ConcreteCategory.comp_apply, ← F.X.obj.map_comp, hcomp,
               F.X.obj.map_comp, ConcreteCategory.comp_apply, hξ]
             exact (rep_restrict hW'W s n u).1
           · have hcomp : ((Opens.map fTop).map i.unop).op ≫ ((Opens.map fTop).map (homOfLE hW'V)).op =
                 ((Opens.map fTop).map (homOfLE hWU)).op ≫ ((Opens.map fTop).map (homOfLE hW'W)).op := rfl
             rw [← ConcreteCategory.comp_apply, ← F'.X.obj.map_comp, hcomp,
               F'.X.obj.map_comp, ConcreteCategory.comp_apply, hη]
             exact (rep_restrict hW'W s n u).2 }⟩
    refine ⟨ψ, ?_, ?_⟩
    · apply Sheaf.hom_ext
      ext U u
      change ψFun U.unop (F.f.hom.app U u) =
        F'.f.hom.app (op ((Opens.map fTop).obj U.unop)) (uDirect.hom.app U u)
      apply Rel_unique U.unop (F.f.hom.app U u) _ _ (ψSpec U.unop _)
      intro y hy
      obtain ⟨V, hVU, hyV, ⟨s⟩⟩ := frame_exists_around U.unop y hy
      refine ⟨V, hVU, hyV, s, 0, SY.X₁.obj.map (homOfLE hVU).op u, ?_, ?_⟩
      · rw [zero_smul, add_zero]
        have hnat := congrArg (fun m : SY.X₁.obj.obj U ⟶ F.X.obj.obj (op V) => m u)
          (F.f.hom.naturality (homOfLE hVU).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnat
        exact hnat.symm
      · rw [zero_smul, add_zero]
        have hnatF' := congrArg
          (fun m : SX.X₁.obj.obj (op ((Opens.map fTop).obj U.unop)) ⟶
            F'.X.obj.obj (op ((Opens.map fTop).obj V)) => m (uDirect.hom.app U u))
          (F'.f.hom.naturality ((Opens.map fTop).map (homOfLE hVU)).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatF'
        have hnatU : uDirect.hom.app (op V) (SY.X₁.obj.map (homOfLE hVU).op u) =
            SX.X₁.obj.map ((Opens.map fTop).map (homOfLE hVU)).op (uDirect.hom.app U u) := by
          have h := congrArg
            (fun m : SY.X₁.obj.obj U ⟶ SX.X₁.obj.obj (op ((Opens.map fTop).obj V)) => m u)
            (uDirect.hom.naturality (homOfLE hVU).op)
          rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
          exact h
        exact hnatF'.symm.trans (congrArg _ hnatU.symm)
    · apply Sheaf.hom_ext
      ext U ξ
      change F'.g.hom.app (op ((Opens.map fTop).obj U.unop)) (ψFun U.unop ξ) =
        αDirect.hom.app U (F.g.hom.app U ξ)
      have hloc := ψSpec U.unop ξ
      classical
      let V : U.unop → Opens Y := fun y => Classical.choose (hloc y.1 y.2)
      let hVU : ∀ y : U.unop, V y ≤ U.unop := fun y =>
        Classical.choose (Classical.choose_spec (hloc y.1 y.2))
      let hyV : ∀ y : U.unop, y.1 ∈ V y := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc y.1 y.2)))
      let s : ∀ y : U.unop, LocalFrame d Y L (V y) := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc y.1 y.2))))
      let n : U.unop → ℤ := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc y.1 y.2)))))
      let u : ∀ y : U.unop, SY.X₁.obj.obj (op (V y)) := fun y =>
        Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc y.1 y.2))))))
      let hspec : ∀ y : U.unop,
          F.X.obj.map (homOfLE (hVU y)).op ξ = F.f.hom.app (op (V y)) (u y) + n y • F.frameSection (V y) (s y) ∧
          F'.X.obj.map ((Opens.map fTop).map (homOfLE (hVU y))).op (ψFun U.unop ξ) =
            F'.f.hom.app (op ((Opens.map fTop).obj (V y))) (uDirect.hom.app (op (V y)) (u y)) +
              n y • F'.frameSection ((Opens.map fTop).obj (V y)) (pullFrame (V y) (s y)) := fun y =>
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc y.1 y.2))))))
      apply TopCat.Sheaf.eq_of_locally_eq' ZX
        (fun y : U.unop => (Opens.map fTop).obj (V y)) ((Opens.map fTop).obj U.unop)
        (fun y : U.unop => (Opens.map fTop).map (homOfLE (hVU y)))
        (fun x hx => Opens.mem_iSup.mpr ⟨⟨f x, hx⟩, hyV ⟨f x, hx⟩⟩)
      intro y
      have hnatF'g := congrArg
        (fun m : F'.X.obj.obj (op ((Opens.map fTop).obj U.unop)) ⟶
          ZX.obj.obj (op ((Opens.map fTop).obj (V y))) => m (ψFun U.unop ξ))
        (F'.g.hom.naturality ((Opens.map fTop).map (homOfLE (hVU y))).op)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatF'g
      have hnatα : αDirect.hom.app (op (V y)) (ZY.obj.map (homOfLE (hVU y)).op (F.g.hom.app U ξ)) =
          ZX.obj.map ((Opens.map fTop).map (homOfLE (hVU y))).op (αDirect.hom.app U (F.g.hom.app U ξ)) := by
        have h := congrArg
          (fun m : ZY.obj.obj U ⟶ ZX.obj.obj (op ((Opens.map fTop).obj (V y))) =>
            m (F.g.hom.app U ξ))
          (αDirect.hom.naturality (homOfLE (hVU y)).op)
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
        exact h
      have hnatFg := congrArg
        (fun m : F.X.obj.obj U ⟶ ZY.obj.obj (op (V y)) => m ξ)
        (F.g.hom.naturality (homOfLE (hVU y)).op)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hnatFg
      have hfgY0 : F.g.hom.app (op (V y)) (F.f.hom.app (op (V y)) (u y)) = 0 := by
        have hz := congrArg (fun m : SY.X₁ ⟶ ZY => m.hom.app (op (V y)) (u y)) F.zero
        rw [← ConcreteCategory.comp_apply]
        exact hz
      have hfgX0 : F'.g.hom.app (op ((Opens.map fTop).obj (V y)))
          (F'.f.hom.app (op ((Opens.map fTop).obj (V y))) (uDirect.hom.app (op (V y)) (u y))) = 0 := by
        have hz := congrArg
          (fun m : SX.X₁ ⟶ ZX => m.hom.app (op ((Opens.map fTop).obj (V y)))
            (uDirect.hom.app (op (V y)) (u y))) F'.zero
        rw [← ConcreteCategory.comp_apply]
        exact hz
      rw [← hnatF'g, (hspec y).2, map_add, map_zsmul, hfgX0, zero_add, F'.degree_one]
      rw [← hnatα, ← hnatFg, (hspec y).1, map_add, map_zsmul, hfgY0, zero_add, F.degree_one]
      change n y • constX ((Opens.map fTop).obj (V y)) 1 =
        αDirect.hom.app (op (V y)) (n y • constY (V y) 1)
      rw [constX_zsmul, constY_zsmul, αDirect_const]
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hψ
  let τ₂ : P.obj F.X ⟶ F'.X := (adj.homEquiv F.X F'.X).symm ψ
  have comm₁₂ : uPull ≫ SX.f = SP.f ≫ τ₂ := by
    have h1 : (adj.homEquiv _ _).symm (F.f ≫ ψ) = P.map F.f ≫ τ₂ :=
      adj.homEquiv_naturality_left_symm F.f ψ
    have h2 : (adj.homEquiv _ _).symm (uDirect ≫ fPush.map F'.f) = uPull ≫ F'.f := by
      rw [adj.homEquiv_naturality_right_symm]
      simp [uDirect]
    exact h2.symm.trans ((congrArg (adj.homEquiv _ _).symm hψ₁.symm).trans h1)
  have comm₂₃ : τ₂ ≫ SX.g = SP.g ≫ α.hom := by
    have h1 : (adj.homEquiv _ _).symm (ψ ≫ fPush.map F'.g) = τ₂ ≫ F'.g :=
      adj.homEquiv_naturality_right_symm ψ F'.g
    have h2 : (adj.homEquiv _ _).symm (F.g ≫ αDirect) = P.map F.g ≫ α.hom := by
      rw [adj.homEquiv_naturality_left_symm]
      dsimp only [αDirect]
      rw [Equiv.symm_apply_apply]
    exact h1.symm.trans ((congrArg (adj.homEquiv _ _).symm hψ₂).trans h2)
  let φ : SP ⟶ SX := ShortComplex.homMk uPull τ₂ α.hom comm₁₂ comm₂₃
  have hnat := hP.extClass_naturality hX φ
  have hmap : hY.extClass.mapExactFunctor P = hP.extClass :=
    Ext.mapExactFunctor_extClass (F := P) hY
  rw [lineBundleClass_eq_extClass d Y L F, lineBundleClass_eq_extClass e X (⇑f *ᵖ L) F']
  change (((Ext.mk₀ α.inv).comp (hY.extClass.mapExactFunctor P) (zero_add 1)).comp
      (Ext.mk₀ uPull) (add_zero 1)) = hX.extClass
  rw [hmap]
  rw [Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ α.inv) hP.extClass (Ext.mk₀ uPull) (zero_add 1)]
  have hτ₁ : φ.τ₁ = uPull := rfl
  have hτ₃ : φ.τ₃ = α.hom := rfl
  rw [hτ₁, hτ₃] at hnat
  rw [hnat, Ext.mk₀_comp_mk₀_assoc, α.inv_hom_id, Ext.mk₀_id_comp]

end HodgeAtoms
