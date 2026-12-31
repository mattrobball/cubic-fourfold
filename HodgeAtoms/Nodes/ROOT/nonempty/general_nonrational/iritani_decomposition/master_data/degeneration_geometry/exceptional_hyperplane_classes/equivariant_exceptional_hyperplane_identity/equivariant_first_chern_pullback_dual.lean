module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.borel_associated_pullback_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_pullback_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.dual_bundle_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.paired_lines_first_chern_neg

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- Evaluation against the Hom dual of a complex line is continuous and perfect. -/
theorem lineDualEvaluationPairing {Y : Type} [TopologicalSpace Y]
    (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
    [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
    [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] :
    let D := fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y
    letI : TopologicalSpace (TotalSpace ℂ D) :=
      TopologicalSpace.induced
        (fun p : TotalSpace ℂ D => (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ) D)) inferInstance
    ∃ pair : ∀ y, L y →L[ℂ] D y →L[ℂ] ℂ,
      (∀ y v φ, pair y v φ = φ v) ∧
      Continuous (fun q : {p : TotalSpace ℂ L × TotalSpace ℂ D // p.1.1 = p.2.1} =>
        pair q.1.1.1 q.1.1.2 (cast (congrArg D q.2.symm) q.1.2.2)) ∧
      (∀ y v φ, v ≠ 0 → φ ≠ 0 → pair y v φ ≠ 0) := by
  letI : TopologicalSpace
      (TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y)) :=
    TopologicalSpace.induced
      (fun p : TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y) =>
        (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
          (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y))) inferInstance
  haveI : ∀ y : Y, FiniteDimensional ℂ (L y) := fun y =>
    ((trivializationAt ℂ L y).linearEquivAt ℂ y
      (mem_baseSet_trivializationAt ℂ L y)).symm.finiteDimensional
  haveI : ∀ y : Y, T2Space (L y) := fun y =>
    ((trivializationAt ℂ L y).continuousLinearEquivAt ℂ y
      (mem_baseSet_trivializationAt ℂ L y)).toHomeomorph.isEmbedding.t2Space
  haveI : ∀ y : Y, IsTopologicalAddGroup (L y) := fun y => by
    let e := (trivializationAt ℂ L y).continuousLinearEquivAt ℂ y
      (mem_baseSet_trivializationAt ℂ L y)
    refine { continuous_add := ?_, continuous_neg := ?_ }
    · have h : (fun p : L y × L y => p.1 + p.2) = fun p => e.symm (e p.1 + e p.2) := by
        funext ⟨a, b⟩
        simp [← map_add]
      rw [h]
      exact e.symm.continuous.comp (continuous_add.comp (e.continuous.prodMap e.continuous))
    · have h : (fun a : L y => -a) = fun a => e.symm (-e a) := by
        funext a
        simp [← map_neg]
      rw [h]
      exact e.symm.continuous.comp (continuous_neg.comp e.continuous)
  haveI : ∀ y : Y, ContinuousSMul ℂ (L y) := fun y => by
    let e := (trivializationAt ℂ L y).continuousLinearEquivAt ℂ y
      (mem_baseSet_trivializationAt ℂ L y)
    refine { continuous_smul := ?_ }
    have h : (fun p : ℂ × L y => p.1 • p.2) = fun p => e.symm (p.1 • e p.2) := by
      funext ⟨c, a⟩
      simp only [← map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rw [h]
    exact e.symm.continuous.comp (continuous_fst.smul (e.continuous.comp continuous_snd))
  haveI : ∀ y : Y, IsNormableSpace ℂ (L y) := fun y =>
    isNormableSpace_of_finiteDimensional (𝕜 := ℂ) (E := L y)
  have hcast_heq : ∀ {a b : Y} (h : a = b)
      (φ : L a →L[ℂ] Bundle.Trivial Y ℂ a),
      HEq (cast (congrArg (fun z => L z →L[ℂ] Bundle.Trivial Y ℂ z) h) φ) φ := by
    intro a b h φ
    subst h
    exact HEq.rfl
  have hpair_cont : Continuous
      (fun q : {p : TotalSpace ℂ L ×
          TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y) // p.1.1 = p.2.1} =>
        ContinuousLinearMap.apply' ℂ (RingHom.id ℂ) q.1.1.2
          (cast (congrArg (fun z => L z →L[ℂ] Bundle.Trivial Y ℂ z) q.2.symm) q.1.2.2)) := by
    have hϕ : Continuous
        (fun q : {p : TotalSpace ℂ L ×
            TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y) // p.1.1 = p.2.1} =>
          (⟨q.1.1.1, cast (congrArg (fun z => L z →L[ℂ] Bundle.Trivial Y ℂ z) q.2.symm)
            q.1.2.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
              (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y))) := by
      refine Continuous.congr
        (f := fun q : {p : TotalSpace ℂ L ×
            TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y) // p.1.1 = p.2.1} =>
          (⟨q.1.2.1, q.1.2.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
            (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y))) ?_ (fun q => ?_)
      · have hcont2 : Continuous
            (fun q : {p : TotalSpace ℂ L ×
                TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y) // p.1.1 = p.2.1} =>
              q.1.2) := by
          fun_prop
        exact continuous_induced_dom.comp hcont2
      · exact TotalSpace.ext_iff.2 ⟨q.2.symm, (hcast_heq q.2.symm q.1.2.2).symm⟩
    have hv : Continuous
        (fun q : {p : TotalSpace ℂ L ×
            TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y) // p.1.1 = p.2.1} =>
          q.1.1) := by
      fun_prop
    have happ := Continuous.clm_bundle_apply hϕ hv
    have hval := (continuous_snd.comp
      (Bundle.Trivial.homeomorphProd Y ℂ).continuous).comp happ
    refine hval.congr fun q => ?_
    simp only [Function.comp_apply, Bundle.Trivial.homeomorphProd_apply,
      ContinuousLinearMap.apply_apply']
  have hpair_perf : ∀ (y : Y) (v : L y)
      (φ : L y →L[ℂ] Bundle.Trivial Y ℂ y), v ≠ 0 → φ ≠ 0 →
      ContinuousLinearMap.apply' ℂ (RingHom.id ℂ) v φ ≠ 0 := by
    intro y v φ hv hφ
    have hframe_ne : φ ((trivializationAt ℂ L y).symmL ℂ y 1) ≠ 0 := by
      intro h0
      apply hφ
      apply ContinuousLinearMap.ext
      intro u
      have hu : u = ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y u) •
          (trivializationAt ℂ L y).symmL ℂ y 1 := by
        have hv1 : (trivializationAt ℂ L y).symmL ℂ y
            ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y u) = u :=
          (trivializationAt ℂ L y).symmL_continuousLinearMapAt
            (mem_baseSet_trivializationAt ℂ L y) u
        have hv2 : (trivializationAt ℂ L y).symmL ℂ y
            ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y u) =
            ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y u) •
              (trivializationAt ℂ L y).symmL ℂ y 1 := by
          rw [← map_smul]
          simp
        exact hv1.symm.trans hv2
      rw [hu, map_smul, h0, smul_zero]
      rfl
    have hvne : (trivializationAt ℂ L y).continuousLinearMapAt ℂ y v ≠ 0 := by
      intro h0
      apply hv
      have hthis : (trivializationAt ℂ L y).symmL ℂ y
          ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y v) = v :=
        (trivializationAt ℂ L y).symmL_continuousLinearMapAt
          (mem_baseSet_trivializationAt ℂ L y) v
      rw [h0, map_zero] at hthis
      exact hthis.symm
    have hv_eq : v = ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y v) •
        (trivializationAt ℂ L y).symmL ℂ y 1 := by
      have hv1 : (trivializationAt ℂ L y).symmL ℂ y
          ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y v) = v :=
        (trivializationAt ℂ L y).symmL_continuousLinearMapAt
          (mem_baseSet_trivializationAt ℂ L y) v
      have hv2 : (trivializationAt ℂ L y).symmL ℂ y
          ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y v) =
          ((trivializationAt ℂ L y).continuousLinearMapAt ℂ y v) •
            (trivializationAt ℂ L y).symmL ℂ y 1 := by
        rw [← map_smul]
        simp
      exact hv1.symm.trans hv2
    show φ v ≠ 0
    rw [hv_eq, map_smul]
    exact smul_ne_zero hvne hframe_ne
  exact ⟨fun y => ContinuousLinearMap.apply' ℂ (RingHom.id ℂ), fun _ _ _ => rfl,
    hpair_cont, hpair_perf⟩

/-- Equivariant first Chern classes commute with pullback and change sign under duality. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_first_chern_pullback_dual"]
theorem equivariantFirstChernClass_pullback_dual
    {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    (∀ (L : Y' → Type) [addL : ∀ y, AddCommGroup (L y)]
        [moduleL : ∀ y, Module ℂ (L y)]
        [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
        [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
        (ρ : ∀ (t : ℂˣ) (y : Y'), L y →L[ℂ] L (t • y))
        (h₁ : ∀ (y : Y') (v : L y),
          (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
        (hₘ : ∀ (s t : ℂˣ) (y : Y') (v : L y),
          (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
            ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
        (hcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
          (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))),
      let P := (⇑f) *ᵖ L
      letI (y : Y) : AddCommGroup (P y) := addL (f y)
      let ρP (t : ℂˣ) (y : Y) : P y →L[ℂ] P (t • y) := by
        change L (f y) →L[ℂ] L (f (t • y))
        rw [hf]
        exact ρ t (f y)
      ∃ (hP₁ : ∀ (y : Y) (v : P y),
          (⟨(1 : ℂˣ) • y, ρP 1 y v⟩ : TotalSpace ℂ P) = ⟨y, v⟩)
        (hPₘ : ∀ (s t : ℂˣ) (y : Y) (v : P y),
          (⟨(s * t) • y, ρP (s * t) y v⟩ : TotalSpace ℂ P) =
            ⟨s • t • y, ρP s (t • y) (ρP t y v)⟩)
        (hPcont : Continuous (fun p : ℂˣ × TotalSpace ℂ P =>
          (⟨p.1 • p.2.1, ρP p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ P))),
        ConcreteCategory.hom (borelRestriction (ModuleCat.of ℂ ℂ) f hf 2)
          (equivariantFirstChernClass Y' L ρ h₁ hₘ hcont) =
            @equivariantFirstChernClass Y _ _ _ P (fun y => addL (f y))
              (fun y => moduleL (f y)) _ _ _
              (VectorBundle.pullback (𝕜 := ℂ) (F := ℂ) (E := L) f) ρP hP₁ hPₘ hPcont) ∧
    (∀ (L : Y → Type) [∀ y, AddCommGroup (L y)] [∀ y, Module ℂ (L y)]
        [∀ y, TopologicalSpace (L y)] [TopologicalSpace (TotalSpace ℂ L)]
        [FiberBundle ℂ L] [VectorBundle ℂ ℂ L]
        (ρ : ∀ (t : ℂˣ) (y : Y), L y →L[ℂ] L (t • y))
        (h₁ : ∀ (y : Y) (v : L y),
          (⟨(1 : ℂˣ) • y, ρ 1 y v⟩ : TotalSpace ℂ L) = ⟨y, v⟩)
        (hₘ : ∀ (s t : ℂˣ) (y : Y) (v : L y),
          (⟨(s * t) • y, ρ (s * t) y v⟩ : TotalSpace ℂ L) =
            ⟨s • t • y, ρ s (t • y) (ρ t y v)⟩)
        (hcont : Continuous (fun p : ℂˣ × TotalSpace ℂ L =>
          (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))),
      let D := fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y
      -- Keep the topology of Mathlib's Hom bundle when using ℂ as the model fiber.
      letI : TopologicalSpace (TotalSpace ℂ D) :=
        TopologicalSpace.induced
          (fun p : TotalSpace ℂ D => (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ) D)) inferInstance
      let ρD (t : ℂˣ) (y : Y) : D y →L[ℂ] D (t • y) :=
        let inverseOnFiber : L (t • y) →L[ℂ] L y :=
          congrArg (fun z => L (t • y) →L[ℂ] L z) (inv_smul_smul t y) ▸ ρ t⁻¹ (t • y)
        inverseOnFiber.precomp (G := ℂ)
      ∃ dualFiberBundle : FiberBundle ℂ D,
      letI := dualFiberBundle
      ∃ dualVectorBundle : VectorBundle ℂ ℂ D,
      letI := dualVectorBundle
      ∃ (hD₁ : ∀ (y : Y) (v : D y),
          (⟨(1 : ℂˣ) • y, ρD 1 y v⟩ : TotalSpace ℂ D) = ⟨y, v⟩)
        (hDₘ : ∀ (s t : ℂˣ) (y : Y) (v : D y),
          (⟨(s * t) • y, ρD (s * t) y v⟩ : TotalSpace ℂ D) =
            ⟨s • t • y, ρD s (t • y) (ρD t y v)⟩)
        (hDcont : Continuous (fun p : ℂˣ × TotalSpace ℂ D =>
          (⟨p.1 • p.2.1, ρD p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ D))),
        equivariantFirstChernClass Y D ρD hD₁ hDₘ hDcont =
          -equivariantFirstChernClass Y L ρ h₁ hₘ hcont) := by
  constructor
  · -- Pullback clause: the landed pullback action, identified with the specified ρP by a
    -- cast-application HEq law, then the landed pullback Euler helper.
    intro L _ _ _ _ _ _ ρ h₁ hₘ hcont
    obtain ⟨ρP₀, hHEq₀, hP₁₀, hPₘ₀, hPcont₀⟩ :=
      equivariantPullbackAction f hf L ρ h₁ hₘ hcont
    have hcastP : ∀ (t : ℂˣ) (y : Y) (v : ((⇑f) *ᵖ L) y),
        HEq (((cast (congrArg (fun z => L ((⇑f) y) →L[ℂ] L z) (hf t y).symm)
          (ρ t (f y))) v)) (ρ t (f y) v) := by
      intro t y v
      have key : ∀ {a b : Y'} (h : a = b) (φ : L ((⇑f) y) →L[ℂ] L a) (w : L ((⇑f) y)),
          HEq ((cast (congrArg (fun z => L ((⇑f) y) →L[ℂ] L z) h) φ) w) (φ w) := by
        intro a b h φ w
        subst h
        exact HEq.rfl
      exact key (hf t y).symm (ρ t (f y)) v
    have hpt : ∀ (t : ℂˣ) (y : Y) (v : ((⇑f) *ᵖ L) y),
        ((cast (congrArg (fun z => L ((⇑f) y) →L[ℂ] L z) (hf t y).symm)
          (ρ t (f y))) v) = ρP₀ t y v :=
      fun t y v => eq_of_heq ((hcastP t y v).trans (hHEq₀ t y v).symm)
    have hP₁ : ∀ (y : Y) (v : ((⇑f) *ᵖ L) y),
        (⟨(1 : ℂˣ) • y, ((cast (congrArg (fun z => L ((⇑f) y) →L[ℂ] L z) (hf 1 y).symm)
          (ρ 1 (f y))) v)⟩ : TotalSpace ℂ ((⇑f) *ᵖ L)) = ⟨y, v⟩ := by
      intro y v
      rw [hpt]
      exact hP₁₀ y v
    have hPₘ : ∀ (s t : ℂˣ) (y : Y) (v : ((⇑f) *ᵖ L) y),
        (⟨(s * t) • y, ((cast (congrArg (fun z => L ((⇑f) y) →L[ℂ] L z) (hf (s * t) y).symm)
          (ρ (s * t) (f y))) v)⟩ : TotalSpace ℂ ((⇑f) *ᵖ L)) =
          ⟨s • t • y, ((cast (congrArg (fun z => L ((⇑f) (t • y)) →L[ℂ] L z) (hf s (t • y)).symm)
            (ρ s (f (t • y)))) ((cast (congrArg (fun z => L ((⇑f) y) →L[ℂ] L z)
              (hf t y).symm) (ρ t (f y))) v))⟩ := by
      intro s t y v
      simp only [hpt]
      exact hPₘ₀ s t y v
    have hPcont : Continuous (fun p : ℂˣ × TotalSpace ℂ ((⇑f) *ᵖ L) =>
        (⟨p.1 • p.2.1, ((cast (congrArg (fun z => L ((⇑f) p.2.1) →L[ℂ] L z)
          (hf p.1 p.2.1).symm) (ρ p.1 (f p.2.1))) p.2.2)⟩ :
          TotalSpace ℂ ((⇑f) *ᵖ L))) :=
      hPcont₀.congr fun p => TotalSpace.ext_iff.2 ⟨rfl, (hpt p.1 p.2.1 p.2.2).symm.heq⟩
    refine ⟨hP₁, hPₘ, hPcont, ?_⟩
    exact borelAssociatedPullbackEuler f hf L ρ h₁ hₘ hcont _ hcastP hP₁ hPₘ hPcont
  · -- Dual clause: child 1 supplies the dual bundle, action and evaluation invariance;
    -- child 2 converts the invariant perfect evaluation pairing into the sign.
    intro L _ _ _ _ _ _ ρ h₁ hₘ hcont
    obtain ⟨fb, vb, hD₁, hDₘ, hDcont, heval⟩ := equivariantDualBundleAction L ρ h₁ hₘ hcont
    refine ⟨fb, vb, hD₁, hDₘ, hDcont, ?_⟩
    letI : TopologicalSpace
        (TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y)) :=
      TopologicalSpace.induced
        (fun p : TotalSpace ℂ (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y) =>
          (⟨p.1, p.2⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
            (fun y => L y →L[ℂ] Bundle.Trivial Y ℂ y))) inferInstance
    obtain ⟨pair, hpair, hpair_cont, hpair_perf⟩ := lineDualEvaluationPairing L
    refine equivariantFirstChernClass_neg_of_perfectPairing L _
      ρ h₁ hₘ hcont _ hD₁ hDₘ hDcont pair hpair_cont ?_ hpair_perf
    intro t y v φ
    rw [hpair, hpair]
    exact heval t y φ v

end HodgeAtoms
