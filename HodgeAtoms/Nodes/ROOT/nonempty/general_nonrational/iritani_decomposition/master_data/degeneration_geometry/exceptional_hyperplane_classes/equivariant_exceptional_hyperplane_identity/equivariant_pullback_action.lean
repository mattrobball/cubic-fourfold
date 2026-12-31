module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
import TauCeti.Topology.FiberBundle.Pullback
import Mathlib.Topology.FiberBundle.Constructions

public section

open Bundle CategoryTheory
open scoped Bundle

namespace HodgeAtoms

/-- The lifted `ℂˣ`-action on the pullback bundle `f^*L` along an equivariant map `f`:
fibrewise it is the lifted action of `L`, transported along `f (t • y) = t • f y`. -/
theorem equivariantPullbackAction
    {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    (f : C(Y, Y')) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (L : Y' → Type) [addL : ∀ y, AddCommGroup (L y)]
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
      (⟨p.1 • p.2.1, ρ p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ L))) :
    let P := (⇑f) *ᵖ L
    letI (y : Y) : AddCommGroup (P y) := addL (f y)
    ∃ ρP : ∀ (t : ℂˣ) (y : Y), P y →L[ℂ] P (t • y),
      (∀ (t : ℂˣ) (y : Y) (v : P y), HEq (ρP t y v) (ρ t (f y) v)) ∧
      (∀ (y : Y) (v : P y),
        (⟨(1 : ℂˣ) • y, ρP 1 y v⟩ : TotalSpace ℂ P) = ⟨y, v⟩) ∧
      (∀ (s t : ℂˣ) (y : Y) (v : P y),
        (⟨(s * t) • y, ρP (s * t) y v⟩ : TotalSpace ℂ P) =
          ⟨s • t • y, ρP s (t • y) (ρP t y v)⟩) ∧
      Continuous (fun p : ℂˣ × TotalSpace ℂ P =>
        (⟨p.1 • p.2.1, ρP p.1 p.2.1 p.2.2⟩ : TotalSpace ℂ P)) := by
  -- Casting a fibre map along an equality of fibres, applied to a vector, is
  -- heterogeneously equal to the original application.
  have hsnd_heq : ∀ {x y' : TotalSpace ℂ L}, x = y' → HEq x.snd y'.snd := by
    intro x y' hxy
    subst hxy
    exact HEq.rfl
  have hcast_clm : ∀ {z₁ z₂ : Y'} (hzz : z₁ = z₂) (y₀ : Y') (v : L y₀) (φ : L y₀ →L[ℂ] L z₁),
      HEq ((cast (congrArg (fun z => L y₀ →L[ℂ] L z) hzz) φ) v) (φ v) := by
    intro z₁ z₂ hzz y₀ v φ
    subst hzz
    exact HEq.rfl
  refine ⟨fun t y => cast (congrArg (fun z => L (f y) →L[ℂ] L z) (hf t y).symm) (ρ t (f y)),
    ?_, ?_, ?_, ?_⟩
  · intro t y v
    exact hcast_clm (hf t y).symm (f y) v (ρ t (f y))
  · intro y v
    refine TotalSpace.ext_iff.2 ⟨one_smul ℂˣ y, ?_⟩
    refine HEq.trans (hcast_clm (hf 1 y).symm (f y) v (ρ 1 (f y))) ?_
    exact hsnd_heq (h₁ (f y) v)
  · intro s t y v
    refine TotalSpace.ext_iff.2 ⟨mul_smul s t y, ?_⟩
    have hcongρ : ∀ {z₁ z₂ : Y'} (hzz : z₁ = z₂) (s₀ : ℂˣ) (u : L z₁) (u' : L z₂),
        HEq u u' → HEq (ρ s₀ z₁ u) (ρ s₀ z₂ u') := by
      intro z₁ z₂ hzz s₀ u u' huu
      subst hzz
      rw [eq_of_heq huu]
    refine HEq.trans (hcast_clm (hf (s * t) y).symm (f y) v (ρ (s * t) (f y))) ?_
    refine HEq.trans (hsnd_heq (hₘ s t (f y) v)) ?_
    exact (HEq.trans (hcast_clm (hf s (t • y)).symm (f (t • y)) _ (ρ s (f (t • y))))
      (hcongρ (hf t y) s _ (ρ t (f y) v)
        (hcast_clm (hf t y).symm (f y) v (ρ t (f y))))).symm
  · refine Bundle.Pullback.continuous_iff.2 ⟨?_, ?_⟩
    · exact continuous_fst.smul
        ((FiberBundle.continuous_proj (F := ℂ) (E := (⇑f) *ᵖ L)).comp continuous_snd)
    · have hcontL : Continuous (fun p : ℂˣ × TotalSpace ℂ ((⇑f) *ᵖ L) =>
          (⟨p.1 • f p.2.1, ρ p.1 (f p.2.1) p.2.2⟩ : TotalSpace ℂ L)) :=
        hcont.comp (continuous_fst.prodMk
          ((Pullback.continuous_lift ℂ L (⇑f)).comp continuous_snd))
      refine hcontL.congr fun p => ?_
      refine TotalSpace.ext_iff.2 ⟨(hf p.1 p.2.1).symm, ?_⟩
      exact (hcast_clm (hf p.1 p.2.1).symm (f p.2.1) p.2.2 (ρ p.1 (f p.2.1))).symm

end HodgeAtoms
