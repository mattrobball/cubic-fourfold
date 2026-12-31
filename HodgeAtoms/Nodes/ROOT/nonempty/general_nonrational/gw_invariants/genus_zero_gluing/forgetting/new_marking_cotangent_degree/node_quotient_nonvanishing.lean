module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.horizontal_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.extra_mark_smooth_image

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The contraction quotient cannot acquire an extra zero on the smooth part of
the exceptional component. The generic moving mark fixes which component of the
original curve contains the image of a putative horizontal zero. -/
@[blueprint "HodgeAtoms.Stack.nodeQuotientNonvanishing"]
theorem nodeQuotientNonvanishing {B S Y : Scheme.{u}} [IrreducibleSpace B]
    {q : Y ⟶ S} {n : ℕ} (G₀ : PrestableMap q n) (a : B ⟶ S)
    (F : PrestableMap (pullback.snd q a) (n + 1))
    (r : F.curve.total ⟶ (G₀.pullback a).curve.total)
    (hr : r ≫ (G₀.pullback a).curve.toBase = F.curve.toBase)
    (δ : B ⟶ (G₀.pullback a).curve.total) (hδ : δ ≫ (G₀.pullback a).curve.toBase = 𝟙 B)
    (hd : extraMarkFiberDescription (Nat.succ_pos n) F (G₀.pullback a) (Iso.refl _) r hr δ hδ) :
    let X := F.curve.total
    let C := G₀.curve.total
    let φ := r ≫ pullback.fst G₀.curve.toBase a
    let π := F.curve.toBase
    let σ := F.curve.marking 0
    let c := φ (σ (genericPoint B))
    ∀ (_hc : c ∈ genericPoints C) (U : C.Opens) (x : Γ(C, U))
      (_hx : ∀ t ∈ U, t ∈ closure ({c} : Set C) → t ∈ G₀.curve.toBase.smoothLocus →
        t ∈ C.basicOpen x) (W : X.Opens) (hW : W ≤ φ ⁻¹ᵁ U) (b h : Γ(X, W))
      (_he : φ.appLE U W hW x = b * h)
      (_hg : ∀ t ∈ X.basicOpen b, δ (π t) ∈ (G₀.pullback a).curve.toBase.smoothLocus ∧
        ∀ i, δ (π t) ∉ Set.range ((G₀.pullback a).curve.marking i))
      (p : B) (y e : X) (_hey : e ⤳ y) (_hez : e ⤳ σ p)
      (_heb : e ∉ X.basicOpen b) (_hz : σ p ∈ X.basicOpen h) (hy : y ∈ W)
      (_hys : y ∈ π.smoothLocus) (_hb : Prime (X.presheaf.germ W y hy b))
      [IsDomain (X.presheaf.stalk (σ p))] [IsDomain (X.presheaf.stalk y)],
      y ∈ X.basicOpen h := by
  intro X C φ π σ c hc U x hx W hW b h he hg p y e hey hez heb hz hy hys hb hDz hDy
  by_contra hn
  obtain ⟨t, ξ, hty, htb, hth, hξt, hξe⟩ :=
    existsHorizontalZero hy b h hb hey heb (hez.mem_open (X.basicOpen h).isOpen hz) hn
  have hξ : ξ ∈ Set.range (X.fromSpecStalk (σ p)) := by
    rw [Scheme.range_fromSpecStalk]
    exact hξe.trans hez
  have hσ : σ (genericPoint B) ∈ Set.range (X.fromSpecStalk (σ p)) := by
    rw [Scheme.range_fromSpecStalk]
    exact (genericPoint_specializes p).map σ.continuous
  obtain ⟨u, hu⟩ := hξ
  obtain ⟨v, hv⟩ := hσ
  let f := X.fromSpecStalk (σ p) ≫ φ
  have hfc : f (genericPoint (Spec (X.presheaf.stalk (σ p)))) = c := by
    apply TauCeti.mem_genericPoints_iff.mp hc
    have eq : f v = c := congrArg φ hv
    exact ((genericPoint_specializes v).map f.continuous).trans (specializes_of_eq eq)
  have htc : φ t ∈ closure ({c} : Set C) := by
    have ht := ((genericPoint_specializes u).map f.continuous).trans
      ((specializes_of_eq hu).trans hξt |>.map φ.continuous)
    rwa [hfc, specializes_iff_mem_closure] at ht
  have hsm := extraMarkSmoothImage F (G₀.pullback a) r hr δ hδ hd t
    (hty.mem_open π.smoothLocus.isOpen hys) (hg t htb).1 (hg t htb).2
  have hbase := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (IsPullback.of_hasPullback G₀.curve.toBase a) (.inl inferInstance)
  change r t ∈ (pullback.snd G₀.curve.toBase a).smoothLocus at hsm
  rw [hbase] at hsm
  have htW := hty.mem_open W.isOpen hy
  have htx := hx (φ t) (hW htW) htc hsm
  have ht : t ∈ X.basicOpen (φ.appLE U W hW x) := by
    rw [Scheme.basicOpen_appLE]
    exact ⟨htW, htx⟩
  rw [he, Scheme.basicOpen_mul] at ht
  exact hth ht.2

end HodgeAtoms.Stack
