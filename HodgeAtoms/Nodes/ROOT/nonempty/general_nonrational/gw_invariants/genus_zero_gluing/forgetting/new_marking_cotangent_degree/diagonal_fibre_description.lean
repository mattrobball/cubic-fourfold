module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_expansion.geometric_transport

import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The rational fibre of a diagonal expansion contracts directly to the
original curve, with the specified contraction and moving point. -/
@[blueprint "HodgeAtoms.Stack.diagonalFibreDescription"]
theorem diagonalFibreDescription {K : Type} [Field K] [IsAlgClosed K]
    {Y B : Scheme.{0}} {sY : Y ⟶ Spec (.of K)} {n : ℕ} (G : PrestableMap sY n)
    (a : B ⟶ Spec (.of K)) (F : PrestableMap (pullback.snd sY a) (n + 1))
    (r : F.curve.total ⟶ (G.pullback a).curve.total)
    (hr : r ≫ (G.pullback a).curve.toBase = F.curve.toBase)
    (δ : B ⟶ (G.pullback a).curve.total) (hδ : δ ≫ (G.pullback a).curve.toBase = 𝟙 B)
    (hd : extraMarkFiberDescription (Nat.succ_pos n) F (G.pullback a) (Iso.refl _) r hr δ hδ)
    (s : Spec (.of K) ⟶ B) (hs : s ≫ a = 𝟙 _) :
    let P := F.curve.pullback s
    let ρ := pullback.fst F.curve.toBase s ≫ r ≫ pullback.fst G.curve.toBase a
    let c := s ≫ δ ≫ pullback.fst G.curve.toBase a
    ρ ≫ G.curve.toBase = P.toBase ∧
    ExtraMarkGeometricFiberDescription P G.curve ρ c 0 Fin.succ
      (fun _ {_Z} i _ => i ≫ ρ = i ≫ P.toBase ≫ c) := by
  intro P ρ c
  let H := G.pullback a
  let C := H.curve.pullback s
  let u : C.total ⟶ G.curve.total :=
    pullback.fst H.curve.toBase s ≫ pullback.fst G.curve.toBase a
  have hu : IsPullback u C.toBase G.curve.toBase (s ≫ a) :=
    (IsPullback.of_hasPullback H.curve.toBase s).paste_horiz
      (IsPullback.of_hasPullback G.curve.toBase a)
  rw [hs] at hu
  have hi : IsIso u := hu.isIso_fst_of_isIso
  have hb : u ≫ G.curve.toBase = C.toBase := hu.w.trans (Category.comp_id _)
  have hm (i : Fin n) : C.marking i ≫ u = G.curve.marking i := by
    change (H.curve.pullback s).marking i ≫ pullback.fst H.curve.toBase s ≫ _ = _
    erw [← Category.assoc, H.curve.pullback_marking_fst, Category.assoc]
    change s ≫ (G.curve.pullback a).marking i ≫ _ = _
    erw [G.curve.pullback_marking_fst, ← Category.assoc, hs, Category.id_comp]
  let R : P.total ⟶ C.total := pullback.map F.curve.toBase s H.curve.toBase s r (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id]; exact hr.symm) (by simp)
  let d : Spec (.of K) ⟶ C.total := pullback.lift (s ≫ δ) (𝟙 _)
    (by rw [Category.assoc, hδ, Category.id_comp, Category.comp_id])
  have hR : R ≫ u = ρ := by
    dsimp only [R, u, ρ]
    erw [Stacks.CategoryTheory.Limits.pullback.map_fst_assoc]
  have hd' : d ≫ u = c := by
    dsimp only [d, u, c]
    erw [pullback.lift_fst_assoc, Category.assoc]
  have hg := (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mp hd |>.2.2.2.2 K s
  constructor
  · erw [← hR, Category.assoc, hb]
    change R ≫ pullback.snd H.curve.toBase s = pullback.snd F.curve.toBase s
    dsimp only [R]
    erw [Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id]
  · have ht := extraMarkGeometricFiberDescription_postcomp_iso
      (C' := P) (C := C) (C₀ := G.curve) (r := R) (δ := d) (asIso u) hb hm
      0 Fin.succ (extra' := fun _ {_Z} i _ => i ≫ ρ = i ≫ P.toBase ≫ c)
      (fun _ {_} i _ h => by
        have h1 : i ≫ R = i ≫ P.toBase ≫ d := h.1
        erw [← hR, ← hd', ← Category.assoc, h1, Category.assoc, Category.assoc]) hg
    change ExtraMarkGeometricFiberDescription P G.curve (R ≫ u) (d ≫ u) 0 Fin.succ _ at ht
    rw [hR, hd'] at ht
    exact ht

end HodgeAtoms.Stack
