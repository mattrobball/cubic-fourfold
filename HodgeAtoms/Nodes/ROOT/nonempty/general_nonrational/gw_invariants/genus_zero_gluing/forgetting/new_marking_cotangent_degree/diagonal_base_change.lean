module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_section_expansion.geometric_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.diagonal_transport
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.CategoryTheory.Limits.pullback

namespace HodgeAtoms.Stack

/-- Pull back both pointed curves of an expansion and use the contracted map
to the new target. The geometric tests agree by pullback pasting. -/
@[blueprint "HodgeAtoms.Stack.extraMarkFiberDescription_baseChange"]
theorem extraMarkFiberDescription_baseChange
    {S T V W Z : Scheme.{0}} {p : V ⟶ S} {q : W ⟶ S} {z : Z ⟶ T} {n : ℕ}
    {F : PrestableMap p (n+1)} {G : PrestableMap q n} {e : W ≅ V}
    {r : F.curve.total ⟶ G.curve.total} {hb : r ≫ G.curve.toBase = F.curve.toBase}
    {hs : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _}
    (hx : extraMarkFiberDescription (Nat.succ_pos n) F G e r hb (F.curve.marking 0 ≫ r) hs)
    (b : T ⟶ S) (H : PrestableMap z n) (c : H.curve.total ⟶ G.curve.total)
    (hc : IsPullback c H.curve.toBase G.curve.toBase b)
    (hm : ∀ i, H.curve.marking i ≫ c = b ≫ G.curve.marking i)
    (u : (F.curve.pullback b).total ⟶ H.curve.total)
    (hu : u ≫ H.curve.toBase = (F.curve.pullback b).toBase)
    (hr : u ≫ c = pullback.fst F.curve.toBase b ≫ r) :
    let B : PrestableMap z (n+1) := ⟨F.curve.pullback b, u ≫ H.map,
      by rw [Category.assoc, H.w, hu]⟩
    ∀ hδ, extraMarkFiberDescription (Nat.succ_pos n) B H (Iso.refl _) u hu
      (B.curve.marking 0 ≫ u) hδ := by
  intro B hδ
  have h := (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mp hx
  have hmark (i : Fin (n+1)) : B.curve.marking i ≫ pullback.fst F.curve.toBase b =
      b ≫ F.curve.marking i := F.curve.pullback_marking_fst b i
  refine (extraMarkFiberDescription_iff _ _ _ _ _ _ _ _).mpr
    ⟨Category.id_comp _, by rw [Iso.refl_hom, Category.comp_id], rfl, ?_, ?_⟩
  · intro i
    have hi : F.curve.marking i.succ ≫ r = G.curve.marking i := h.2.2.2.1 i
    change B.curve.marking i.succ ≫ u = _
    apply hc.hom_ext
    · erw [Category.assoc, hr, ← Category.assoc, hmark, Category.assoc, hi, hm]
    · erw [Category.assoc, hu]
      exact (B.curve.marking_comp_toBase _).trans (H.curve.marking_comp_toBase _).symm
  intro K _ _ s
  let t := s ≫ b
  let X := F.curve.pullback t
  let Y := G.curve.pullback t
  let X' := B.curve.pullback s
  let Y' := H.curve.pullback s
  let a := pullback.fst F.curve.toBase b
  let l := pullback.fst B.curve.toBase s
  let m := pullback.fst H.curve.toBase s
  let i := pullback.fst F.curve.toBase t
  let j := pullback.fst G.curve.toBase t
  have px : IsPullback (l ≫ a) X'.toBase F.curve.toBase t :=
    (IsPullback.of_hasPullback B.curve.toBase s).paste_horiz
      (IsPullback.of_hasPullback F.curve.toBase b)
  have py : IsPullback (m ≫ c) Y'.toBase G.curve.toBase t :=
    (IsPullback.of_hasPullback H.curve.toBase s).paste_horiz hc
  have ox : IsPullback i X.toBase F.curve.toBase t := IsPullback.of_hasPullback _ _
  have oy : IsPullback j Y.toBase G.curve.toBase t := IsPullback.of_hasPullback _ _
  let f : X'.total ≅ X.total := px.isoIsPullback _ _ ox
  let g : Y.total ≅ Y'.total := oy.isoIsPullback _ _ py
  have fi : f.hom ≫ i = l ≫ a := px.isoIsPullback_hom_fst _ _ ox
  have fb : f.hom ≫ X.toBase = X'.toBase := px.isoIsPullback_hom_snd _ _ ox
  have gj : g.hom ≫ m ≫ c = j := oy.isoIsPullback_hom_fst _ _ py
  have gb : g.hom ≫ Y'.toBase = Y.toBase := oy.isoIsPullback_hom_snd _ _ py
  have fm (k : Fin (n+1)) : X'.marking k ≫ f.hom = X.marking k := by
    apply ox.hom_ext
    · have h₁ : X'.marking k ≫ l = s ≫ B.curve.marking k := B.curve.pullback_marking_fst s k
      have h₂ : X.marking k ≫ i = t ≫ F.curve.marking k := F.curve.pullback_marking_fst t k
      erw [Category.assoc, fi, ← Category.assoc, h₁, Category.assoc, h₂]
      unfold a t
      erw [hmark, Category.assoc]
    · erw [Category.assoc, fb, X'.marking_comp_toBase, X.marking_comp_toBase]
  have gm (k : Fin n) : Y.marking k ≫ g.hom = Y'.marking k := by
    apply py.hom_ext
    · have h₁ : Y'.marking k ≫ m = s ≫ H.curve.marking k := H.curve.pullback_marking_fst s k
      have h₂ : Y.marking k ≫ j = t ≫ G.curve.marking k := G.curve.pullback_marking_fst t k
      erw [Category.assoc, gj, h₂, ← Category.assoc, h₁, Category.assoc s (H.curve.marking k) c, hm]
      exact Category.assoc _ _ _
    · erw [Category.assoc, gb, Y.marking_comp_toBase, Y'.marking_comp_toBase]
  let R : X.total ⟶ Y.total := pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
    (by erw [Category.comp_id, hb]) (by simp)
  let R' : X'.total ⟶ Y'.total := pullback.map B.curve.toBase s H.curve.toBase s u (𝟙 _) (𝟙 _)
    (by erw [Category.comp_id]; exact hu.symm) (by simp)
  let d : Spec (.of K) ⟶ Y.total := pullback.lift (t ≫ F.curve.marking 0 ≫ r) (𝟙 _)
    (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  let d' : Spec (.of K) ⟶ Y'.total := pullback.lift (s ≫ B.curve.marking 0 ≫ u) (𝟙 _)
    (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
  have hR : f.hom ≫ R ≫ g.hom = R' := by
    apply py.hom_ext
    · have h₁ : R ≫ j = i ≫ r := map_fst _ _ _ _ _ _ _ _ _
      have h₂ : R' ≫ m = l ≫ u := map_fst _ _ _ _ _ _ _ _ _
      erw [Category.assoc, Category.assoc, gj, h₁, ← Category.assoc, fi,
        ← Category.assoc R', h₂, Category.assoc l u c, hr, Category.assoc]
    · have h₁ : R ≫ Y.toBase = X.toBase := (map_snd _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
      have h₂ : R' ≫ Y'.toBase = X'.toBase := (map_snd _ _ _ _ _ _ _ _ _).trans (Category.comp_id _)
      erw [Category.assoc, Category.assoc, gb, h₁, fb, h₂]
  have hd : d ≫ g.hom = d' := by
    apply py.hom_ext
    · have h₁ : d ≫ j = t ≫ F.curve.marking 0 ≫ r := pullback.lift_fst _ _ _
      have h₂ : d' ≫ m = s ≫ B.curve.marking 0 ≫ u := pullback.lift_fst _ _ _
      erw [Category.assoc, gj, h₁, ← Category.assoc d', h₂, Category.assoc s (B.curve.marking 0 ≫ u) c,
        Category.assoc (B.curve.marking 0) u c, hr, ← Category.assoc (B.curve.marking 0), hmark, Category.assoc]
    · erw [Category.assoc, gb]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have := Y.prestableFamily
  have := Y'.prestableFamily
  have ht := extraMarkGeometricFiberDescription_postcomp_iso
    (C' := X) (C := Y) (C₀ := Y') (r := R) (δ := d) g gb gm 0 Fin.succ
    (extra' := fun _ {_Z} v A =>
      v ≫ R ≫ g.hom = v ≫ X.toBase ≫ d ≫ g.hom ∧
      ((d ≫ g.hom) (IsLocalRing.closedPoint K) ∉ Y'.toBase.smoothLocus →
        ∃ (x y : X.total), x ≠ y ∧ A = {x,y} ∧
          x ∉ X.toBase.smoothLocus ∧ y ∉ X.toBase.smoothLocus))
    (fun _ {_} v _ hv => by
      have eq : v ≫ R = v ≫ X.toBase ≫ d := hv.1
      refine ⟨by erw [← Category.assoc, eq, Category.assoc, Category.assoc], fun hn => hv.2 ?_⟩
      erw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
        g (Iso.refl _) Y.toBase Y'.toBase (by simpa using gb)]
      exact hn) (h.2.2.2.2 K t)
  have result := extraMarkGeometricFiberDescription_precomp_iso
    (X := X) (X' := X') (Y := Y') (r := R ≫ g.hom) (δ := d ≫ g.hom) f fb fm ht
  erw [hR, hd] at result
  exact result

end HodgeAtoms.Stack
