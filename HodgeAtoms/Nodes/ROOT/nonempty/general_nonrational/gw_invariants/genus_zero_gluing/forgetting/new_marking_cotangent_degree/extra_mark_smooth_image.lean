module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Over a base point where the extra section is smooth and unmarked,
a contraction with the extra-mark fibre description carries every relatively
smooth point of the source to a relatively smooth point of the target. -/
@[blueprint "HodgeAtoms.Stack.extraMarkSmoothImage"]
theorem extraMarkSmoothImage {S Y : Scheme.{u}} {q : Y ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (r : F.curve.total ⟶ G.curve.total) (hr : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hd : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl _) r hr δ hδ)
    (x : F.curve.total) (hx : x ∈ F.curve.toBase.smoothLocus)
    (hs : δ (F.curve.toBase x) ∈ G.curve.toBase.smoothLocus)
    (hm : ∀ i : Fin n, δ (F.curve.toBase x) ∉ Set.range (G.curve.marking i)) :
    r x ∈ G.curve.toBase.smoothLocus := by
  let K := AlgebraicClosure (F.curve.total.residueField x)
  let a : Spec (.of K) ⟶ F.curve.total :=
    Spec.map (CommRingCat.ofHom (algebraMap (F.curve.total.residueField x) K)) ≫
      F.curve.total.fromSpecResidueField x
  let t := a ≫ F.curve.toBase
  let k : Spec (.of K) := IsLocalRing.closedPoint K
  have ha : a k = x := F.curve.total.fromSpecResidueField_apply x _
  have ht : t k = F.curve.toBase x := by rw [show t = a ≫ F.curve.toBase from rfl, Scheme.Hom.comp_apply, ha]
  let w := pullback.lift a (𝟙 _) (show a ≫ F.curve.toBase = 𝟙 _ ≫ t by rw [Category.id_comp])
  have hw : pullback.fst F.curve.toBase t (w k) = x := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, ha]
  let s := pullback.lift (t ≫ δ) (𝟙 _) (show (t ≫ δ) ≫ G.curve.toBase = 𝟙 _ ≫ t by
    rw [Category.assoc, hδ, Category.comp_id, Category.id_comp])
  have hsk : pullback.fst G.curve.toBase t (s k) = δ (F.curve.toBase x) := by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply, ht]
  let R := pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, hr]) (by simp)
  have hG := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
    (IsPullback.of_hasPullback G.curve.toBase t) (.inl inferInstance)
  have hi : IsIso R := by
    have hgeo := ((extraMarkFiberDescription_iff _ F G (Iso.refl _) r hr δ hδ).mp hd).2.2.2.2 K t
    apply hgeo.isIso_of_smooth_unmarked
    constructor
    · change s k ∈ (pullback.snd G.curve.toBase t).smoothLocus
      rw [hG]
      change pullback.fst G.curve.toBase t (s k) ∈ G.curve.toBase.smoothLocus
      rwa [hsk]
    · rintro ⟨i, e⟩
      apply hm i
      refine ⟨t k, ?_⟩
      change (G.curve.pullback t).marking i k = s k at e
      rw [← hsk, ← e]
      exact congrArg (fun f : Spec (.of K) ⟶ G.curve.total => f k)
        (G.curve.pullback_marking_fst t i).symm
  have hp : IsPullback R (pullback.snd F.curve.toBase t) (pullback.snd G.curve.toBase t)
      (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [R]⟩
  have hbase := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hp
    (.inr inferInstance)
  have hx' : w k ∈ (pullback.snd F.curve.toBase t).smoothLocus := by
    apply Scheme.Hom.preimage_smoothLocus_le_smoothLocus_pullback_snd
    change pullback.fst F.curve.toBase t (w k) ∈ F.curve.toBase.smoothLocus
    rwa [hw]
  rw [hbase, hG] at hx'
  change pullback.fst G.curve.toBase t (R (w k)) ∈ G.curve.toBase.smoothLocus at hx'
  rw [← Scheme.Hom.comp_apply, show R ≫ pullback.fst G.curve.toBase t = pullback.fst F.curve.toBase t ≫ r by simp [R],
    Scheme.Hom.comp_apply, hw] at hx'
  exact hx'

end HodgeAtoms.Stack
