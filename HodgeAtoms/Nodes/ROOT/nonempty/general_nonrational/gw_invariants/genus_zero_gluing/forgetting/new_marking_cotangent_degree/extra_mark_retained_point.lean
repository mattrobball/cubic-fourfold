module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription.api
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On the unexpanded locus the inverse image of a retained marking
is precisely that marking, tested on geometric points. -/
@[blueprint "HodgeAtoms.Stack.extraMarkRetainedPoint"]
theorem extraMarkRetainedPoint {B S Y : Scheme.{u}} {q : Y ⟶ S} {n : ℕ}
    (G₀ : PrestableMap q n) (b : B ⟶ S)
    (F : PrestableMap (pullback.snd q b) (n + 1))
    (r : F.curve.total ⟶ (G₀.pullback b).curve.total)
    (hr : r ≫ (G₀.pullback b).curve.toBase = F.curve.toBase)
    (δ : B ⟶ (G₀.pullback b).curve.total) (hδ : δ ≫ (G₀.pullback b).curve.toBase = 𝟙 B)
    (hd : extraMarkFiberDescription (Nat.succ_pos n) F (G₀.pullback b) (Iso.refl _) r hr δ hδ) :
    let G := G₀.pullback b
    ∀ (x : F.curve.total) (i : Fin n),
    δ (F.curve.toBase x) ∈ G.curve.toBase.smoothLocus →
    (∀ j : Fin n, δ (F.curve.toBase x) ∉ Set.range (G.curve.marking j)) →
    pullback.fst G₀.curve.toBase b (r x) ∈ Set.range (G₀.curve.marking i) →
    x ∈ Set.range (F.curve.marking i.succ) := by
  intro G x i hs hm hx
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
  let f := pullback.fst G₀.curve.toBase b
  obtain ⟨u, hu⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion
    (G₀.curve.marking i) (a ≫ r ≫ f) (by
      rintro _ ⟨k', rfl⟩
      rw [Subsingleton.elim k' k, Scheme.Hom.comp_apply, ha]
      exact hx)
  have hut : u = t ≫ b := by
    have he := congrArg (fun m => m ≫ G₀.curve.toBase) hu
    change (u ≫ _) ≫ _ = (a ≫ r ≫ pullback.fst G₀.curve.toBase b) ≫ _ at he
    rw [Category.assoc u, G₀.curve.marking_comp_toBase, Category.comp_id,
      Category.assoc a] at he
    erw [Category.assoc r, pullback.condition] at he
    refine he.trans ?_
    erw [← Category.assoc r, hr, ← Category.assoc a]
  have har : a ≫ r = t ≫ G.curve.marking i := by
    apply pullback.hom_ext
    · erw [Category.assoc a r, Category.assoc t (G.curve.marking i),
        G₀.curve.pullback_marking_fst, ← Category.assoc t b, ← hut]
      exact hu.symm
    · erw [Category.assoc a r, Category.assoc t (G.curve.marking i),
        hr, G.curve.marking_comp_toBase, Category.comp_id]
  have hmark : F.curve.marking i.succ ≫ r = G.curve.marking i :=
    ((extraMarkFiberDescription_iff _ F G (Iso.refl _) r hr δ hδ).mp hd).2.2.2.1 i
  let d := t ≫ F.curve.marking i.succ
  have hd' : d ≫ F.curve.toBase = 𝟙 _ ≫ t := by
    rw [show d = t ≫ F.curve.marking i.succ from rfl, Category.assoc t, F.curve.marking_comp_toBase,
      Category.comp_id, Category.id_comp]
  let w' := pullback.lift d (𝟙 _) hd'
  have he : w = w' := by
    apply (cancel_mono R).mp
    apply pullback.hom_ext
    · have hf : R ≫ pullback.fst G.curve.toBase t = pullback.fst F.curve.toBase t ≫ r := by simp [R]
      rw [Category.assoc w R, Category.assoc w' R, hf,
        ← Category.assoc w, ← Category.assoc w']
      simp only [w, w', pullback.lift_fst]
      exact har.trans ((Category.assoc t (F.curve.marking i.succ) r).trans
        (congrArg (t ≫ ·) hmark)).symm
    · have hf : R ≫ pullback.snd G.curve.toBase t = pullback.snd F.curve.toBase t := by simp [R]
      rw [Category.assoc w R, Category.assoc w' R, hf]
      simp only [w, w', pullback.lift_snd]
  refine ⟨t k, Eq.trans ?_ hw⟩
  rw [he]
  exact congrArg (fun m : Spec (.of K) ⟶ F.curve.total => m k)
    (show w' ≫ pullback.fst F.curve.toBase t = d from pullback.lift_fst _ _ _).symm

end HodgeAtoms.Stack
