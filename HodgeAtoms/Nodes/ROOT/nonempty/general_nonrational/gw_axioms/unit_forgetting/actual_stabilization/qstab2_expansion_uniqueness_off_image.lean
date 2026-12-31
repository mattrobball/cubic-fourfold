module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_compat_uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import StacksFrontier.AlgebraicGeometry.F6Rank136.ExceptionalCurveContractionIsoOffCurve
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.FiniteFibre
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
import TauCeti.AlgebraicGeometry.ResidueField

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A proper morphism which is bijective on sections over every open of the target is an
isomorphism over a neighbourhood of every point with finite fibre. -/
theorem exists_isIso_morphismRestrict_of_finite_preimage {X Y : Scheme.{u}} (r : X ⟶ Y)
    [IsProper r] (hr : ∀ W : Y.Opens, IsIso (r.app W)) (y : Y) (hy : (r ⁻¹' {y}).Finite) :
    ∃ W : Y.Opens, y ∈ W ∧ IsIso (r ∣_ W) := by
  have hclosed : IsClosed (r '' {x | r.QuasiFiniteAt x}ᶜ) :=
    r.isClosedMap _ (Scheme.Hom.isOpen_quasiFiniteAt r).isClosed_compl
  obtain ⟨W, hW⟩ : ∃ W : Y.Opens, (W : Set Y) = (r '' {x | r.QuasiFiniteAt x}ᶜ)ᶜ :=
    ⟨⟨_, hclosed.isOpen_compl⟩, rfl⟩
  have hmem : ∀ z : Y, z ∈ W ↔ z ∈ (r '' {x | r.QuasiFiniteAt x}ᶜ)ᶜ := fun z => by
    rw [← hW]
    rfl
  refine ⟨W, (hmem y).mpr ?_, ?_⟩
  · rintro ⟨x, hx, hxy⟩
    exact hx (Stacks.AlgebraicGeometry.quasiFiniteAt_of_finite_preimage r y hy x hxy).2
  · have : ∀ U, IsIso (r.c.app U) := fun U => hr U.unop
    have : IsIso r.c := NatIso.isIso_of_isIso_app _
    refine Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_isIso_c_of_quasiFiniteAt r W
      fun x hx => ⟨Stacks.AlgebraicGeometry.finiteTypeAt_of_locallyOfFiniteType r x, ?_⟩
    by_contra h
    exact (hmem _).mp hx ⟨x, h, rfl⟩

/-- A forgotten-mark fibre contraction has finite fibres over every point of the target to which
no contracted geometric component is sent as a whole. -/
theorem finite_preimage_of_isForgottenMarkFiberContraction_of_exists_ne {V S : Scheme.{u}}
    {q : V ⟶ S} {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G x r hr) (y : G.curve.total)
    (hy : ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S)
      (E : Set (F.pullback t).curve.total) (hE : (F.pullback t).IsContractedComponent E),
      {(F.pullback t).curve.marking x (IsLocalRing.closedPoint K)} ⊆ E →
      specialPointCount (F.pullback t).curve hE.mem_irreducibleComponents.1.genericPoint = 3 →
      ∃ z ∈ E, r (pullback.fst F.curve.toBase t z) ≠ y) : (r ⁻¹' {y}).Finite := by
  obtain ⟨a, hadef⟩ : ∃ a : Spec (.of (AlgebraicClosure (G.curve.total.residueField y))) ⟶
      G.curve.total, a = G.curve.total.fromSpecAlgebraicClosure y := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : Spec (.of (AlgebraicClosure (G.curve.total.residueField y))) ⟶ S,
      t = a ≫ G.curve.toBase := ⟨_, rfl⟩
  obtain ⟨rt, hrtdef⟩ : ∃ rt : pullback F.curve.toBase t ⟶ pullback G.curve.toBase t,
      rt = pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
        (by simpa using hr.symm) (by simp) := ⟨_, rfl⟩
  obtain ⟨liftA, hliftdef⟩ : ∃ l : Spec (.of (AlgebraicClosure (G.curve.total.residueField y))) ⟶
      pullback G.curve.toBase t,
      l = pullback.lift a (𝟙 _) (by rw [Category.id_comp, htdef]) := ⟨_, rfl⟩
  have hm : rt ≫ pullback.fst G.curve.toBase t = pullback.fst F.curve.toBase t ≫ r := by
    rw [hrtdef]
    exact pullback.lift_fst _ _ _
  have hms : rt ≫ pullback.snd G.curve.toBase t = pullback.snd F.curve.toBase t := by
    rw [hrtdef]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hcart : IsPullback (pullback.fst F.curve.toBase t) rt r
      (pullback.fst G.curve.toBase t) := by
    refine IsPullback.of_bot ?_ hm.symm (IsPullback.of_hasPullback G.curve.toBase t)
    rw [hms, hr]
    exact IsPullback.of_hasPullback F.curve.toBase t
  obtain ⟨y0, hy0def⟩ : ∃ y0, y0 = liftA (IsLocalRing.closedPoint _) := ⟨_, rfl⟩
  have hy0 : pullback.fst G.curve.toBase t y0 = y := by
    have hpt : (liftA ≫ pullback.fst G.curve.toBase t) (IsLocalRing.closedPoint _) = y := by
      rw [hliftdef, pullback.lift_fst, hadef]
      exact Scheme.fromSpecAlgebraicClosure_apply _ _ _
    rw [hy0def]
    exact hpt
  -- every point of the fibre over `y` lifts to the fibre of the geometric fibre over `y0`
  have hsub : r ⁻¹' {y} ⊆ pullback.fst F.curve.toBase t '' (rt ⁻¹' {y0}) := by
    intro x' hx'
    obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := r)
      (g := pullback.fst G.curve.toBase t) x' y0 (by rw [hy0]; exact hx')
    refine ⟨hcart.isoPullback.inv z, ?_, ?_⟩
    · change (hcart.isoPullback.inv ≫ rt) z = y0
      rw [hcart.isoPullback_inv_snd]
      exact hz2
    · change (hcart.isoPullback.inv ≫ pullback.fst F.curve.toBase t) z = x'
      rw [hcart.isoPullback_inv_fst]
      exact hz1
  refine (Set.Finite.image _ (Set.Subsingleton.finite ?_)).subset hsub
  intro z₁ hz₁ z₂ hz₂
  have hz : rt z₁ = rt z₂ := by
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hz₁ hz₂
    rw [hz₁, hz₂]
  have h := (isForgottenMarkFiberContraction_iff F G x r hr).mp hfib
    (AlgebraicClosure (G.curve.total.residueField y)) t
  dsimp only at h
  rw [← hrtdef] at h
  change (IsIso rt ∨ _) ∧ _ at h
  obtain ⟨hor, -, hex⟩ := h
  rcases hor with hiso | ⟨E, hE, hxE, hcount⟩
  · have : IsIso rt := hiso
    exact rt.isOpenEmbedding.injective hz
  obtain ⟨p, hp, hpre, -, hsnd⟩ := hex E hE hxE hcount
  have hne : y0 ≠ p := by
    intro heq
    obtain ⟨z, hzE, hzy⟩ := hy _ t E hE hxE hcount
    have hz : rt z = p := (Set.ext_iff.mp hpre _).mpr hzE
    apply hzy
    calc r (pullback.fst F.curve.toBase t z)
        = (pullback.fst F.curve.toBase t ≫ r) z := rfl
      _ = (rt ≫ pullback.fst G.curve.toBase t) z := by rw [hm]
      _ = pullback.fst G.curve.toBase t (rt z) := rfl
      _ = y := by rw [hz, ← heq, hy0]
  -- away from `p` the contraction is an isomorphism, hence injective
  obtain ⟨U, hUeq⟩ : ∃ U : (pullback G.curve.toBase t).Opens,
      U = ⟨{p}ᶜ, hp.isOpen_compl⟩ := ⟨_, rfl⟩
  have : IsIso (pullback.snd rt U.ι) := by
    subst hUeq
    exact hsnd
  have hmemU : ∀ z, rt z = y0 → ∃ w, pullback.fst rt U.ι w = z := by
    intro z hzz
    have hzU : rt z ∈ U := by
      rw [hUeq, hzz]
      exact hne
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := rt) (g := U.ι) z
      ⟨rt z, hzU⟩ rfl
    exact ⟨w, hw⟩
  obtain ⟨w₁, hw₁⟩ := hmemU z₁ hz₁
  obtain ⟨w₂, hw₂⟩ := hmemU z₂ hz₂
  have hsndw : pullback.snd rt U.ι w₁ = pullback.snd rt U.ι w₂ := by
    apply U.ι.isOpenEmbedding.injective
    change (pullback.snd rt U.ι ≫ U.ι) w₁ = (pullback.snd rt U.ι ≫ U.ι) w₂
    rw [← pullback.condition]
    change rt (pullback.fst rt U.ι w₁) = rt (pullback.fst rt U.ι w₂)
    rw [hw₁, hw₂, hz]
  rw [← hw₁, ← hw₂, (pullback.snd rt U.ι).isOpenEmbedding.injective hsndw]

/-- A forgotten-mark fibre contraction has finite fibres over every point of the target which
is not on the image of the forgotten marking. -/
theorem finite_preimage_of_isForgottenMarkFiberContraction {V S : Scheme.{u}} {q : V ⟶ S}
    {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G x r hr) (y : G.curve.total)
    (hy : y ∉ Set.range (F.curve.marking x ≫ r)) : (r ⁻¹' {y}).Finite := by
  refine finite_preimage_of_isForgottenMarkFiberContraction_of_exists_ne hfib y
    fun K _ _ t E _ hxE _ => ⟨_, hxE rfl, fun h => hy ⟨t (IsLocalRing.closedPoint K), ?_⟩⟩
  have hmk := F.curve.pullback_marking_fst t x
  calc (F.curve.marking x ≫ r) (t (IsLocalRing.closedPoint K))
      = (t ≫ F.curve.marking x ≫ r) (IsLocalRing.closedPoint K) := rfl
    _ = (((F.pullback t).curve.marking x ≫ pullback.fst F.curve.toBase t) ≫ r)
          (IsLocalRing.closedPoint K) :=
        congrArg (fun f : Spec (.of K) ⟶ G.curve.total => f (IsLocalRing.closedPoint K))
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) hmk.symm))
    _ = y := h

/-- **No contracted component.** A forgotten-mark fibre contraction of genus-zero prestable maps
is an isomorphism over a neighbourhood of every point of the target which is not on the image of
the forgotten marking. -/
theorem exists_isIso_morphismRestrict_of_isForgottenMarkFiberContraction {V S : Scheme.{u}}
    {q : V ⟶ S} {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G x r hr)
    (hF : Stack.GenusZero F.curve.toBase) (hG : Stack.GenusZero G.curve.toBase)
    (y : G.curve.total) (hy : y ∉ Set.range (F.curve.marking x ≫ r)) :
    ∃ W : G.curve.total.Opens, y ∈ W ∧ IsIso (r ∣_ W) := by
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  exact exists_isIso_morphismRestrict_of_finite_preimage r
    (Stacks.AlgebraicGeometry.Scheme.isIso_app_of_isIso_unitToPushforwardUnit r
      (isIso_unitToPushforwardUnit_of_isForgottenMarkFiberContraction hfib hF hG)) y
    (finite_preimage_of_isForgottenMarkFiberContraction hfib y hy)

end HodgeAtoms
