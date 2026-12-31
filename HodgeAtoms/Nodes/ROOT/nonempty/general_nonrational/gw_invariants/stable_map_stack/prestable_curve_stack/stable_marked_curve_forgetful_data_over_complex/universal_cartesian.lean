module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.point_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A cartesian map of marked maps to a point over `a` identifies the source with the pullback,
compatibly with any chosen cartesian map from the pullback. -/
@[blueprint "marked_map_point_iso_pull_of_cartesian"]
theorem markedMapPoint_exists_iso_pull {B : Scheme.{u}} (n : ℕ) {A A' : Over B} (a : A' ⟶ A)
    (Z : MarkedMapObject (𝟙 B) A'.hom n) (X : MarkedMapObject (𝟙 B) A.hom n)
    (q : ((markedMapPull (𝟙 B) n a).obj X).of.obj.curve.total ⟶ X.of.obj.curve.total)
    (hq : IsPullback q ((markedMapPull (𝟙 B) n a).obj X).of.obj.curve.toBase
      X.of.obj.curve.toBase a.left)
    (hqm : ∀ i, ((markedMapPull (𝟙 B) n a).obj X).of.obj.curve.marking i ≫ q =
      a.left ≫ X.of.obj.curve.marking i)
    (k : Z.of.obj.curve.total ⟶ X.of.obj.curve.total)
    (hk : IsPullback k Z.of.obj.curve.toBase X.of.obj.curve.toBase a.left)
    (hkm : ∀ i, Z.of.obj.curve.marking i ≫ k = a.left ≫ X.of.obj.curve.marking i) :
    ∃ e : Z ≅ (markedMapPull (𝟙 B) n a).obj X, e.hom.iso.hom.hom.curve.hom ≫ q = k := by
  let j := hq.lift k Z.of.obj.curve.toBase hk.w
  have hj1 : j ≫ q = k := hq.lift_fst _ _ hk.w
  have hj2 : j ≫ ((markedMapPull (𝟙 B) n a).obj X).of.obj.curve.toBase = Z.of.obj.curve.toBase :=
    hq.lift_snd _ _ hk.w
  have hj : IsPullback j Z.of.obj.curve.toBase
      ((markedMapPull (𝟙 B) n a).obj X).of.obj.curve.toBase (𝟙 A'.left) := by
    refine IsPullback.of_right ?_ (by rw [hj2, Category.comp_id]) hq
    rw [hj1, Category.id_comp]
    exact hk
  have hjm : ∀ i, Z.of.obj.curve.marking i ≫ j =
      ((markedMapPull (𝟙 B) n a).obj X).of.obj.curve.marking i := by
    intro i
    refine hq.hom_ext ?_ ?_
    · rw [Category.assoc, hj1, hkm, hqm]
    · rw [Category.assoc, hj2, Z.of.obj.curve.marking_comp_toBase,
        ((markedMapPull (𝟙 B) n a).obj X).of.obj.curve.marking_comp_toBase]
  obtain ⟨e, he⟩ := markedMapPoint_exists_iso_of_isPullback A'.hom n Z
    ((markedMapPull (𝟙 B) n a).obj X) j hj hjm
  refine ⟨e, ?_⟩
  rw [he]
  exact hj1

/-- Every stable marked curve over an `S`-scheme has a cartesian map to the universal one. -/
@[blueprint "universal_stable_marked_curve_exists_cartesian"]
theorem universalStableMarkedCurve_exists_cartesian {S : Scheme.{u}} {M : Over S} {r : ℕ}
    (U : universalStableMarkedCurve M r) (T : Over S) (Z : MarkedMapObject (𝟙 S) T.hom r)
    (hZ : PrestableMap.IsStableMap Z.of.obj) :
    ∃ (α : T ⟶ M) (k : Z.of.obj.curve.total ⟶ U.family.obj.of.obj.curve.total),
      IsPullback k Z.of.obj.curve.toBase U.family.obj.of.obj.curve.toBase α.left ∧
        ∀ i, Z.of.obj.curve.marking i ≫ k = α.left ≫ U.family.obj.of.obj.curve.marking i := by
  let v : (stableMapSlicePseudofunctor (𝟙 S) r).obj ⟨op T⟩ :=
    ⟨Z, stableMapObjectProperty_prop_iff.mpr hZ⟩
  obtain ⟨α, ⟨e⟩⟩ := (U.existsUnique_classifyingMap T v).exists
  have e' : Z ≅ (markedMapPull (𝟙 S) r α).obj U.family.obj :=
    (ObjectProperty.ι _).mapIso e
  obtain ⟨Q, hQ, -⟩ := markedMapPullback_exists (Over.mk (𝟙 S)) r
  obtain ⟨hQ1, hQ2, -⟩ := hQ α U.family.obj
  obtain ⟨he1, he2⟩ := markedMapPoint_isPullback_of_iso (𝟙 S) T.hom r e'
  refine ⟨α, e'.hom.iso.hom.hom.curve.hom ≫ Q α U.family.obj, ?_, fun i => ?_⟩
  · have h := he1.paste_horiz hQ1
    rw [Category.id_comp] at h
    exact h
  · rw [← Category.assoc, he2]
    exact hQ2 i

/-- The classifying morphism and the cartesian map to the universal stable marked curve are
unique. -/
@[blueprint "universal_stable_marked_curve_unique_cartesian"]
theorem universalStableMarkedCurve_unique_cartesian {S : Scheme.{u}} {M : Over S} {r : ℕ}
    (U : universalStableMarkedCurve M r) (T : Over S) (Z : MarkedMapObject (𝟙 S) T.hom r)
    (hZ : PrestableMap.IsStableMap Z.of.obj) (α β : T ⟶ M)
    (k l : Z.of.obj.curve.total ⟶ U.family.obj.of.obj.curve.total)
    (hk : IsPullback k Z.of.obj.curve.toBase U.family.obj.of.obj.curve.toBase α.left)
    (hkm : ∀ i, Z.of.obj.curve.marking i ≫ k = α.left ≫ U.family.obj.of.obj.curve.marking i)
    (hl : IsPullback l Z.of.obj.curve.toBase U.family.obj.of.obj.curve.toBase β.left)
    (hlm : ∀ i, Z.of.obj.curve.marking i ≫ l = β.left ≫ U.family.obj.of.obj.curve.marking i) :
    α = β ∧ k = l := by
  let v : (stableMapSlicePseudofunctor (𝟙 S) r).obj ⟨op T⟩ :=
    ⟨Z, stableMapObjectProperty_prop_iff.mpr hZ⟩
  obtain ⟨Q, hQ, -⟩ := markedMapPullback_exists (Over.mk (𝟙 S)) r
  have key : ∀ (γ : T ⟶ M) (m : Z.of.obj.curve.total ⟶ U.family.obj.of.obj.curve.total),
      IsPullback m Z.of.obj.curve.toBase U.family.obj.of.obj.curve.toBase γ.left →
      (∀ i, Z.of.obj.curve.marking i ≫ m = γ.left ≫ U.family.obj.of.obj.curve.marking i) →
      ∃ e : v ≅ ((stableMapSlicePseudofunctor (𝟙 S) r).map γ.op.toLoc).toFunctor.obj U.family,
        ∀ (e₀ : Z ≅ (markedMapPull (𝟙 S) r γ).obj U.family.obj),
          e₀ = (ObjectProperty.ι _).mapIso e →
          e₀.hom.iso.hom.hom.curve.hom ≫ Q γ U.family.obj = m := by
    intro γ m hm hmm
    obtain ⟨hQ1, hQ2, -⟩ := hQ γ U.family.obj
    obtain ⟨e, he⟩ := markedMapPoint_exists_iso_pull r γ Z U.family.obj (Q γ U.family.obj)
      hQ1 hQ2 m hm hmm
    refine ⟨ObjectProperty.isoMk _ e, fun e₀ h₀ => ?_⟩
    have h₁ : e₀ = e := by
      rw [h₀]
      exact Iso.ext rfl
    rw [h₁]
    exact he
  obtain ⟨e₁, h₁⟩ := key α k hk hkm
  obtain ⟨e₂, h₂⟩ := key β l hl hlm
  have hαβ : α = β := (U.existsUnique_classifyingMap T v).unique ⟨e₁⟩ ⟨e₂⟩
  subst hαβ
  refine ⟨rfl, ?_⟩
  have := U.subsingleton_pullbackIso T v α
  have he : e₁ = e₂ := Subsingleton.elim _ _
  rw [← h₁ _ rfl, ← h₂ _ rfl, he]

end HodgeAtoms.Stack
