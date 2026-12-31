module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.universal_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_forgetful_data_over_complex.point_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_pullback_maps
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- A stable genus-zero marked curve over `M` to which every stable marked curve has a unique
cartesian map is a universal stable marked curve. -/
theorem nonempty_universalStableMarkedCurve_of_cartesian {S : Scheme.{u}} {M : Over S} {r : ℕ}
    (X : MarkedMapObject (𝟙 S) M.hom r) (hX : PrestableMap.IsStableMap X.of.obj)
    (hex : ∀ (T : Over S) (Z : MarkedMapObject (𝟙 S) T.hom r),
      PrestableMap.IsStableMap Z.of.obj →
      ∃ (α : T ⟶ M) (k : Z.of.obj.curve.total ⟶ X.of.obj.curve.total),
        IsPullback k Z.of.obj.curve.toBase X.of.obj.curve.toBase α.left ∧
          ∀ i, Z.of.obj.curve.marking i ≫ k = α.left ≫ X.of.obj.curve.marking i)
    (huniq : ∀ (T : Over S) (Z : MarkedMapObject (𝟙 S) T.hom r),
      PrestableMap.IsStableMap Z.of.obj →
      ∀ (α β : T ⟶ M) (k l : Z.of.obj.curve.total ⟶ X.of.obj.curve.total),
      IsPullback k Z.of.obj.curve.toBase X.of.obj.curve.toBase α.left →
      (∀ i, Z.of.obj.curve.marking i ≫ k = α.left ≫ X.of.obj.curve.marking i) →
      IsPullback l Z.of.obj.curve.toBase X.of.obj.curve.toBase β.left →
      (∀ i, Z.of.obj.curve.marking i ≫ l = β.left ≫ X.of.obj.curve.marking i) →
      α = β ∧ k = l) :
    Nonempty (universalStableMarkedCurve M r) := by
  let u : (stableMapSlicePseudofunctor (𝟙 S) r).obj ⟨op M⟩ :=
    ⟨X, stableMapObjectProperty_prop_iff.mpr hX⟩
  obtain ⟨Q, hQ, -⟩ := markedMapPullback_exists (Over.mk (𝟙 S)) r
  have hst : ∀ (T : Over S) (v : (stableMapSlicePseudofunctor (𝟙 S) r).obj ⟨op T⟩),
      PrestableMap.IsStableMap v.obj.of.obj :=
    fun T v => stableMapObjectProperty_prop_iff.mp v.property
  have key : ∀ (T : Over S) (v : (stableMapSlicePseudofunctor (𝟙 S) r).obj ⟨op T⟩) (a : T ⟶ M)
      (e : v ≅ ((stableMapSlicePseudofunctor (𝟙 S) r).map a.op.toLoc).toFunctor.obj u),
      IsPullback (e.hom.hom.iso.hom.hom.curve.hom ≫ Q a X) v.obj.of.obj.curve.toBase
          X.of.obj.curve.toBase a.left ∧
        ∀ i, v.obj.of.obj.curve.marking i ≫ e.hom.hom.iso.hom.hom.curve.hom ≫ Q a X =
          a.left ≫ X.of.obj.curve.marking i := by
    intro T v a e
    obtain ⟨hQ1, hQ2, -⟩ := hQ a X
    have he : IsPullback ((ObjectProperty.ι _).mapIso e).hom.iso.hom.hom.curve.hom
          v.obj.of.obj.curve.toBase
          ((markedMapPull (𝟙 S) r a).obj X).of.obj.curve.toBase (𝟙 T.left) ∧
        ∀ i, v.obj.of.obj.curve.marking i ≫
            ((ObjectProperty.ι _).mapIso e).hom.iso.hom.hom.curve.hom =
          ((markedMapPull (𝟙 S) r a).obj X).of.obj.curve.marking i :=
      markedMapPoint_isPullback_of_iso (X := v.obj) (Z := (markedMapPull (𝟙 S) r a).obj X)
        (𝟙 S) T.hom r ((ObjectProperty.ι _).mapIso e)
    refine ⟨?_, fun i => ?_⟩
    · have h := he.1.paste_horiz hQ1
      rw [Category.id_comp] at h
      exact h
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Q a X) (he.2 i)).trans (hQ2 i))
  refine ⟨⟨u, fun T v => ?_, fun T v a => ⟨fun e₁ e₂ => ?_⟩⟩⟩
  · obtain ⟨α, k, hk, hkm⟩ := hex T v.obj (hst T v)
    obtain ⟨hQ1, hQ2, -⟩ := hQ α X
    obtain ⟨e, -⟩ := markedMapPoint_exists_iso_pull r α v.obj X (Q α X) hQ1 hQ2 k hk hkm
    refine ⟨α, ⟨ObjectProperty.isoMk _ e⟩, fun β hβ => ?_⟩
    obtain ⟨e'⟩ := hβ
    have h := key T v β e'
    exact (huniq T v.obj (hst T v) β α _ _ h.1 h.2 hk hkm).1
  · have h₁ := key T v a e₁
    have h₂ := key T v a e₂
    have hk := (huniq T v.obj (hst T v) a a _ _ h₁.1 h₁.2 h₂.1 h₂.2).2
    apply stableMapSlice_iso_eq_of_curve_hom_eq
    obtain ⟨hQ1, -, -⟩ := hQ a X
    have c₁ := markedMapPoint_isPullback_of_iso (X := v.obj)
      (Z := (markedMapPull (𝟙 S) r a).obj X) (𝟙 S) T.hom r ((ObjectProperty.ι _).mapIso e₁)
    have c₂ := markedMapPoint_isPullback_of_iso (X := v.obj)
      (Z := (markedMapPull (𝟙 S) r a).obj X) (𝟙 S) T.hom r ((ObjectProperty.ι _).mapIso e₂)
    exact hQ1.hom_ext hk (c₁.1.w.trans c₂.1.w.symm)

end HodgeAtoms.Stack
