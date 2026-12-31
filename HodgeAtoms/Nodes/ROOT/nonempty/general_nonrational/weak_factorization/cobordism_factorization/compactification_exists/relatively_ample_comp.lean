module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple

/-!
# Relative ampleness for a composite morphism
-/

public section

universe u

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- Let `f : X ⟶ Y` and `g : Y ⟶ S` be morphisms of schemes with `S` quasi-compact. If `a` is
relatively ample for `f` and `b` is relatively ample for `g`, then `a * f^*b ^ n` is relatively
ample for `f ≫ g` for all sufficiently large `n`. -/
theorem eventually_isRelativelyAmple_comp {X Y S : Scheme.{u}} [CompactSpace S] {f : X ⟶ Y}
    {g : Y ⟶ S} {a : LineBundleClass X} {b : LineBundleClass Y} (ha : a.IsRelativelyAmple f)
    (hb : b.IsRelativelyAmple g) :
    ∀ᶠ n in Filter.atTop, (a * LineBundleClass.pullback f b ^ n).IsRelativelyAmple (f ≫ g) := by
  let 𝒰 := S.affineCover.finiteSubcover
  let V : 𝒰.I₀ → S.Opens := fun i => (𝒰.f i).opensRange
  have hV : ∀ i, IsAffineOpen (V i) := fun i => isAffineOpen_opensRange (𝒰.f i)
  have h : ∀ i : 𝒰.I₀, ∀ᶠ n in Filter.atTop,
      (LineBundleClass.pullback ((f ≫ g) ⁻¹ᵁ V i).ι
        (a * LineBundleClass.pullback f b ^ n)).IsAmple := by
    intro i
    filter_upwards [(ha.morphismRestrict (g ⁻¹ᵁ V i)).eventually_isAmple_mul_pullback_pow
      (hb.isAmple_pullback (V i) (hV i))] with n hn
    have e : LineBundleClass.pullback (f ∣_ (g ⁻¹ᵁ V i))
        (LineBundleClass.pullback (g ⁻¹ᵁ V i).ι b) =
        LineBundleClass.pullback (f ⁻¹ᵁ g ⁻¹ᵁ V i).ι (LineBundleClass.pullback f b) := by
      rw [LineBundleClass.pullback_comp, morphismRestrict_ι, ← LineBundleClass.pullback_comp]
    rw [e, ← LineBundleClass.pullback_pow, ← LineBundleClass.pullback_mul] at hn
    exact hn
  filter_upwards [Filter.eventually_all.mpr h] with n hn
  exact (LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen V 𝒰.iSup_opensRange
    hV).mpr hn

end HodgeAtoms
