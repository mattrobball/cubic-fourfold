module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.group_action_map_smooth
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Hironaka.Algebra.RegularSmooth.SingularLocus
import Hironaka.Algebra.RegularSmooth.RegularSmoothEquiv
import TauCeti.RingTheory.RegularLocalRing.Descent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Smooth

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- Smooth points descend along flat morphisms of schemes locally of finite type over a perfect
field, since regularity descends along flat local homomorphisms. -/
private theorem mem_smoothLocus_of_flat {k : Type} [Field k] [PerfectField k] {P Y : Scheme}
    (h : P ⟶ Y) [Flat h] (fP : P ⟶ Spec (.of k)) (fY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType fP] [LocallyOfFiniteType fY] (x : P) (hx : x ∈ fP.smoothLocus) :
    h x ∈ fY.smoothLocus := by
  rw [Scheme.mem_smoothLocus_iff_isRegularAt] at hx ⊢
  unfold Scheme.IsRegularAt at hx ⊢
  algebraize [(h.stalkMap x).hom]
  have : Module.Flat (Y.presheaf.stalk (h x)) (P.presheaf.stalk x) := Flat.stalkMap h x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (h x)) (P.presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom (h.stalkMap x).hom)
  exact TauCeti.IsRegularLocalRing.of_flat_of_isLocalHom (S := P.presheaf.stalk x)

/-- For an action of a smooth group scheme over `ℂ`, the action preserves smooth points. -/
@[blueprint "group_smooth_locus_stable"]
theorem groupSmoothLocus_stable (G : Over 𝐒) [GrpObj G] [Smooth G.hom] {Y : Scheme} (y : Y ⟶ 𝐒)
    [LocallyOfFiniteType y] [ModObj G (Over.mk y)] :
    (snd G (Over.mk y)).left ⁻¹ᵁ y.smoothLocus ≤ (γ[G, Over.mk y]).left ⁻¹ᵁ y.smoothLocus := by
  intro x hx
  have : Smooth (snd G (Over.mk y)).left := by
    rw [Over.snd_left]
    infer_instance
  have : Smooth (γ[G, Over.mk y]).left := groupActionMap_smooth G y
  -- `x` is a smooth point of `G × Y`.
  have : LocallyOfFinitePresentation y :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  set V := (snd G (Over.mk y)).left ⁻¹ᵁ y.smoothLocus
  have hV : Smooth (V.ι ≫ (snd G (Over.mk y)).left ≫ y) := by
    have hsm : Smooth (y.smoothLocus.ι ≫ y) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      exact y.smoothLocus.ι_preimage_self
    have e : V.ι ≫ (snd G (Over.mk y)).left ≫ y =
        ((snd G (Over.mk y)).left ∣_ y.smoothLocus) ≫ y.smoothLocus.ι ≫ y := by
      rw [← Category.assoc, ← Category.assoc, morphismRestrict_ι]
    rw [e]
    infer_instance
  have hx' : x ∈ ((snd G (Over.mk y)).left ≫ y).smoothLocus := by
    have h := Scheme.Hom.preimage_smoothLocus_eq V.ι ((snd G (Over.mk y)).left ≫ y)
    rw [Scheme.Hom.smoothLocus_eq_top (V.ι ≫ (snd G (Over.mk y)).left ≫ y)] at h
    have : (⟨x, hx⟩ : V.toScheme) ∈ V.ι ⁻¹ᵁ ((snd G (Over.mk y)).left ≫ y).smoothLocus := by
      rw [h]; trivial
    exact this
  exact mem_smoothLocus_of_flat (k := ℂ) _ ((snd G (Over.mk y)).left ≫ y) y x hx'

end HodgeAtoms
