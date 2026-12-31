module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.chamber_quotient.weight_zero_quotient

/-!
# Monomial coordinates on a chart of a quotient

A chart of a quotient by the multiplicative group which is a base change of the quotient of the
spectrum of a monoid algebra is a base change of the spectrum of the algebra of the monoid over that
of the submonoid of weight zero.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- A point lies where a pulled back function is invertible exactly when its image lies in the
basic open set of the function. -/
private theorem mem_basicOpen_pullback_iff {V : Scheme.{0}} {R : CommRingCat.{0}}
    (g : V ⟶ Spec R) (r : R) (x : V) :
    x ∈ V.basicOpen (weightedSpecPullback g r) ↔
      g x ∈ (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) := by
  rw [weightedSpecPullback_apply, ← Scheme.preimage_basicOpen_top, basicOpen_eq_of_affine]
  rfl

/-- Let `V` over `QV` be the base change along an étale morphism of the good quotient `Y` over `QY`
of the spectrum of the algebra of a monoid `S` of integral vectors, where the monomial of `x` has
weight `∑ i, x i * w i`. Then `V` over `QV` is the base change along an étale morphism `κ₀` of the
spectrum of the algebra of `S` over that of the submonoid of weight zero. -/
theorem exists_chart_coordinates {n : ℕ} (w : Fin n → ℤ) (S : AddSubmonoid (Fin n → ℤ))
    (Y QY V QV : Over 𝐒) [IsAffine Y.left] [IsAffine QY.left] [actY : ModObj 𝔾 Y] [ModObj 𝔾 V]
    (qY : Y ⟶ QY) (hqY : actY.smul ≫ qY = snd 𝔾 Y ≫ qY)
    (hgood : affineGoodQuotient 𝔾 Y QY actY qY hqY)
    (θ : V ⟶ Y) [IsModHom 𝔾 θ] (g : QV ⟶ QY) [Etale g.left] (π : V ⟶ QV)
    (hsq : IsPullback θ.left π.left qY.left g.left)
    (κ : Y.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S))) [IsIso κ]
    (hκ : κ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = Y.hom)
    (hw : ∀ x : S, IsWeightFunction ℂ Y (∑ i, (x : Fin n → ℤ) i * w i)
      (weightedSpecPullback κ (AddMonoidAlgebra.single x 1))) :
    ∃ (S₀ : AddSubmonoid (Fin n → ℤ)) (h₀ : S₀ ≤ S)
      (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
      (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀))),
      (∀ x ∈ S, x ∈ S₀ ↔ ∑ k, x k * w k = 0) ∧ Etale κ₀ ∧
      κ₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S₀))) = QV.hom ∧
      χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = V.hom ∧
      IsPullback χ π.left (Spec.map (CommRingCat.ofHom
        (AddMonoidAlgebra.mapDomainRingHom ℂ (AddSubmonoid.inclusion h₀)))) κ₀ ∧
      (∀ x : S, IsWeightFunction ℂ V (∑ k, (x : Fin n → ℤ) k * w k)
        (weightedSpecPullback χ (AddMonoidAlgebra.single x 1))) ∧
      ∀ (x : S) (v : V.left),
        v ∈ V.left.basicOpen (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)) ↔
          κ (θ.left v) ∈ (PrimeSpectrum.basicOpen (AddMonoidAlgebra.single x (1 : ℂ)) :
            Set (PrimeSpectrum (AddMonoidAlgebra ℂ S))) := by
  let wt : S →+ ℤ :=
    { toFun := fun x => ∑ k, (x : Fin n → ℤ) k * w k
      map_zero' := Finset.sum_eq_zero fun k _ => zero_mul _
      map_add' := fun a b => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => add_mul _ _ _ }
  let S₀ : AddSubmonoid (Fin n → ℤ) := (AddMonoidHom.mker wt).map S.subtype
  have hS₀ : ∀ x : S, (x : Fin n → ℤ) ∈ S₀ ↔ wt x = 0 := fun x => by
    refine ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩
    rintro ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = x) ▸ hy
  have h₀ : S₀ ≤ S := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  obtain ⟨l, hl, hlS, hlq⟩ := exists_iso_quotient_weight_zero
    (j₀ := AddSubmonoid.inclusion h₀) (AddSubmonoid.inclusion_injective h₀) (wt := wt)
    (fun x => ⟨fun hx => ⟨⟨x, (hS₀ x).2 hx⟩, rfl⟩, by
      rintro ⟨y, rfl⟩
      exact (hS₀ _).1 y.2⟩) Y QY qY hqY hgood κ hκ hw
  refine ⟨S₀, h₀, θ.left ≫ κ, g.left ≫ l, fun x hx => hS₀ ⟨x, hx⟩, inferInstance, ?_, ?_,
    hsq.paste_horiz (IsPullback.of_horiz_isIso ⟨hlq⟩), fun x => ?_, fun x v => ?_⟩
  · rw [Category.assoc, hlS]
    exact Over.w g
  · rw [Category.assoc, hκ]
    exact Over.w θ
  · rw [weightedSpecPullback_precomp]
    exact (hw x).pullback θ
  · rw [mem_basicOpen_pullback_iff]
    rfl

end HodgeAtoms
