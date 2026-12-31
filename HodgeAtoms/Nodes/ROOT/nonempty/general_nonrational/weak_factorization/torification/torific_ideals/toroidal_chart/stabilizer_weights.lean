module

public import HodgeAtoms.Nodes.«def».gm_weight_function
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.«def».gm_weight_function.weight_lattice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.chart_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.quotient_etale.field_points
import StacksFrontier.AlgebraicGeometry.Intersection.Projections.OffDiagonalIncidenceVariety
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Weights of generating functions and stabilizers

Weights of functions generating the functions of a chart detect trivial translations, and the
characters by which the stabilizer of a point acts on coordinates determine their weights up to the
weights of the invertible coordinates.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- A rational point of `𝔾ₘ` that acts trivially on functions generating the functions on an
equivariant affine open subscheme over the invariant ones acts trivially. -/
theorem translation_eq_id_of_generating_weights (W : Over 𝐒) [IsIntegral W.left] [IsSeparated W.hom]
    [ModObj 𝔾 W] (V QV : Over 𝐒) [IsAffine V.left] [Nonempty V.left] [actV : ModObj 𝔾 V]
    (i : V ⟶ W) [IsModHom 𝔾 i] [IsOpenImmersion i.left] (π : V ⟶ QV)
    (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π) {X : Type*} (χ : X → Γ(V.left, ⊤)) (d : X → ℤ)
    (hχ : ∀ x, IsWeightFunction ℂ V (d x) (χ x))
    (hgen : ∀ N : AddSubmonoid Γ(V.left, ⊤), (∀ x, χ x ∈ N) →
      (∀ r, ∀ a ∈ N, π.left.appTop r * a ∈ N) → ∀ a, a ∈ N) (u : ℂˣ) (hu : ∀ x, u ^ d x = 1)
    (t : 𝟙_ (Over 𝐒) ⟶ 𝔾)
    (ht : ∀ (C : Type) [CommRing C] [Algebra ℂ C],
      multiplicativeGroupSchemePointsMulEquiv (R := ℂ) (A := C)
        (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) 𝐒) ≫ t) =
        Units.map (algebraMap ℂ C).toMonoidHom u) :
    (TauCeti.translation W t).hom = 𝟙 W := by
  let τ := (TauCeti.translation V t).hom.left
  have hτπ : ∀ r, τ.appTop (π.left.appTop r) = π.left.appTop r := fun r => by
    have h1 : τ ≫ π.left = π.left :=
      congrArg CommaMorphism.left (translation_hom_comp_invariant 𝔾 V QV π hπ t)
    have h2 := congrArg (fun k : V.left ⟶ QV.left => k.appTop r) h1
    exact (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop τ π.left) r).symm.trans h2
  let N : AddSubmonoid Γ(V.left, ⊤) :=
    { carrier := {a | τ.appTop a = a}
      zero_mem' := map_zero _
      add_mem' := fun {a b} ha hb => (map_add _ a b).trans (congrArg₂ (· + ·) ha hb) }
  have hN : ∀ a, a ∈ N := hgen N (fun x => by
    have h1 := translation_unitPoint_appTop ℂ V t u ht (hχ x)
    rw [hu x, Units.val_one, map_one, map_one, one_mul] at h1
    exact h1) fun r a ha => (map_mul τ.appTop.hom _ a).trans (congrArg₂ (· * ·) (hτπ r) ha)
  have hτ : τ = 𝟙 V.left := by
    refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    rw [Scheme.Hom.id_appTop]
    exact hN a
  have h1 : i.left ≫ (TauCeti.translation W t).hom.left = i.left ≫ 𝟙 W.left := by
    have h2 : τ ≫ i.left = i.left ≫ (TauCeti.translation W t).hom.left :=
      congrArg CommaMorphism.left (TauCeti.translation_hom_comp t i)
    rw [← h2, hτ, Category.id_comp, Category.comp_id]
  have hdom : IsDominant i.left :=
    ⟨i.left.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated W.hom ((Over.w _).trans (Category.id_comp _).symm)
    i.left h1

/-- The weight of a coordinate outside `I` is the sum of one of the given weights and a combination
of the weights of the coordinates in `I`, if the given weights represent the characters by which the
stabilizer of a point fixed by all units trivial on the coordinates in `I` acts on coordinates. -/
theorem exists_weight_eq_add_sum_of_stabilizer {N n : ℕ} (c : Fin N → ℤ) (w : Fin n → ℤ)
    (I : Set (Fin n)) (F : ℂˣ → Prop) (hF : ∀ t, (∀ k ∈ I, t ^ w k = 1) → F t)
    (hchar : ∀ k, ∃ j, ∀ t, F t → t ^ w k = t ^ c j) (k : Fin n) :
    ∃ (j : Fin N) (u : Fin n → ℤ), (∀ l, l ∉ I → u l = 0) ∧ w k = c j + ∑ l, u l * w l := by
  obtain ⟨j, hj⟩ := hchar k
  obtain ⟨u, hu, hs⟩ := exists_sum_eq_of_forall_zpow_eq_one ℂ w I (w k - c j) fun t ht => by
    rw [zpow_sub, hj t (hF t ht), mul_inv_cancel]
  exact ⟨j, u, hu, by rw [← hs, add_sub_cancel]⟩

end HodgeAtoms
