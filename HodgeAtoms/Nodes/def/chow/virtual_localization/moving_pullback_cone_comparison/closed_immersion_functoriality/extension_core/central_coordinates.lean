module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.divided_coordinates
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_span

public import Mathlib.Algebra.MvPolynomial.CommRing
public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- The common zero scheme of the two parameters embeds in the affine space over R modulo J with coordinates indexed by generators of I and generators of J modulo I. -/
theorem coneSpecialization_centralCoordinates {R σ τ : Type} [CommRing R]
    (I J : Ideal R) (α : σ → R) (β : τ → R)
    (ha : I = Ideal.span (Set.range α)) (hb : J = I ⊔ Ideal.span (Set.range β)) :
    let B := (nestedIdeal I J).extendedReesAlgebra
    let u := tInv (nestedIdeal I J)
    let v := algebraMap I.extendedReesAlgebra B (tInv I)
    let ι := (algebraMap I.extendedReesAlgebra B).comp (algebraMap R I.extendedReesAlgebra)
    let L := (Ideal.span {u,v} : Ideal B)
    let Q := MvPolynomial (σ ⊕ τ) (R ⧸ J)
    ∃ (x : σ → B) (y : τ → B) (t : Q →+* (B ⧸ L)),
      (∀ i, v * (u * x i) = ι (α i)) ∧
      (∀ j, u * y j = ι (β j)) ∧
      Function.Surjective t ∧
      (∀ r, t (MvPolynomial.C (Ideal.Quotient.mk J r)) = Ideal.Quotient.mk L (ι r)) ∧
      (∀ i, t (MvPolynomial.X (.inl i)) = Ideal.Quotient.mk L (x i)) ∧
      (∀ j, t (MvPolynomial.X (.inr j)) = Ideal.Quotient.mk L (y j)) := by
  intro B u v ι L Q
  obtain ⟨di, dj⟩ := coneSpecialization_dividedCoordinates I J
  have ai (i : σ) : α i ∈ I := by rw [ha]; exact Ideal.subset_span (Set.mem_range_self i)
  have bj (j : τ) : β j ∈ J := by
    rw [hb]
    exact (show Ideal.span (Set.range β) ≤ I ⊔ Ideal.span (Set.range β) from le_sup_right)
      (Ideal.subset_span (Set.mem_range_self j))
  choose x hx using fun i => di _ (ai i)
  choose y hy using fun j => dj _ (bj j)
  let p := Ideal.Quotient.mk L
  have pu : p u = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have pv : p v = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hk : J ≤ RingHom.ker (p.comp ι) := by
    intro b hb
    obtain ⟨y, ey⟩ := dj b hb
    change u * y = ι b at ey
    change p (ι b) = 0
    rw [← ey, map_mul, pu, zero_mul]
  let ρ := Ideal.Quotient.lift J (p.comp ι) hk
  let t : Q →+* (B ⧸ L) := MvPolynomial.eval₂Hom ρ (Sum.elim (p ∘ x) (p ∘ y))
  have tc (r : R) : t (MvPolynomial.C (Ideal.Quotient.mk J r)) = p (ι r) := by
    unfold t
    rw [MvPolynomial.eval₂Hom_C]
    rfl
  have tx (i : σ) : t (MvPolynomial.X (.inl i)) = p (x i) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have ty (i : τ) : t (MvPolynomial.X (.inr i)) = p (y i) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  refine ⟨x, y, t, hx, hy, ?_, tc, tx, ty⟩
  have hu : ∀ z : B, z ∈ t.range.comap p := by
    refine coneSpecialization_nestedSpan I J α β ha hb _
      (fun a => ⟨_, tc a⟩) ⟨0, (map_zero t).trans pu.symm⟩
      ⟨0, (map_zero t).trans pv.symm⟩ (fun i => ⟨x i, ⟨_, tx i⟩, hx i⟩)
      (fun j => ⟨y j, ⟨_, ty j⟩, hy j⟩)
  intro z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hu a

end HodgeAtoms.Stack
