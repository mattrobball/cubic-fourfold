module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.FaceLocalization
public import TauCeti.Geometry.Toric.Algebraic.Regular
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.equivariant_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.regular_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_sumihiro_chart.torus_spectrum
import Mathlib.LinearAlgebra.StdBasis
import StacksFrontier.AlgebraicGeometry.SemistableReduction.StandardNodalModelRegularLocus
import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- The dual of the lattice of integer vectors is the free group on the coordinates. -/
private theorem nonempty_dual_equiv (idx : Type) [Finite idx] :
    Nonempty (((idx → ℤ) →+ ℤ) ≃+ (idx →₀ ℤ)) :=
  ⟨((addMonoidHomLequivInt (A := idx → ℤ) (B := ℤ) ℤ).trans
    (((Pi.basisFun ℤ idx).constr ℤ).symm.trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ idx).symm)).toAddEquiv⟩

/-- The localization of a ring at a point of an open subscheme `Spec A` of `X` is regular if the
local ring of `X` at this point is regular. -/
private theorem isRegularLocalRing_localization {X : Scheme.{0}} {A : Type} [CommRing A]
    (h : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion h] (p : Spec (CommRingCat.of A))
    [p.asIdeal.IsPrime] (hreg : IsRegularLocalRing (X.presheaf.stalk (h p))) :
    IsRegularLocalRing (Localization.AtPrime p.asIdeal) := by
  have h2 : IsRegularLocalRing ((Spec (CommRingCat.of A)).presheaf.stalk p) :=
    IsRegularLocalRing.of_ringEquiv (asIso (h.stalkMap p)).commRingCatIsoToRingEquiv
  exact (Stacks.isRegularLocalRing_stalk_spec_iff p).mp h2

/-- The zero cone is a face of every strongly convex rational polyhedral cone. -/
private theorem bot_isFaceOf {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {σ : PointedCone ℝ V} (hσ : TauCeti.Toric.IsToricCone i σ) :
    (⊥ : PointedCone ℝ V).IsFaceOf σ := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hx0 : x = 0 := by simpa using hx
    rw [hx0]
    exact zero_mem σ
  · intro x y a hx hy ha hxy
    have hxy0 : a • x + y = 0 := by simpa using hxy
    have hax : a • x ∈ σ := σ.smul_mem ha.le hx
    have hneg : -(a • x) ∈ σ := by
      have h2 : y = -(a • x) := eq_neg_of_add_eq_zero_left (add_comm (a • x) y ▸ hxy0)
      rw [← h2]
      exact hy
    by_contra hx0
    exact hσ.salient _ hax
      (smul_ne_zero (ne_of_gt ha) (fun h ↦ hx0 (h.symm ▸ zero_mem ⊥))) hneg

/-- Sumihiro's theorem for a toric variety over `Spec ℂ` in the sense of
`toric_variety_over_ring`: every point has a torus-invariant affine open neighbourhood
isomorphic to the affine toric chart of a strongly convex rational polyhedral cone,
compatible with the dense torus, with the point lying in the torus orbit of that cone;
when the local ring at the point is regular, the cone is regular. -/
@[blueprint "toric_sumihiro_chart"]
theorem toricVarietyOver_exists_toricChartAt
    (X : HodgeAtoms.ToricVarietyOver (Spec (CommRingCat.of ℂ))) (q : X.X.left) :
    ∃ (N : Type) (V : Type) (aN : AddCommGroup N) (aV : AddCommGroup V)
      (aM : Module ℝ V),
      letI : AddCommGroup N := aN
      letI : AddCommGroup V := aV
      letI : Module ℝ V := aM
      ∃ (i : N →+ V) (hi : TauCeti.Toric.IsIntegralLattice i)
      (σ : PointedCone ℝ V) (hσ : TauCeti.Toric.IsToricCone i σ)
      (Y : Scheme) (j : Y ⟶ X.X.left) (_hj : IsOpenImmersion j) (yq : Y)
      (_hjq : j yq = q) (φ : Y ≅ TauCeti.Toric.affineToricScheme hi σ),
      let T : Over (Spec (CommRingCat.of ℂ)) :=
        (HodgeAtoms.splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift (Fin X.rank))).X
      (∀ p : Y, j p ∈ Set.range X.embedding.left ↔
        φ.hom p ∈ Set.range (TauCeti.Toric.faceAffineToricSchemeMap hi
          (show (⊥ : PointedCone ℝ V).IsFaceOf σ from
            ⟨fun x hx ↦ by
               have hx0 : x = 0 := by simpa using hx
               rw [hx0]
               exact zero_mem σ, by
              intro x y a hx hy ha hxy
              have hxy0 : a • x + y = 0 := by simpa using hxy
              have hax : a • x ∈ σ := σ.smul_mem ha.le hx
              have hneg : -(a • x) ∈ σ := by
                have h2 : y = -(a • x) :=
                  eq_neg_of_add_eq_zero_left (add_comm (a • x) y ▸ hxy0)
                rw [← h2]
                exact hy
              by_contra hx0
              exact hσ.salient _ hax
                (smul_ne_zero (ne_of_gt ha) (fun h ↦ hx0 (h.symm ▸ zero_mem ⊥))) hneg⟩))) ∧
      (∀ m : TauCeti.Toric.dualSemigroup hi σ,
        MonoidAlgebra.single (Multiplicative.ofAdd m) (1 : ℂ) ∈
          (φ.hom yq).asIdeal ↔
            -m.1 ∉ TauCeti.Toric.dualSemigroup hi σ) ∧
      (IsRegularLocalRing (X.X.left.presheaf.stalk q) →
        TauCeti.Toric.IsRegularCone i σ) ∧
      (φ.hom ≫ Spec.map (CommRingCat.ofHom
          (algebraMap ℂ (TauCeti.Toric.affineCoordinateRing hi σ))) = j ≫ X.X.hom) ∧
      (∃ (actionY : CategoryTheory.ModObj T (CategoryTheory.Over.mk (j ≫ X.X.hom))),
        letI : CategoryTheory.ModObj T (CategoryTheory.Over.mk (j ≫ X.X.hom)) := actionY
        letI : CategoryTheory.ModObj T X.X := X.action
        CategoryTheory.IsModHom T
          (CategoryTheory.Over.homMk j rfl :
            CategoryTheory.Over.mk (j ≫ X.X.hom) ⟶ X.X)) := by
  have := X.integral
  have := X.normal
  have := X.separated
  have := X.locallyOfFiniteType
  have := X.quasiCompact
  have := X.embedding_isOpenImmersion
  let idx := ULift.{0} (Fin X.rank)
  have hi : TauCeti.Toric.IsIntegralLattice ((Int.castAddHom ℝ).compLeft idx) :=
    TauCeti.Toric.isIntegralLattice_intCast_compLeft idx
  obtain ⟨L⟩ := nonempty_dual_equiv idx
  obtain ⟨e, he⟩ := exists_splitTorusOver_iso idx L
  let := X.action
  obtain ⟨σ, hσ, h, p, hh, hp, hrange, hpm, hstr, act, hact⟩ :=
    exists_equivariant_toric_chart hi X.X e X.embedding X.action_extends_multiplication q
      (fun σ hσ => bot_isFaceOf hσ)
  have hprime : p.asIdeal.IsPrime := p.isPrime
  exact ⟨idx → ℤ, idx → ℝ, inferInstance, inferInstance, inferInstance,
    (Int.castAddHom ℝ).compLeft idx, hi, σ, hσ, _, h, hh, p, hp, Iso.refl _, hrange, hpm,
    fun hreg => isRegularCone_of_isRegularLocalRing hi hσ p.asIdeal hpm
      (isRegularLocalRing_localization h p (hp.symm ▸ hreg)),
    (Category.id_comp _).trans hstr.symm, act, hact⟩

end HodgeAtoms
