module

public import Hironaka.Algebra.RegularSmooth.SchemeForms
public import Hironaka.Scheme.IdealSheaf.Derivative.Pullback
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

public section

open AlgebraicGeometry CategoryTheory IsLocalRing

set_option linter.style.haveILetI false

universe u

/-- A closed immersion of schemes smooth over a perfect field `k`, of relative dimensions `d`
and `d - r`, drops the Krull dimension of every stalk by exactly `r`. -/
theorem HodgeAtoms.ringKrullDim_stalk_add_of_smooth_closedImmersion
    {k : Type u} [Field k] [PerfectField k]
    {X Z : Scheme.{u}} (d r : ℕ) (hr : r ≤ d)
    (i : Z ⟶ X) [IsClosedImmersion i]
    (f : X ⟶ Spec (CommRingCat.of k))
    [SmoothOfRelativeDimension d f]
    [SmoothOfRelativeDimension (d - r) (i ≫ f)]
    (z : Z) :
    ringKrullDim (Z.presheaf.stalk z) + (r : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk (i.base z)) := by
  set x : X := i.base z
  letI := f.stalkAlgebra x
  letI := (i ≫ f).stalkAlgebra z
  have hX :=
    Scheme.ringKrullDim_stalk_add_trdeg_residueField_of_smoothOfRelativeDimension f d x
  have hZ :=
    Scheme.ringKrullDim_stalk_add_trdeg_residueField_of_smoothOfRelativeDimension
      (i ≫ f) (d - r) z
  have hcomp := Scheme.Hom.stalkMap_comp_algebraMap_stalkAlgebra f i z
  let ψ : ResidueField (X.presheaf.stalk x) →ₐ[k] ResidueField (Z.presheaf.stalk z) :=
    AlgHom.mk' (ResidueField.map (i.stalkMap z).hom) fun c y => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      congr 1
      have hinner :
          (i.stalkMap z).hom (algebraMap k (X.presheaf.stalk x) c) =
            algebraMap k (Z.presheaf.stalk z) c := by
        simpa [x, RingHom.comp_apply] using RingHom.congr_fun hcomp c
      rw [IsScalarTower.algebraMap_apply k (X.presheaf.stalk x)
          (ResidueField (X.presheaf.stalk x)) c,
        ResidueField.algebraMap_eq, ResidueField.map_residue, hinner,
        IsScalarTower.algebraMap_apply k (Z.presheaf.stalk z)
          (ResidueField (Z.presheaf.stalk z)) c,
        ResidueField.algebraMap_eq]
  have hbij : Function.Bijective ψ := by
    refine ⟨RingHom.injective _, ?_⟩
    intro y
    obtain ⟨r, rfl⟩ := residue_surjective (R := Z.presheaf.stalk z) y
    obtain ⟨s, hs⟩ := i.stalkMap_surjective z r
    refine ⟨residue (X.presheaf.stalk x) s, ?_⟩
    rw [show ψ = AlgHom.mk' (ResidueField.map (i.stalkMap z).hom) _ from rfl,
      AlgHom.coe_mk', ResidueField.map_residue]
    exact congrArg (residue (Z.presheaf.stalk z)) hs
  let e : ResidueField (X.presheaf.stalk x) ≃ₐ[k] ResidueField (Z.presheaf.stalk z) :=
    AlgEquiv.ofBijective ψ hbij
  have htr :
      Algebra.trdeg k (ResidueField (X.presheaf.stalk x)) =
        Algebra.trdeg k (ResidueField (Z.presheaf.stalk z)) :=
    e.trdeg_eq
  set tX : WithBot ℕ∞ :=
    ((Cardinal.toENat (Algebra.trdeg k (ResidueField (X.presheaf.stalk x))) : ℕ∞) :
      WithBot ℕ∞)
  set tZ : WithBot ℕ∞ :=
    ((Cardinal.toENat (Algebra.trdeg k (ResidueField (Z.presheaf.stalk z))) : ℕ∞) :
      WithBot ℕ∞)
  have ht : tX = tZ := by
    simp [tX, tZ, htr]
  have hsum :
      ringKrullDim (Z.presheaf.stalk z) + tZ + (r : WithBot ℕ∞) =
        ringKrullDim (X.presheaf.stalk x) + tX := by
    calc
      ringKrullDim (Z.presheaf.stalk z) + tZ + (r : WithBot ℕ∞)
          = ((d - r : ℕ) : WithBot ℕ∞) + (r : WithBot ℕ∞) := by
            rw [hZ]
      _ = (d : WithBot ℕ∞) := by
            exact_mod_cast Nat.sub_add_cancel hr
      _ = ringKrullDim (X.presheaf.stalk x) + tX := by
            rw [← hX]
  rw [add_right_comm, ← ht] at hsum
  have hXcoe :
      ringKrullDim (X.presheaf.stalk x) + tX = ((d : ℕ∞) : WithBot ℕ∞) := by
    simpa using hX
  obtain ⟨dx, tx, hdx, htx, hsumE⟩ := WithBot.add_eq_coe.mp hXcoe
  have htx_ne : tx ≠ ⊤ := by
    intro htop
    apply ENat.natCast_ne_top d
    rw [← hsumE, htop, ENat.add_eq_top]
    exact Or.inr rfl
  lift tx to ℕ using htx_ne
  have hreg : IsAddRightRegular tX := by
    rw [← htx]
    exact (IsAddRightRegular.all tx).withTop.withBot
  exact hreg.eq_iff.mp hsum
