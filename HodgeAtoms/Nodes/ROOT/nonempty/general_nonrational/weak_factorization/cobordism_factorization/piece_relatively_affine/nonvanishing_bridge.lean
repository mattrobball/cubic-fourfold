module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCongr

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The Stacks nonvanishing open of a global section of an invertible module is
the TauCeti nonvanishing locus: a point lies in either exactly when the germ of
the section generates the stalk. -/
theorem nonvanishingOpen_eq_nonvanishingLocus {X : Scheme} (L : X.Modules)
    [Stacks.Ample.IsInvertibleModule X L]
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L] (s : Γ(L, ⊤)) :
    (Stacks.NonvanishingOpen.nonvanishingOpen X L s : X.Opens) = L.nonvanishingLocus s := by
  ext x
  haveI : Module.Free (X.presheaf.stalk x) (L.presheaf.stalk x) :=
    AlgebraicGeometry.Scheme.Modules.free_stalk_of_isInvertible L x
  have hfin : Module.finrank (IsLocalRing.ResidueField (X.presheaf.stalk x))
      (TensorProduct (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (L.presheaf.stalk x)) = 1 :=
    Module.finrank_baseChange.trans (finrank_stalk_of_isInvertible L x)
  have hfin2 : Module.Finite (X.presheaf.stalk x) (L.presheaf.stalk x) :=
    Module.finite_of_finrank_eq_succ (finrank_stalk_of_isInvertible L x)
  have hfibre : ((1 : IsLocalRing.ResidueField (X.presheaf.stalk x)) ⊗ₜ[X.presheaf.stalk x]
        (L.presheaf.germ ⊤ x trivial s) ≠ 0) ↔
      L.presheaf.germ ⊤ x trivial s ∉
        IsLocalRing.maximalIdeal (X.presheaf.stalk x) • (⊤ : Submodule (X.presheaf.stalk x) (L.presheaf.stalk x)) := by
    have h1 : TensorProduct.quotTensorEquivQuotSMul (L.presheaf.stalk x)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        ((1 : IsLocalRing.ResidueField (X.presheaf.stalk x)) ⊗ₜ[X.presheaf.stalk x]
          (L.presheaf.germ ⊤ x trivial s)) =
        Submodule.Quotient.mk (L.presheaf.germ ⊤ x trivial s) := by
      have hone : (1 : IsLocalRing.ResidueField (X.presheaf.stalk x)) =
          Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
            (1 : X.presheaf.stalk x) :=
        (map_one (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (X.presheaf.stalk x)))).symm
      rw [hone, TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul]
    have h2 : (((1 : IsLocalRing.ResidueField (X.presheaf.stalk x)) ⊗ₜ[X.presheaf.stalk x]
          (L.presheaf.germ ⊤ x trivial s)) ≠ 0) ↔
        TensorProduct.quotTensorEquivQuotSMul (L.presheaf.stalk x)
          (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
          ((1 : IsLocalRing.ResidueField (X.presheaf.stalk x)) ⊗ₜ[X.presheaf.stalk x]
            (L.presheaf.germ ⊤ x trivial s)) ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).symm
    rw [h2, h1]
    exact not_congr (Submodule.Quotient.mk_eq_zero
      (IsLocalRing.maximalIdeal (X.presheaf.stalk x) • (⊤ : Submodule (X.presheaf.stalk x) (L.presheaf.stalk x))))
  show x ∈ Stacks.NonvanishingOpen.nonvanishingOpen X L s ↔ x ∈ L.nonvanishingLocus s
  rw [Scheme.Modules.mem_nonvanishingLocus_iff_of_mem (U := (⊤ : X.Opens)) (x := x) (s := s)
    trivial]
  show x ∈ Stacks.Ample.nonvanishingLocus L s ↔ _
  rw [← Stacks.AmpleBridge.nonvanishingLocus_sectionsOfTop]
  exact (Stacks.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_iff L s x).trans
    (((TauCeti.IsLocalRing.span_singleton_eq_top_iff_one_tmul_ne_zero hfin _).trans hfibre).symm)

end HodgeAtoms
