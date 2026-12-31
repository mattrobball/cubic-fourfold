module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.free_frame
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Count the free coordinates of a dual presentation on a pointed affine chart. -/
theorem regularSpecialization_basisRank {X : StackInGroupoids.{0}}
    (M : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck)
    [IsAffine x.base] (z : x.base) {B : Type} [AddCommGroup B] [Module Γ(x.base, ⊤) B]
    (j : M.carrier.val.obj (op x) ≃ₗ[Γ(x.base, ⊤)] Module.Dual Γ(x.base, ⊤) B)
    {n : ℕ} (b : Module.Basis (Fin n) Γ(x.base, ⊤) B) :
    n = (M.pullback x).rank z := by
  let e := (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (M.pullbackIso x)
  let V := (FiniteLocallyFreeSheaf.pullback (𝟙 x : x ⟶ x).base).obj (M.pullback x)
  let L := (Scheme.Modules.pullback (𝟙 x : x ⟶ x).base).obj (M.pullback x).obj
  let l : Γ(L, ⊤) ≃ₗ[Γ(x.base, ⊤)] M.carrier.val.obj (op x) :=
    LinearEquiv.ofBijective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv)
  let c := b.dualBasis.map (l.trans j).symm
  let := Module.Free.of_basis c
  let := Module.Finite.of_basis c
  let h := isAffineOpen_top x.base
  let y : (⊤ : x.base.Opens) := ⟨z, trivial⟩
  have : Nontrivial Γ(x.base, ⊤) := ⟨⟨0,1, fun e => (h.primeIdealOf y).isPrime.ne_top (Ideal.eq_top_iff_one _ |>.mpr (e ▸ (h.primeIdealOf y).asIdeal.zero_mem))⟩⟩
  have hr := V.rankAtStalk_sections h (h.primeIdealOf y)
  rw [h.fromSpec_primeIdealOf] at hr
  unfold V at hr
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.rank_pullback_apply] at hr
  rw [Module.rankAtStalk_eq_finrank_of_free,
    Module.finrank_eq_card_basis c, Fintype.card_fin] at hr
  exact hr
end HodgeAtoms.Stack
