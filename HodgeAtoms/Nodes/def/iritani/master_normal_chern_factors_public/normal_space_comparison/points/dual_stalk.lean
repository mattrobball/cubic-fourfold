module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.InternalHom.FinitePresentation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dual.Lemmas
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.dualFibre

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- For a finitely presented sheaf `M` and a sheaf `E` isomorphic to its dual, the stalk of `E` at
a point is the dual of the stalk of `M`, and the pairing of a section of `E` with a section of `M`
is a regular function. -/
theorem exists_dualStalkEquiv {Y : Scheme.{0}} (M E : Y.Modules) [M.IsFinitePresentation]
    (ε : E ≅ SheafOfModules.dual M) :
    ∃ ν : ∀ z : Y, E.presheaf.stalk z
        ≃ₗ[Y.presheaf.stalk z] Module.Dual (Y.presheaf.stalk z) (M.presheaf.stalk z),
      ∀ (U : Y.Opens) (t : Γ(E, U)) (W : Y.Opens) (_ : W ≤ U) (s : Γ(M, W)),
        ∃ g : Γ(Y, W), ∀ (z : Y) (hU : z ∈ U) (hW : z ∈ W),
          ν z (E.presheaf.germ U z hU t) (M.presheaf.germ W z hW s) =
            Y.presheaf.germ W z hW g := by
  let D : Y.Modules := SheafOfModules.dual M
  let O : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  have hO : ∀ z : Y, ∃ e : O.presheaf.stalk z ≃ₗ[Y.presheaf.stalk z] Y.presheaf.stalk z,
      ∀ (U : Y.Opens) (hx : z ∈ U) (s : Γ(O, U)),
        e (O.presheaf.germ U z hx s) = Y.presheaf.germ U z hx s :=
    fun z => exists_unitStalkLinearEquiv z
  choose eU heU using hO
  let ihomE : ∀ z : Y, D.presheaf.stalk z ≃ₗ[Y.presheaf.stalk z]
      (M.presheaf.stalk z →ₗ[Y.presheaf.stalk z] O.presheaf.stalk z) :=
    fun z => SheafOfModules.ihomStalkEquiv M (SheafOfModules.unit Y.ringCatSheaf) z
  let ePost : ∀ z : Y, (M.presheaf.stalk z →ₗ[Y.presheaf.stalk z] O.presheaf.stalk z) ≃ₗ[
        Y.presheaf.stalk z] Module.Dual (Y.presheaf.stalk z) (M.presheaf.stalk z) := fun z =>
    LinearEquiv.arrowCongr (LinearEquiv.refl (Y.presheaf.stalk z) (M.presheaf.stalk z)) (eU z)
  let ε' : E ≅ D := ε
  let εz : ∀ z : Y, E.presheaf.stalk z ≃ₗ[Y.presheaf.stalk z] D.presheaf.stalk z := fun z =>
    LinearEquiv.ofLinearMap (Scheme.Modules.Hom.stalkₗ ε'.hom z)
      (Scheme.Modules.Hom.stalkₗ ε'.inv z)
      (by rw [← Scheme.Modules.Hom.stalkₗ_comp, ε'.inv_hom_id, Scheme.Modules.Hom.stalkₗ_id])
      (by rw [← Scheme.Modules.Hom.stalkₗ_comp, ε'.hom_inv_id, Scheme.Modules.Hom.stalkₗ_id])
  refine ⟨fun z => ((εz z).trans (ihomE z)).trans (ePost z), ?_⟩
  intro U t W hWU s
  refine ⟨(M.ihomObjEquiv (SheafOfModules.unit Y.ringCatSheaf) U
    (Scheme.Modules.Hom.app ε'.hom U t)).val.app (op (Over.mk (homOfLE hWU))) s,
    fun z hU hW => ?_⟩
  refine Eq.trans ?_ (heU z W hW _)
  refine congrArg (eU z) ?_
  refine Eq.trans ?_ (SheafOfModules.ihomStalkComparison_germ_apply M
    (SheafOfModules.unit Y.ringCatSheaf) z U hU (Scheme.Modules.Hom.app ε'.hom U t) W
    (homOfLE hWU) hW s)
  refine (congrArg (fun y => ihomE z y (M.presheaf.germ W z hW s))
    (Scheme.Modules.Hom.stalkₗ_germ ε'.hom U z hU t)).trans ?_
  exact LinearMap.congr_fun (SheafOfModules.ihomStalkEquiv_apply M
    (SheafOfModules.unit Y.ringCatSheaf) z _) _

/-- A basis of the dual of a finite free module comes from a basis of the module: there are
elements dual to it, and every element is the combination of them with its values as
coefficients. -/
theorem exists_dual_family {B M E : Type} [CommRing B] [AddCommGroup M] [Module B M]
    [AddCommGroup E] [Module B E] [Module.Free B M] [Module.Finite B M] {r : ℕ}
    (ν : E ≃ₗ[B] Module.Dual B M) (β : Module.Basis (Fin r) B E) :
    ∃ m : Fin r → M, (∀ k l, ν (β k) (m l) = if k = l then 1 else 0) ∧
      ∀ x, x = ∑ k, ν (β k) x • m k := by
  classical
  let b := β.map ν
  let ev := Module.evalEquiv B M
  have hev : ∀ (x : M) (f : Module.Dual B M), ev x f = f x := fun x f => by
    simp [ev]
  have h1 : ∀ k l, ν (β k) (ev.symm (b.coord l)) = if k = l then 1 else 0 := by
    intro k l
    rw [← hev, ev.apply_symm_apply, Module.Basis.coord_apply,
      show ν (β k) = b k from (Module.Basis.map_apply β ν k).symm, Module.Basis.repr_self,
      Finsupp.single_apply]
  refine ⟨fun l => ev.symm (b.coord l), h1, fun x => ?_⟩
  apply ev.injective
  refine b.ext fun j => ?_
  rw [hev, hev, show b j = ν (β j) from Module.Basis.map_apply β ν j, map_sum]
  simp only [map_smul, h1, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

end HodgeAtoms
