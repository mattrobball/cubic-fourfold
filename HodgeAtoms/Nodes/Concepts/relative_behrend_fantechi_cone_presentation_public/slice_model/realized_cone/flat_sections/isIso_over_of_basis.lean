module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.LinearAlgebra.Basis.Defs
import StacksFrontier.AlgebraicGeometry.Spaces.DescentLocus.EpiIsoOfEqualRank
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FiniteLocallyFreeNeighbourhoods
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# A map which hits a basis is an isomorphism over an object

Let `V` be an object of a ringed site with commutative rings of sections and `f : M ⟶ N` a map of
sheaves of modules. If `M` is free of rank `n` over `V` and `n` sections of `M` over `V` are sent
to sections of `N` which restrict to a basis over every object above `V`, then `f` is an
isomorphism over `V`.
-/

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u

/-- A linear map between modules over a commutative ring, the source free of rank `n`, which sends
some family of `n` vectors to a basis is bijective. -/
theorem bijective_of_linearEquiv_of_basis {A : Type u} [Ring A] (hA : ∀ a b : A, a * b = b * a)
    {P Q : Type u} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] {n : ℕ}
    (g : P →ₗ[A] Q) (θ : P ≃ₗ[A] (Fin n → A)) (s : Fin n → P) (b : Module.Basis (Fin n) A Q)
    (hb : ∀ i, b i = g (s i)) : Function.Bijective g := by
  have hs : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨s i, (hb i).symm⟩
  letI : CommRing A := { (inferInstance : Ring A) with mul_comm := hA }
  exact ⟨Stacks.SheafOfModules.injective_of_surjective_of_linearEquiv_fin g θ b.equivFun hs, hs⟩

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Let `M` be free of rank `n` over `V`, and let `s` be `n` sections of `M` over `V` whose images
under `f` restrict to a basis of the sections of `N` over every object above `V`. Then `f` is an
isomorphism over `V`. -/
theorem isIso_over_of_basis (hcomm : ∀ (X : Cᵒᵖ) (a b : R.obj.obj X), a * b = b * a)
    {M N : SheafOfModules.{u} R} (f : M ⟶ N) (V : C) {n : ℕ}
    (e : M.over V ≅ SheafOfModules.free (ULift.{u} (Fin n)))
    (s : Fin n → M.val.obj (op V))
    (b : ∀ (W : C) (_ : W ⟶ V), Module.Basis (Fin n) (R.obj.obj (op W)) (N.val.obj (op W)))
    (hb : ∀ (W : C) (a : W ⟶ V) (i : Fin n),
      b W a i = N.val.map a.op (f.val.app (op V) (s i))) :
    IsIso ((SheafOfModules.overFunctor R V).map f) := by
  let σ := (SheafOfModules.free.generatingSections (R := R.over V) (ULift.{u} (Fin n))).ofEpi e.inv
  haveI : IsIso σ.π :=
    Stacks.AlgebraicGeometry.SheafOfModules.isIso_ofEpi_free_generatingSections_π _ e
  obtain ⟨θ, -⟩ := Stacks.AlgebraicGeometry.SheafOfModules.exists_sectionsLinearEquiv_of_isIso_π σ
    (n := n) Equiv.ulift
  have hbij : ∀ (W : C) (_ : W ⟶ V), Function.Bijective (f.val.app (op W)) := fun W a =>
    bijective_of_linearEquiv_of_basis (hcomm (op W)) (f.val.app (op W)).hom (θ W a)
      (fun i => M.val.map a.op (s i)) (b W a) fun i =>
        (hb W a i).trans (PresheafOfModules.naturality_apply f.val a.op (s i)).symm
  haveI : IsIso ((SheafOfModules.toSheaf (R.over V) ⋙ sheafToPresheaf _ _).map
      ((SheafOfModules.overFunctor R V).map f)) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun W => ?_
    exact (ConcreteCategory.isIso_iff_bijective _).2 (hbij W.unop.left W.unop.hom)
  exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf (R.over V) ⋙ sheafToPresheaf _ _)

end HodgeAtoms.Stack
