module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_fiber_product_global_functions
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.structure_sheaf_scheme_chart_sections
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections

/-!
# Laurent monomials are a basis over an affine chart

The functions on the product of a split torus with an affine scheme `U` are free over the
functions on `U` on the Laurent monomials.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Let `U` be an affine scheme over `S`, `A` an algebraic space isomorphic to `U` and `b` the
family of functions on `T ×_S U` (with `T` the split torus of rank `r`) that are the pullbacks of
the Laurent monomials. Every function on `T ×_S U` is a unique finite sum of products of `b i`
with functions pulled back from `A`. -/
@[blueprint "split_torus_chart_monomial_basis"]
theorem splitTorusMonomial_chart_basis {S U : Scheme.{u}} [IsAffine U] (f : U ⟶ S) (r : ℕ)
    {A : AlgSpace.{u}} (e : A ≅ AlgSpace.ofScheme.obj U)
    (b : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) → globalFunctions
      (AlgSpace.ofScheme.obj (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)).obj)
    (hb : ∀ i, (b i).val ((yoneda.obj
        (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)).elementsMk
          (op (pullback (splitTorusOver S (ULift.{u} (Fin r))).X.hom f)) (𝟙 _)) =
      (Scheme.Γ.map (pullback.fst (splitTorusOver S (ULift.{u} (Fin r))).X.hom f).op)
        (splitTorusMonomial S (fun j : Fin r => i.down.toAdd j))) :
    Function.Bijective (fun c : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
        globalFunctions A.obj => c.sum fun i a => globalFunctionsMap
          (AlgSpace.ofScheme.map (pullback.snd (splitTorusOver S (ULift.{u} (Fin r))).X.hom f) ≫
            e.inv).hom a * b i) := by
  classical
  let T := (splitTorusOver S (ULift.{u} (Fin r))).X
  let Z := pullback T.hom f
  let q : AlgSpace.ofScheme.obj Z ⟶ A := AlgSpace.ofScheme.map (pullback.snd T.hom f) ≫ e.inv
  obtain ⟨eT, he1, he2⟩ := splitTorusFiberProductGlobalFunctions_tracked (S := S) (U := U) f (r := r)
  let p : A.obj ≅ yoneda.obj U :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := (congrArg InducedCategory.Hom.hom e.hom_inv_id :)
      inv_hom_id := (congrArg InducedCategory.Hom.hom e.inv_hom_id :) }
  let ρU : globalFunctions A.obj ≃+* Γ(U, ⊤) := globalFunctionsEquivOfIso p
  let ρZ : globalFunctions (AlgSpace.ofScheme.obj Z).obj ≃+* Γ(Z, ⊤) :=
    representedGlobalSectionsEvaluation Z
  have hρU : ∀ a : globalFunctions A.obj,
      ρU a = a.val (A.obj.elementsMk (op U) (e.inv.hom.app (op U) (𝟙 U))) := fun a => by
    change globalFunctionsEquivOfIso p a = _
    rw [globalFunctionsEquivOfIso_apply, representedGlobalSectionsEvaluation_apply,
      globalFunctionsMap_apply_val]
    rfl
  have hq : ∀ a : globalFunctions A.obj, ρZ (globalFunctionsMap q.hom a) =
      (Scheme.Γ.map (pullback.snd T.hom f).op) (ρU a) := fun a => by
    refine (representedGlobalSectionsEvaluation_apply Z (globalFunctionsMap q.hom a)).trans ?_
    rw [globalFunctionsMap_apply_val, hρU]
    refine Eq.trans ?_ (globalFunctions_val_map a (pullback.snd T.hom f)
      (e.inv.hom.app (op U) (𝟙 U)))
    have hy : q.hom.app (op Z) (𝟙 Z) =
        A.obj.map (pullback.snd T.hom f).op (e.inv.hom.app (op U) (𝟙 U)) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply e.inv.hom (pullback.snd T.hom f).op (𝟙 U))
      exact congrArg (e.inv.hom.app (op Z)) ((Category.id_comp (pullback.snd T.hom f)).trans
        (Category.comp_id (pullback.snd T.hom f)).symm)
    exact congrArg (β := Γ(Z, ⊤)) (fun y : A.obj.obj (op Z) =>
      a.val (A.obj.elementsMk (op Z) y)) hy
  have hfΛ : Function.Bijective
      (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        Multiplicative.toAdd i.down) := by
    refine ⟨fun i j h => ?_, fun χ => ⟨ULift.up (Multiplicative.ofAdd χ), rfl⟩⟩
    obtain ⟨x⟩ := i
    obtain ⟨y⟩ := j
    exact congrArg ULift.up h
  let eΛ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) ≃
      Multiplicative (Fin r →₀ ℤ) := Equiv.ofBijective _ hfΛ
  have hsingle : ∀ (i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)))
      (a : globalFunctions A.obj), eT (ρZ (globalFunctionsMap q.hom a * b i)) =
        MonoidAlgebra.single (eΛ i) (ρU a) := by
    intro i a
    have hbi : ρZ (b i) = (Scheme.Γ.map (pullback.fst T.hom f).op)
        (splitTorusMonomial S (fun j : Fin r => i.down.toAdd j)) :=
      (representedGlobalSectionsEvaluation_apply Z (b i)).trans (hb i)
    refine (congrArg eT (map_mul ρZ _ _)).trans ((map_mul eT _ _).trans ?_)
    refine (congrArg₂ (· * ·) ((congrArg eT (hq a)).trans (he2 (ρU a)))
      ((congrArg eT hbi).trans (he1 _))).trans ?_
    have hidx : Multiplicative.ofAdd
        (Finsupp.equivFunOnFinite.symm (fun j : Fin r => i.down.toAdd j)) = eΛ i := by
      have h1 : Finsupp.equivFunOnFinite.symm (fun j : Fin r => i.down.toAdd j) =
          Multiplicative.toAdd (Multiplicative.toAdd i.down) := by
        ext j
        rfl
      rw [h1]
      exact ofAdd_toAdd _
    rw [hidx, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  let L₁ : (ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
      globalFunctions A.obj) →+ MonoidAlgebra Γ(U, ⊤) (Multiplicative (Fin r →₀ ℤ)) :=
    (AddMonoidHom.mk' (fun z => eT (ρZ z)) fun x y =>
      (congrArg eT (map_add ρZ x y)).trans (map_add eT _ _)).comp
      (Finsupp.liftAddHom fun i => AddMonoidHom.mk'
        (fun a => globalFunctionsMap q.hom a * b i) fun x y => by rw [map_add, add_mul])
  let E := (Finsupp.mapRange.equiv ρU.toEquiv (map_zero ρU)).trans
    (Finsupp.equivCongrLeft eΛ)
  let L₂ : (ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) →₀
      globalFunctions A.obj) →+ MonoidAlgebra Γ(U, ⊤) (Multiplicative (Fin r →₀ ℤ)) :=
    AddMonoidHom.mk' (fun c => MonoidAlgebra.ofCoeff
      (Finsupp.equivMapDomain eΛ (Finsupp.mapRange ρU (map_zero ρU) c))) fun x y => by
        rw [← MonoidAlgebra.ofCoeff_add]
        refine congrArg MonoidAlgebra.ofCoeff ?_
        ext i
        simp only [Finsupp.equivMapDomain_apply, Finsupp.mapRange_apply, Finsupp.add_apply, map_add]
  have hL₂ : Function.Bijective L₂ := MonoidAlgebra.coeffEquiv.symm.bijective.comp E.bijective
  have hL : L₁ = L₂ := by
    refine Finsupp.addHom_ext fun i a => ?_
    refine Eq.trans (b := eT (ρZ (globalFunctionsMap q.hom a * b i))) ?_ ?_
    · exact congrArg (fun z => eT (ρZ z)) (Finsupp.liftAddHom_apply_single _ i a)
    · refine (hsingle i a).trans ?_
      change _ = MonoidAlgebra.ofCoeff
        (Finsupp.equivMapDomain eΛ (Finsupp.mapRange ρU (map_zero ρU) (Finsupp.single i a)))
      rw [Finsupp.mapRange_single, Finsupp.equivMapDomain_single, MonoidAlgebra.ofCoeff_single]
  have h1 : Function.Bijective L₁ := hL ▸ hL₂
  exact ((eT.bijective.comp ρZ.bijective).of_comp_iff' _).mp h1

end HodgeAtoms
