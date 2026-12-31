module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Invertibility of a character minus one can be checked on the scheme points
of the étale charts before sheafification. -/
theorem bigJFixed_monomial_sub_iso {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ)
    (h : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      IsUnit ((Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ) - 1)) :
    IsIso (dmMonomialEndo f χ - 𝟙 _) := by
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  let J := etaleTopology R.toSchPseudofunctor
  let P := structurePresheaf R.toSchPseudofunctor
  let M := SheafOfModules.unit F
  let a : M ⟶ M := dmMonomialEndo f χ - 𝟙 _
  change IsIso a
  rw [← M.unitHomEquiv.symm_apply_apply a]
  apply TauCeti.SheafOfModules.isIso_unitHomEquiv_symm
  intro U
  let V := U.unop.V.obj
  let b : globalFunctions V := (show globalFunctions V from (dmMonomialPresheafSection f χ).val U) - 1
  have hb (j : V.Elements) : IsUnit (b.val j) := h U j
  let g : globalFunctions V := ⟨fun j => ↑((hb j).unit⁻¹), by
    intro j k e
    let φ := (Functor.Elements.π V ⋙ Scheme.Γ).map e
    have he : φ (b.val j) = b.val k := b.property e
    change φ _ = _
    apply (hb k).mul_right_inj.mp
    rw [← he,← map_mul,(hb j).mul_val_inv,map_one,he,(hb k).mul_val_inv]⟩
  have hu : IsUnit b := IsUnit.of_mul_eq_one g (by
    apply Subtype.ext
    funext j
    exact (hb j).mul_val_inv)
  have hv : (show F.obj.obj U from (M.unitHomEquiv a).val U) = (toSheafify J P).app U b := by
    have hd := dmMonomialEndo_unitHomEquiv_val f χ U
    change (show F.obj.obj U from (M.unitHomEquiv (dmMonomialEndo f χ)).val U) - 1 = _
    unfold b
    rw [map_sub,map_one,hd]
  change Function.Bijective (fun r : F.obj.obj U => r * (show F.obj.obj U from (M.unitHomEquiv a).val U))
  rw [hv]
  change Function.Bijective (fun r : (sheafify J P).obj U => r * ((toSheafify J P).app U).hom b)
  have u := hu.map ((toSheafify J P).app U).hom
  exact ⟨fun _ _ h => u.mul_left_inj.mp h, fun r => ⟨r * ↑(u.unit⁻¹), (mul_assoc _ _ _).trans ((congrArg (r * ·) u.val_inv_mul).trans (mul_one r))⟩⟩
end HodgeAtoms
