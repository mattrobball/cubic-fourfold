module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation.precomp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

theorem dmStageSummand {X Y : StackInGroupoids.{0}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {E A B L : DerivedCategory (DifferentialStackModules X)}
    {D M : DerivedCategory (DifferentialStackModules Y)}
    (i : A ⟶ E) (j : B ⟶ E) (s : IsIso (biprod.desc i j))
    (κ : (dmStackDerivedPullback g hX hY).obj E ≅ D)
    (ψ : D ⟶ M)
    {φ : E ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L}
    {χ : A ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj L}
    (hi : χ = i ≫ φ) (hj : j ≫ φ = 0)
    {u : (DerivedCategory.TStructure.t.truncGE (-1)).obj
      ((dmStackDerivedPullback g hX hY).obj L) ⟶ M}
    (hk : κ.hom ≫ ψ = dmTruncatedPullback g hX hY φ ≫ u) :
    let P := dmStackDerivedPullback g hX hY
    IsIso (biprod.desc (P.map i ≫ κ.hom) (P.map j ≫ κ.hom)) ∧
    (P.map i ≫ κ.hom) ≫ ψ = dmTruncatedPullback g hX hY χ ≫ u ∧
    (P.map j ≫ κ.hom) ≫ ψ = 0 := by
  intro P
  haveI : P.Additive := dmStackDerivedPullback_additive g hX hY
  have := preservesBinaryBiproducts_of_preservesBinaryProducts P
  refine ⟨?_, ?_, ?_⟩
  · have e : biprod.desc (P.map i ≫ κ.hom) (P.map j ≫ κ.hom) =
        (P.mapBiprod A B).inv ≫ P.map (biprod.desc i j) ≫ κ.hom := by
      rw [← Category.assoc, biprod.mapBiprod_inv_map_desc]
      apply biprod.hom_ext' <;> simp
    rw [e]
    infer_instance
  · rw [Category.assoc, hk, ← Category.assoc, hi, dmTruncatedPullback_precomp]
  · rw [Category.assoc, hk, ← Category.assoc, ← dmTruncatedPullback_precomp, hj,
      dmTruncatedPullback_zero, zero_comp]

end HodgeAtoms
