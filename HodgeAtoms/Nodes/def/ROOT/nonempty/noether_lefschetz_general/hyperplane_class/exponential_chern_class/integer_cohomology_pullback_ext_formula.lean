module

public meta import HodgeAtoms.Blueprint.Attr

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.Topology.Sheaves.Functors
public import TauCeti.Topology.Sheaves.Cohomology.Instances

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace HodgeAtoms

/-- The integer cohomology pullback in its earlier form: a class `x ∈ Extⁿ(ℤ_Y, ℤ_Y)` goes to the
image of `x` under the exact inverse-image functor `f⁻¹`, with both coefficient objects
transported along the isomorphism `f⁻¹ ℤ_Y ≅ ℤ_X` given by uniqueness of left adjoints to global
sections. -/
@[blueprint "integer_cohomology_pullback_ext_formula"]
theorem integer_cohomology_pullback_ext_formula {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (x : CategoryTheory.Sheaf.H
      ((CategoryTheory.constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
        (AddCommGrpCat.of (ULift ℤ))) n) :
    let α := (Adjunction.leftAdjointUniq
      ((CategoryTheory.constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
          CategoryTheory.Limits.isTerminalTop).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f))
      (CategoryTheory.constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
        CategoryTheory.Limits.isTerminalTop)).app (AddCommGrpCat.of (ULift ℤ))
    let c := (Opens.map f).sheafPullbackConstantSheafIso AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)
      (AddCommGrpCat.of (ULift ℤ))
    ((CategoryTheory.Sheaf.H.map c.hom n).comp
      (CategoryTheory.Sheaf.H.pullback
        ((Opens.map f).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))
        c.inv _ n)) x =
      ((Abelian.Ext.mk₀ α.inv).comp
        (x.mapExactFunctor ((Opens.map f).sheafPullback AddCommGrpCat.{u}
          (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X))) (zero_add n)).comp
        (Abelian.Ext.mk₀ α.hom) (add_zero n) := by
  intro α c
  have hinv : c.inv = α.inv := by
    apply ((CategoryTheory.constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      CategoryTheory.Limits.isTerminalTop).homEquiv _ _).injective
    have h1 := (Opens.map f).constantSheafAdj_homEquiv_sheafPullbackConstantSheafIso_inv_comp_map
      (A := AddCommGrpCat.{u}) (J := Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X)
      (T := (⊤ : Opens Y)) CategoryTheory.Limits.isTerminalTop
      CategoryTheory.Limits.isTerminalTop
      (X := AddCommGrpCat.of (ULift ℤ)) (𝟙 _)
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Adjunction.homEquiv_id] at h1
    change ((CategoryTheory.constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      CategoryTheory.Limits.isTerminalTop).homEquiv _ _) c.inv = _ at h1
    refine h1.trans ?_
    symm
    change ((CategoryTheory.constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
      CategoryTheory.Limits.isTerminalTop).homEquiv _ _)
      ((((CategoryTheory.constantSheafAdj (Opens.grothendieckTopology Y) AddCommGrpCat.{u}
          CategoryTheory.Limits.isTerminalTop).comp
        (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f)).leftAdjointUniq
        (CategoryTheory.constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{u}
          CategoryTheory.Limits.isTerminalTop)).inv.app (AddCommGrpCat.of (ULift ℤ))) = _
    erw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_leftAdjointUniq_hom_app]
    exact Adjunction.comp_unit_app _ _ _
  have hhom : c.hom = α.hom := by
    apply (cancel_mono c.inv).mp
    rw [c.hom_inv_id, hinv]
    exact α.hom_inv_id.symm
  simp only [AddMonoidHom.comp_apply]
  rw [CategoryTheory.Sheaf.H.map_apply, CategoryTheory.Sheaf.H.pullback_apply, hinv, hhom]
  rfl

end HodgeAtoms
