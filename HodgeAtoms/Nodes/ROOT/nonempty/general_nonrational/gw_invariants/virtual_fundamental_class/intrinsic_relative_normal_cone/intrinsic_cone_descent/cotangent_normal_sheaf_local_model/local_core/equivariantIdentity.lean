module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Cones

set_option backward.isDefEq.respectTransparency false in
/-- An action intertwines with itself by the identity transformation. -/
theorem exists_equivariantIdentity {S : Scheme.{0}} {X Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (Stack.schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π p) :
    ∃ e : EquivariantMorphism A A, e.φ = 𝟙 Z.toSchPseudofunctor := by
  refine ⟨⟨𝟙 _, Bicategory.leftUnitor π, Bicategory.rightUnitor A.zeroSection,
    fun T s => Iso.refl (A.m T s), ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro T R f s z
    change 𝟙 _ ≫ (A.m R (f.appTop s)).map (𝟙 _ ≫ 𝟙 _) ≫
        scalarActionPullbackAt π p A.action f s (A.restrictSection f s) z =
      scalarActionPullbackAt π p A.action f s (A.restrictSection f s) z ≫
        (𝟙 _ ≫ 𝟙 _) ≫ (Z.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (𝟙 _)
    simp only [Category.id_comp, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id]
  · intro T z
    exact Category.comp_id _
  · intro T z
    change (A.zeroIso T).hom.app z ≫ 𝟙 _ =
      𝟙 _ ≫ (A.zeroIso T).hom.app z ≫ (A.zeroSection.app ⟨op T⟩).toFunctor.map (𝟙 _)
    simp only [Category.id_comp, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  · intro T s t z
    change 𝟙 _ ≫ (A.assocIso T s t).hom.app z =
      (A.assocIso T s t).hom.app z ≫ 𝟙 _ ≫ (A.m T s).map (𝟙 _)
    simp only [Category.id_comp, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

end HodgeAtoms.Cones
