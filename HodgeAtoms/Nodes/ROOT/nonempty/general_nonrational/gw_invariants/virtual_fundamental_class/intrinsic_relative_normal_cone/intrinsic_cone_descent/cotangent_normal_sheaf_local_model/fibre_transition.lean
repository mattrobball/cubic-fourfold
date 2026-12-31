module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data

public section

open CategoryTheory AlgebraicGeometry Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Transport restriction through the two chart equivalences. The same morphism
compares the atlases whenever their images in the normal fibre agree. -/
theorem exists_normalFibreTransition
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX)
    {c' c : RelativeConeEmbeddingChart p} (h : c'.U ⟶ c.U)
    (cell : (show (schemeStack c'.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor
      from c'.toSource) ≅ HodgeAtoms.schemeStackMap h ≫ c.toSource) :
    let R := normalFibreRestriction model.projection c.toSource c'.toSource h cell.symm
    let a := (model.equivariant c).φ
    let b := (model.equivariant c').φ
    ∃ g : (model.quotient c').X.toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor,
      Nonempty (b ≫ R ≅ g ≫ a) ∧
      ∀ {T : Scheme.{0}}
        (z : (schemeStack T).toSchPseudofunctor ⟶ (model.quotient c').X.toSchPseudofunctor)
        (y : (schemeStack T).toSchPseudofunctor ⟶ (model.quotient c).X.toSchPseudofunctor),
        Nonempty (z ≫ g ≅ y) ↔ Nonempty (z ≫ b ≫ R ≅ y ≫ a) := by
  intro R a b
  let e := model.equivalence c
  have ha : a = e.hom := model.equivariantEquivalence c
  let F := b ≫ R
  let g := F ≫ e.inv
  have sq : F ≅ g ≫ a :=
    (ρ_ F).symm ≪≫ whiskerLeftIso F e.counit.symm ≪≫
      (α_ F e.inv e.hom).symm ≪≫ whiskerLeftIso g (eqToIso ha.symm)
  refine ⟨g, ⟨sq⟩, ?_⟩
  intro T z y
  constructor
  · rintro ⟨t⟩
    exact ⟨whiskerLeftIso z sq ≪≫ (α_ z g a).symm ≪≫ whiskerRightIso t a⟩
  · rintro ⟨t⟩
    exact ⟨(α_ z F e.inv).symm ≪≫ whiskerRightIso t e.inv ≪≫
      whiskerRightIso (whiskerLeftIso y (eqToIso ha)) e.inv ≪≫
      α_ y e.hom e.inv ≪≫ whiskerLeftIso y e.unit.symm ≪≫ ρ_ y⟩

end HodgeAtoms.Stack
