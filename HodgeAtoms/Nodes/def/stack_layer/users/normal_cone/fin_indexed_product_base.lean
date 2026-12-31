module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space

/-! # The singleton indexed relative 2-fibre product is the scheme itself -/

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The indexed relative 2-fibre product of a single scheme `h_{Q 0} ⟶ S` over any stack
pseudofunctor `S` (no algebraic or representability hypothesis) is represented by the scheme
`Q 0` itself as an algebraic space, with identity equivalence, the given map and identity
projection. -/
@[blueprint "def.stack_layer.users.normal_cone.fin_indexed_product_base"]
theorem finIndexedProductBase
    (S : StackInGroupoids.{u}) (Q : Fin 1 → Scheme.{u})
    (g : ∀ j, (schemeStack (Q j)).toSchPseudofunctor ⟶ S.toSchPseudofunctor) :
    let data := indexedRelativeTwoFibreProductData 0 (Equiv.refl _) S.toSchPseudofunctor Q g
    let X := AlgSpace.ofScheme.obj (Q 0)
    let q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor := g 0
    let e : Bicategory.Equivalence data.1 (ofAlgSpace X).toSchPseudofunctor :=
      Bicategory.Equivalence.id data.1
    let baseCompat : e.hom ≫ q ≅ data.2.1 := Bicategory.leftUnitor _
    let πX : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack (Q 0)).toSchPseudofunctor := 𝟙 _
    let cohX : πX ≫ g 0 ≅ q := Bicategory.leftUnitor _
    let projCompat : e.hom ≫ πX ≅ (data.2.2 0).1 := Bicategory.leftUnitor _
    (Bicategory.whiskerRightIso projCompat (g 0) ≪≫ (data.2.2 0).2) =
      Bicategory.associator e.hom πX (g 0) ≪≫
        Bicategory.whiskerLeftIso e.hom cohX ≪≫ baseCompat := by
  intro data X q e baseCompat πX cohX projCompat
  show Bicategory.whiskerRightIso (Bicategory.leftUnitor (𝟙 _)) (g 0) ≪≫ λ_ (g 0) = _
  apply Iso.ext
  show ((λ_ (𝟙 _)).hom ▷ (g 0)) ≫ (λ_ (g 0)).hom =
    (α_ _ _ _).hom ≫ ((𝟙 _ ◁ (λ_ (g 0)).hom) ≫ (λ_ (g 0)).hom)
  rw [Bicategory.unitors_equal, ← Bicategory.triangle_assoc_comp_left, Category.assoc]

end HodgeAtoms.Stack
