module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_base
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step

/-! # Finite relative products of schemes over an algebraic stack are algebraic spaces -/

@[expose] public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The finite indexed relative 2-fibre product of smooth representable maps `h_{P_i} ⟶ S` from
schemes to an algebraic stack `S` is represented by an algebraic space `X`, compatibly with its
map to `S` and every indexed projection with its 2-isomorphism over `S`. -/
@[blueprint "def.stack_layer.users.normal_cone.finite_product_algebraic_space_representation"]
theorem finiteProductAlgebraicSpaceRepresentation
    {I : Type*} (n : ℕ) (eI : Fin (n + 1) ≃ I)
    (S : StackInGroupoids.{u}) (hS : IsAlgebraicStack S)
    (P : I → Scheme.{u}) (f : ∀ i, StackInGroupoids.Hom (schemeStack (P i)) S)
    (hSmoothRepresentable : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (f i)) :
    let data := indexedRelativeTwoFibreProductData n eI S.toSchPseudofunctor P f
    ∃ (X : AlgSpace.{u}) (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
      (e : Bicategory.Equivalence data.1 (ofAlgSpace X).toSchPseudofunctor)
      (baseCompat : e.hom ≫ q ≅ data.2.1),
      ∀ i,
        ∃ (πX : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack (P i)).toSchPseudofunctor)
          (cohX : πX ≫ f i ≅ q)
          (projCompat : e.hom ≫ πX ≅ (data.2.2 i).1),
          (Bicategory.whiskerRightIso projCompat (f i) ≪≫ (data.2.2 i).2) =
            Bicategory.associator e.hom πX (f i) ≪≫
              Bicategory.whiskerLeftIso e.hom cohX ≪≫ baseCompat := by
  have finAux : ∀ (m : ℕ) (Q : Fin (m + 1) → Scheme.{u})
      (g : ∀ j, (schemeStack (Q j)).toSchPseudofunctor ⟶ S.toSchPseudofunctor),
      (∀ j, IsRepresentableWith (HoldsViaSome @Smooth) (g j)) →
      let data := indexedRelativeTwoFibreProductData m (Equiv.refl _) S.toSchPseudofunctor Q g
      ∃ (X : AlgSpace.{u}) (q : (ofAlgSpace X).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (e : Bicategory.Equivalence data.1 (ofAlgSpace X).toSchPseudofunctor)
        (baseCompat : e.hom ≫ q ≅ data.2.1),
        ∀ j,
          ∃ (πX : (ofAlgSpace X).toSchPseudofunctor ⟶ (schemeStack (Q j)).toSchPseudofunctor)
            (cohX : πX ≫ g j ≅ q)
            (projCompat : e.hom ≫ πX ≅ (data.2.2 j).1),
            (Bicategory.whiskerRightIso projCompat (g j) ≪≫ (data.2.2 j).2) =
              Bicategory.associator e.hom πX (g j) ≪≫
                Bicategory.whiskerLeftIso e.hom cohX ≪≫ baseCompat := by
    intro m
    induction m with
    | zero =>
      intro Q g _ data
      refine ⟨AlgSpace.ofScheme.obj (Q 0), g 0, Bicategory.Equivalence.id _, Bicategory.leftUnitor _,
        fun j => ?_⟩
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      refine ⟨𝟙 _, Bicategory.leftUnitor _, Bicategory.leftUnitor _, ?_⟩
      exact finIndexedProductBase S Q g
    | succ m ih =>
      intro Q g hg
      exact finIndexedProductStep S hS m Q g hg
        (ih (fun j => Q j.castSucc) (fun j => g j.castSucc) (fun j => hg j.castSucc))
  obtain ⟨X, q, e, baseCompat, H⟩ := finAux n (fun j => P (eI j)) (fun j => f (eI j))
    (fun j => hSmoothRepresentable (eI j))
  have hSigma : ∀ j : Fin (n + 1),
      (indexedRelativeTwoFibreProductData n (Equiv.refl (Fin (n + 1))) S.toSchPseudofunctor
          (fun j => P (eI j)) (fun j => f (eI j))).2.2 j =
        (indexedRelativeTwoFibreProductData n eI S.toSchPseudofunctor P f).2.2 (eI j) :=
    fun j => by
      simp only [indexedRelativeTwoFibreProductData, Equiv.piCongrLeft_apply_apply,
        Equiv.piCongrLeft_refl]
      rfl
  refine ⟨X, q, e, baseCompat, ?_⟩
  exact Equiv.piCongrLeft _ eI (fun j => by
    rw [← hSigma j]
    exact H j)

end HodgeAtoms.Stack
