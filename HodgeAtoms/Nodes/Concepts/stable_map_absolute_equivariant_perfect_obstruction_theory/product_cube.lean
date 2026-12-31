module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers

public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.projection_cube

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cotangent_cubes
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] instCategoryDerivedCategory


/-- Two composites of product maps have the same group component. -/
theorem equivariantSquare_product_fst {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {U M B C : StackOver S}
    {π : StackInGroupoids.Hom U.X M.X} {p : StackInGroupoids.Hom M.X B.X}
    {ρ : StackInGroupoids.Hom U.X C.X} (q : StackOver.Hom C B)
    {a : DmStackGroupAction (G := G) U.X U.toBase}
    {b : DmStackGroupAction (G := G) B.X B.toBase}
    {c : DmStackGroupAction (G := G) C.X C.toBase}
    {m : DmStackGroupAction (G := G) M.X M.toBase}
    (u : EquivariantDmStackMorphism U.X M.X U.toBase M.toBase π a m)
    (r : EquivariantDmStackMorphism M.X B.X M.toBase B.toBase p m b)
    (t : EquivariantDmStackMorphism U.X C.X U.toBase C.toBase ρ a c) :
    (u.onProduct.vcomp r.onProduct).vcomp (actFst (G := G) B.toBase) =
      (t.onProduct.vcomp (groupSchemeActionProductMap G q).left).vcomp (actFst (G := G) B.toBase) := by
  have hfst : (groupSchemeActionProductMap G q).left.vcomp (actFst (G := G) B.toBase) =
      actFst (G := G) C.toBase := (groupSchemeActionProductMap_projections G q).1
  rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc, r.onProduct_fst, hfst,
    u.onProduct_fst, t.onProduct_fst]

/-- Lift the projection square to the product and use its action compatibility
to intertwine the two cotangent comparisons. -/
theorem relativeDmCotangentDescent_actionProduct
    {M₁ M₂ B₁ C₁ C₂ U₁ U₂ G : StackInGroupoids.{0}}
    {S : Scheme.{0}} (a : StackInGroupoids.Hom G (schemeStack S))
    (b : StackInGroupoids.Hom B₁ (schemeStack S))
    (hM₁ : IsDeligneMumford M₁) (hM₂ : IsDeligneMumford M₂)
    (hU₁ : IsDeligneMumford U₁) (hU₂ : IsDeligneMumford U₂)
    (hB₁ : IsAlgebraicStack B₁) (hB₂ : IsAlgebraicStack (twoFibreProductStack a b))
    (hC₁ : IsAlgebraicStack C₁) (hC₂ : IsAlgebraicStack C₂)
    (p₁ : St M₁ ⟶ St B₁) (p₂ : St M₂ ⟶ St (twoFibreProductStack a b))
    (q₁ : St C₁ ⟶ St B₁) (q₂ : St C₂ ⟶ St (twoFibreProductStack a b))
    (π₁ : St U₁ ⟶ St M₁) (ρ₁ : St U₁ ⟶ St C₁) (π₂ : St U₂ ⟶ St M₂) (ρ₂ : St U₂ ⟶ St C₂)
    (e₁ : π₁ ≫ p₁ ≅ ρ₁ ≫ q₁) (hg : (π₂ ≫ p₂) ≫ TauCeti.Stack.twoFiberProduct.fst a b ≅
      (ρ₂ ≫ q₂) ≫ TauCeti.Stack.twoFiberProduct.fst a b)
    (τ₀ : St M₂ ⟶ St M₁) (iC₀ : St C₂ ⟶ St C₁) (θ₀ : St U₂ ⟶ St U₁)
    (c₀ : τ₀ ≫ p₁ ≅ p₂ ≫ (TauCeti.Stack.twoFiberProduct.snd a b)) (eC₀ : iC₀ ≫ q₁ ≅ q₂ ≫ (TauCeti.Stack.twoFiberProduct.snd a b))
    (cell₀ : θ₀ ≫ π₁ ≅ π₂ ≫ τ₀) (eρ₀ : θ₀ ≫ ρ₁ ≅ ρ₂ ≫ iC₀)
    (τ₁ : St M₂ ⟶ St M₁) (θ₁ : St U₂ ⟶ St U₁)
    (c₁ : τ₁ ≫ p₁ ≅ p₂ ≫ (TauCeti.Stack.twoFiberProduct.snd a b))
    (cell₁ : θ₁ ≫ π₁ ≅ π₂ ≫ τ₁) (eρ₁ : θ₁ ≫ ρ₁ ≅ ρ₂ ≫ iC₀)
    (hact : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (St U₂).obj T)
        {W : (St B₁).obj T}
        (w : (q₁.app T).toFunctor.obj ((iC₀.app T).toFunctor.obj ((ρ₂.app T).toFunctor.obj x)) ⟶ W)
        (E : ((p₂ ≫ TauCeti.Stack.twoFiberProduct.snd a b).app T).toFunctor.obj
          ((π₂.app T).toFunctor.obj x) ⟶ W),
      (p₁.app T).toFunctor.map ((cell₀.hom.as.app T).toNatTrans.app x) ≫
          (c₀.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫ E =
        (e₁.hom.as.app T).toNatTrans.app ((θ₀.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ₀.hom.as.app T).toNatTrans.app x) ≫ w →
      (p₁.app T).toFunctor.map ((cell₁.hom.as.app T).toNatTrans.app x) ≫
          (c₁.hom.as.app T).toNatTrans.app ((π₂.app T).toFunctor.obj x) ≫ E =
        (e₁.hom.as.app T).toNatTrans.app ((θ₁.app T).toFunctor.obj x) ≫
          (q₁.app T).toFunctor.map ((eρ₁.hom.as.app T).toNatTrans.app x) ≫ w)
    (P₁ : RelativeDmCotangentPresentation p₁) (P₂ : RelativeDmCotangentPresentation p₂)
    (R₁ : RelativeDmCotangentPresentation ρ₁) (R₂ : RelativeDmCotangentPresentation ρ₂)
    (m : (dmStackDerivedPullback τ₀ hM₁ hM₂).obj (P₁.cotangentObject hM₁ hB₁) ≅
      (dmStackDerivedPullback τ₁ hM₁ hM₂).obj (P₁.cotangentObject hM₁ hB₁))
    (l : (dmStackDerivedPullback θ₀ hU₁ hU₂).obj (R₁.cotangentObject hU₁ hC₁) ≅
      (dmStackDerivedPullback θ₁ hU₁ hU₂).obj (R₁.cotangentObject hU₁ hC₁))
    (hm : m.hom ≫ (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ₁ (TauCeti.Stack.twoFiberProduct.snd a b) c₁ P₁ P₂).val =
      (RelativeDmCotangentDescent hM₁ hM₂ hB₁ hB₂ p₁ p₂ τ₀ (TauCeti.Stack.twoFiberProduct.snd a b) c₀ P₁ P₂).val)
    (hl : l.hom ≫ (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₁ iC₀ eρ₁ R₁ R₂).val =
      (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₀ iC₀ eρ₀ R₁ R₂).val)
    [Mono (RelativeDmCotangentDescent hU₁ hU₂ hC₁ hC₂ ρ₁ ρ₂ θ₁ iC₀ eρ₁ R₁ R₂).val] :
    (dmStackDerivedPullback π₂ hM₂ hU₂).map m.hom ≫
      (((dmDerivedPullbackCompIso τ₁ π₂ hM₁ hM₂ hU₂).symm ≪≫
          (dmEtaleDerivedTwoMorphism hM₁ hU₂ cell₁).symm ≪≫
            dmDerivedPullbackCompIso π₁ θ₁ hM₁ hU₁ hU₂).hom.app (P₁.cotangentObject hM₁ hB₁) ≫
        (dmStackDerivedPullback θ₁ hU₁ hU₂).map
          (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val) =
      (((dmDerivedPullbackCompIso τ₀ π₂ hM₁ hM₂ hU₂).symm ≪≫
          (dmEtaleDerivedTwoMorphism hM₁ hU₂ cell₀).symm ≪≫
            dmDerivedPullbackCompIso π₁ θ₀ hM₁ hU₁ hU₂).hom.app (P₁.cotangentObject hM₁ hB₁) ≫
        (dmStackDerivedPullback θ₀ hU₁ hU₂).map
          (RelativeDmCotangentDescent hM₁ hU₁ hB₁ hC₁ p₁ ρ₁ π₁ q₁ e₁ P₁ R₁).val) ≫ l.hom := by
  obtain ⟨e₂, he⟩ := projectionCubeCell a b p₁ q₁ p₂ q₂ π₁ ρ₁ π₂ ρ₂ e₁
    τ₀ iC₀ θ₀ c₀ eC₀ cell₀ eρ₀ hg
  refine relativeDmCotangentDescent_intertwine hM₁ hM₂ hU₁ hU₂ hB₁ hB₂ hC₁ hC₂
    p₁ p₂ q₁ q₂ π₁ ρ₁ π₂ ρ₂ e₁ e₂ τ₀ _ iC₀ θ₀ c₀ eC₀ cell₀ eρ₀ he
    τ₁ _ iC₀ θ₁ c₁ eC₀ cell₁ eρ₁ ?_ P₁ P₂ R₁ R₂ m l hm hl
  intro T x
  exact hact T x ((eC₀.hom.as.app T).toNatTrans.app ((ρ₂.app T).toFunctor.obj x))
    (((TauCeti.Stack.twoFiberProduct.snd a b).app T).toFunctor.map
      ((e₂.hom.as.app T).toNatTrans.app x)) (he T x)

end HodgeAtoms.Stack
