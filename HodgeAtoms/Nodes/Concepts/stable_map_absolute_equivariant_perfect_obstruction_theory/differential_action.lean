module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_cube

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] instCategoryDerivedCategory

/-- The target cotangent linearization intertwines the two pullbacks of
a factored differential over the common product curve. -/
theorem factoredDifferential_linearization
    {B : Scheme.{0}} {Y U C : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack (schemeStack B))
    (hU : IsDeligneMumford U) (hC : IsAlgebraicStack C)
    (p : St Y ⟶ St (schemeStack B)) (ρ : St U ⟶ St C)
    (q : St C ⟶ St (schemeStack B)) (F : St U ⟶ St Y)
    (e : F ≫ p ≅ ρ ≫ q)
    (P : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation ρ)
    {A : DerivedCategory.{1} (DifferentialStackModules U)}
    (j : A ≅ (dmStackDerivedPullback F hY hU).obj (P.cotangentObject hY hB))
    (d : A ⟶ R.cotangentObject hU hC)
    (hj : j.hom ≫ (RelativeDmCotangentDescent hY hU hB hC p ρ F q e P R).val = d)
    {Y' B' U' C' : StackInGroupoids.{0}}
    (hY' : IsDeligneMumford Y') (hB' : IsAlgebraicStack B')
    (hU' : IsDeligneMumford U') (hC' : IsAlgebraicStack C')
    (p' : St Y' ⟶ St B') (ρ' : St U' ⟶ St C') (F' : St U' ⟶ St Y')
    (q' : St C' ⟶ St B') (e' : F' ≫ p' ≅ ρ' ≫ q')
    (t₀ t₁ : St Y' ⟶ St Y) (i₀ i₁ : St B' ⟶ St (schemeStack B))
    (θ₀ θ₁ : St U' ⟶ St U) (k₀ k₁ : St C' ⟶ St C)
    (c₀ : t₀ ≫ p ≅ p' ≫ i₀) (w₀ : k₀ ≫ q ≅ q' ≫ i₀)
    (c₁ : t₁ ≫ p ≅ p' ≫ i₁) (w₁ : k₁ ≫ q ≅ q' ≫ i₁)
    (s₀ : θ₀ ≫ F ≅ F' ≫ t₀) (v₀ : θ₀ ≫ ρ ≅ ρ' ≫ k₀)
    (s₁ : θ₁ ≫ F ≅ F' ≫ t₁) (v₁ : θ₁ ≫ ρ ≅ ρ' ≫ k₁)
    (P' : RelativeDmCotangentPresentation p') (R' : RelativeDmCotangentPresentation ρ')
    (y : (dmStackDerivedPullback t₀ hY hY').obj (P.cotangentObject hY hB) ≅
      (dmStackDerivedPullback t₁ hY hY').obj (P.cotangentObject hY hB))
    (l : (dmStackDerivedPullback θ₀ hU hU').obj (R.cotangentObject hU hC) ≅
      (dmStackDerivedPullback θ₁ hU hU').obj (R.cotangentObject hU hC))
    (hy : y.hom ≫ (RelativeDmCotangentDescent hY hY' hB hB' p p' t₁ i₁ c₁ P P').val =
      (RelativeDmCotangentDescent hY hY' hB hB' p p' t₀ i₀ c₀ P P').val)
    (hl : l.hom ≫ (RelativeDmCotangentDescent hU hU' hC hC' ρ ρ' θ₁ k₁ v₁ R R').val =
      (RelativeDmCotangentDescent hU hU' hC hC' ρ ρ' θ₀ k₀ v₀ R R').val)
    [Mono (RelativeDmCotangentDescent hU hU' hC hC' ρ ρ' θ₁ k₁ v₁ R R').val] :
    ((dmStackDerivedPullback θ₀ hU hU').mapIso j ≪≫
      fixedObstructionDescentIso F F' t₀ t₁ θ₀ θ₁ s₀ s₁ hY hU hY' hU'
        (P.cotangentObject hY hB) y ≪≫
      (dmStackDerivedPullback θ₁ hU hU').mapIso j.symm).hom ≫
      (dmStackDerivedPullback θ₁ hU hU').map d =
      (dmStackDerivedPullback θ₀ hU hU').map d ≫ l.hom := by
  have hp := relativeDmCotangentDescent_factored_cube hY hB hU hC p ρ q F e P R j d hj
    hY' hB' hU' hC' p' ρ' F' q' e' t₀ i₀ θ₀ k₀ c₀ w₀ s₀ v₀ P' R'
  have ha := relativeDmCotangentDescent_factored_cube hY hB hU hC p ρ q F e P R j d hj
    hY' hB' hU' hC' p' ρ' F' q' e' t₁ i₁ θ₁ k₁ c₁ w₁ s₁ v₁ P' R'
  apply (cancel_mono (RelativeDmCotangentDescent hU hU' hC hC' ρ ρ' θ₁ k₁ v₁ R R').val).mp
  rw [Category.assoc, Category.assoc, hl, hp, ha, fixedObstructionDescentIso_def]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv,
    Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
  rw [(dmStackDerivedPullback θ₁ hU hU').map_id, Category.id_comp]
  simp only [dmDerivedPullbackSquareOfTwoCell, Iso.trans_inv, Iso.trans_hom,
    Iso.symm_inv, Iso.symm_hom, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((dmStackDerivedPullback F' hY' hU').map _), ← Functor.map_comp, hy]

end HodgeAtoms.Stack
