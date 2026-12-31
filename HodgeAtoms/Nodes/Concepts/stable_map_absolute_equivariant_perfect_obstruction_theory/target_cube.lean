module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] instCategoryDerivedCategory

/-- A differential factoring through the target cotangent complex
transforms by the target comparison and the change of presentation.
The compatibility of cells over a scheme is automatic. -/
theorem relativeDmCotangentDescent_factored_cube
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
        (t : St Y' ⟶ St Y) (i : St B' ⟶ St (schemeStack B))
        (θ : St U' ⟶ St U) (k : St C' ⟶ St C)
        (c : t ≫ p ≅ p' ≫ i) (w : k ≫ q ≅ q' ≫ i)
        (s : θ ≫ F ≅ F' ≫ t) (v : θ ≫ ρ ≅ ρ' ≫ k)
        (P' : RelativeDmCotangentPresentation p') (R' : RelativeDmCotangentPresentation ρ') :
      (dmStackDerivedPullback θ hU hU').map d ≫
        (RelativeDmCotangentDescent hU hU' hC hC' ρ ρ' θ k v R R').val =
      (dmStackDerivedPullback θ hU hU').map j.hom ≫
        (dmDerivedPullbackCompIso F θ hY hU hU').inv.app (P.cotangentObject hY hB) ≫
        (dmEtaleDerivedTwoMorphism hY hU' s).hom.app (P.cotangentObject hY hB) ≫
        (dmDerivedPullbackCompIso t F' hY hY' hU').hom.app (P.cotangentObject hY hB) ≫
        (dmStackDerivedPullback F' hY' hU').map
          (RelativeDmCotangentDescent hY hY' hB hB' p p' t i c P P').val ≫
        (RelativeDmCotangentDescent hY' hU' hB' hC' p' ρ' F' q' e' P' R').val := by
  have H := relativeDmCotangentDescent_cube hY hY' hU hU' hB hB' hC hC'
    p p' q q' F ρ F' ρ' e e' t i k θ c w s v (fun _ _ => hom_schemeFibre_eq _ _) P P' R R'
  rw [← hj, Functor.map_comp, Category.assoc, ← H, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.Stack
