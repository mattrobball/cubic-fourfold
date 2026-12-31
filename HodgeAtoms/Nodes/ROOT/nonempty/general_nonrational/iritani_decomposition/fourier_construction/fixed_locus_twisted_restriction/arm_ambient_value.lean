module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public section

set_option autoImplicit false


open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option cleanup.letToHave false
/-- Pull the ambient marked differential to the arm, allowing a new
presentation of the marked target and of the complex of sections. -/
theorem bigJFixed_arm_ambient_value {Y S : Scheme.{0}} {W M B : StackInGroupoids.{0}}
    (hY : IsDeligneMumford (schemeStack Y)) (hW : IsDeligneMumford W) (hM : IsDeligneMumford M)
    (hS : IsAlgebraicStack (schemeStack S)) (hB : IsAlgebraicStack B)
    {y : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor} {p : W.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {q : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {t : W.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor} {g : M.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {d : B.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (dt : t ≫ y ≅ p ≫ d) (e : g ≫ p ≅ q ≫ 𝟙 B.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation y) (P : RelativeDmCotangentPresentation p)
    (L : RelativeDmCotangentPresentation q) {K : D[(schemeStack Y)]} (φ : K ≅ A.cotangentObject hY hS)
    {E X : D[W]} (ψ : E ⟶ P.cotangentObject hW hB) (Θ : E ≅ complexDual X)
    (v : X ⟶ (dmStackDerivedPullback t hY hW).obj (complexDual K))
    (hΘ : pullbackToDual hW hY t K ≫ complexDualMap v ≫ Θ.inv ≫ ψ =
      (dmStackDerivedPullback t hY hW).map φ.hom ≫
        (RelativeDmCotangentDescent hY hW hS hB y p t d dt A P).val)
    {Z : D[M]} (i : (dmStackDerivedPullback g hW hM).obj (complexDual X) ≅ complexDual Z)
    (r : Z ⟶ (dmStackDerivedPullback g hW hM).obj X)
    (hi : i.hom = dualPullback hW hM g X ≫ complexDualMap r)
    {t' : M.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor} (ζ : g ≫ t ≅ t')
    (w : Z ⟶ (dmStackDerivedPullback t' hY hM).obj (complexDual K))
    (hw : r ≫ (dmStackDerivedPullback g hW hM).map v ≫
      (dmDerivedPullbackCompIso t g hY hW hM).inv.app (complexDual K) ≫
      (dmEtaleDerivedTwoMorphism hY hM ζ).hom.app (complexDual K) = w) :
    let H := dmStackDerivedPullback g hW hM
    ∀ c : t' ≫ y ≅ q ≫ d ≫ 𝟙 (schemeStack S).toSchPseudofunctor,
    pullbackToDual hM hY t' K ≫ complexDualMap w ≫ (H.mapIso Θ ≪≫ i).inv ≫
      H.map ψ ≫ (RelativeDmCotangentDescent hW hM hB hB p q g (𝟙 _) e P L).val =
      (dmStackDerivedPullback t' hY hM).map φ.hom ≫
        (RelativeDmCotangentDescent hY hM hS hB y q t' (d ≫ 𝟙 _) c A L).val := by
  have ht : g ≫ t = t' := hom_schemeStack_eq_of_iso ζ
  subst t'
  erw [iso_to_schemeStack_eq ζ (Iso.refl _), dmEtaleDerivedTwoMorphism_refl_app,
    Category.comp_id] at hw
  intro H
  have hw' : H.map (complexDualMap v) ≫ i.hom =
      dualPullback hW hM g ((dmStackDerivedPullback t hY hW).obj (complexDual K)) ≫
      complexDualMap ((dmDerivedPullbackCompIso t g hY hW hM).hom.app (complexDual K)) ≫
        complexDualMap w := by
    dsimp only [H]
    erw [hi, ← Category.assoc, dualPullback_naturality, Category.assoc,
      ← complexDualMap_comp, ← complexDualMap_comp, ← hw, Category.assoc, Category.assoc,
      Iso.inv_hom_id_app, Category.comp_id]
  have hd : d ≫ 𝟙 (schemeStack S).toSchPseudofunctor = 𝟙 B.toSchPseudofunctor ≫ d :=
    hom_schemeStack_eq_of_iso (Bicategory.rightUnitor d ≪≫ (Bicategory.leftUnitor d).symm)
  rw [hd]
  intro c
  have hh := bigJFixed_pull_evaluation hY hW hM hS hB hB dt e A P L φ ψ Θ v hΘ i w hw'
  dsimp only at hh
  convert hh using 3
  congr 1
  exact iso_to_schemeStack_eq _ _
end HodgeAtoms.Stack
