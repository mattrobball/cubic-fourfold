module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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
/-- An evaluation identity pulls back to a factor of a product theory, with the evaluation
map on the product given up to an isomorphism of maps: the pulled back identity holds for any
map `s` isomorphic to the composite, any base map isomorphic to the composite of the base
maps and any cell compatible with the two isomorphisms. -/
theorem bigJFixed_pull_evaluation_cell {Y W M S B D : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hW : IsDeligneMumford W) (hM : IsDeligneMumford M)
    (hS : IsAlgebraicStack S) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    {y : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {p : W.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {q : M.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {t : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {g : M.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {d : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {u : D.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    (dt : t ≫ y ≅ p ≫ d) (e : g ≫ p ≅ q ≫ u)
    (A : RelativeDmCotangentPresentation y) (P : RelativeDmCotangentPresentation p)
    (L : RelativeDmCotangentPresentation q) {K : D[Y]} (φ : K ≅ A.cotangentObject hY hS)
    {E X : D[W]} (ψ : E ⟶ P.cotangentObject hW hB) (Θ : E ≅ complexDual X)
    (v : X ⟶ (dmStackDerivedPullback t hY hW).obj (complexDual K))
    (hΘ : pullbackToDual hW hY t K ≫ complexDualMap v ≫ Θ.inv ≫ ψ =
      (dmStackDerivedPullback t hY hW).map φ.hom ≫
        (RelativeDmCotangentDescent hY hW hS hB y p t d dt A P).val)
    {s : M.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (ε : g ≫ t ≅ s)
    {b : D.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (β : u ≫ d ≅ b)
    (δ : s ≫ y ≅ q ≫ b)
    (hδ : Bicategory.whiskerRightIso ε y ≪≫ δ =
      (Bicategory.associator g t y ≪≫ Bicategory.whiskerLeftIso g dt ≪≫
        (Bicategory.associator g p d).symm ≪≫ Bicategory.whiskerRightIso e d ≪≫
        Bicategory.associator q u d) ≪≫ Bicategory.whiskerLeftIso q β)
    {Z : D[M]} (i : (dmStackDerivedPullback g hW hM).obj (complexDual X) ≅ complexDual Z)
    (w : Z ⟶ (dmStackDerivedPullback s hY hM).obj (complexDual K))
    (hw : (dmStackDerivedPullback g hW hM).map (complexDualMap v) ≫ i.hom =
      dualPullback hW hM g ((dmStackDerivedPullback t hY hW).obj (complexDual K)) ≫
        complexDualMap (((dmDerivedPullbackCompIso t g hY hW hM).symm ≪≫
          dmEtaleDerivedTwoMorphism hY hM ε).inv.app (complexDual K)) ≫
        complexDualMap w) :
    pullbackToDual hM hY s K ≫ complexDualMap w ≫
        ((dmStackDerivedPullback g hW hM).mapIso Θ ≪≫ i).inv ≫
        (dmStackDerivedPullback g hW hM).map ψ ≫
        (RelativeDmCotangentDescent hW hM hB hD p q g u e P L).val =
      (dmStackDerivedPullback s hY hM).map φ.hom ≫
        (RelativeDmCotangentDescent hY hM hS hD y q s b δ A L).val := by
  let H := dmStackDerivedPullback g hW hM
  let ee := (dmDerivedPullbackCompIso t g hY hW hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM ε
  have hc : H.map (pullbackToDual hW hY t K) ≫
      dualPullback hW hM g ((dmStackDerivedPullback t hY hW).obj (complexDual K)) =
      ee.hom.app K ≫ pullbackToDual hM hY s K ≫ complexDualMap (ee.hom.app (complexDual K)) :=
    pullbackToDual_comp hW hM hY g t ε K
  have hval : H.map (pullbackToDual hW hY t K ≫ complexDualMap v) ≫ i.hom =
      ee.hom.app K ≫ pullbackToDual hM hY s K ≫ complexDualMap w := by
    rw [H.map_comp, Category.assoc, hw, reassoc_of% hc,
      ← Category.assoc (complexDualMap (ee.hom.app (complexDual K))), ← complexDualMap_comp,
      Iso.inv_hom_id_app, complexDualMap_id, Category.id_comp]
  have key : pullbackToDual hM hY s K ≫ complexDualMap w ≫ i.inv =
      ee.inv.app K ≫ H.map (pullbackToDual hW hY t K) ≫ H.map (complexDualMap v) := by
    have h := congrArg (fun z => ee.inv.app K ≫ z ≫ i.inv) hval
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_app_assoc,
      Functor.map_comp] at h
    exact h.symm
  have paste := relativeDmCotangentDescent_comp hY hW hM hS hB hD (e := dt) (e' := e) A P L
  have tr := relativeDmCotangentDescent_val_transport hY hM hS hD (A := A) (A' := L) ε β hδ
  have hh := congrArg (fun f => ee.inv.app K ≫ H.map f ≫
    (RelativeDmCotangentDescent hW hM hB hD p q g u e P L).val) hΘ
  simp only [Functor.map_comp, Category.assoc] at hh
  have nat := ee.inv.naturality φ.hom
  simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc]
  rw [reassoc_of% key]
  refine hh.trans ?_
  rw [tr, paste]
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫
    H.map (RelativeDmCotangentDescent hY hW hS hB y p t d dt A P).val ≫
    (RelativeDmCotangentDescent hW hM hB hD p q g u e P L).val) nat.symm).trans ?_))
  simp only [ee, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc]
  rfl

end HodgeAtoms.Stack
