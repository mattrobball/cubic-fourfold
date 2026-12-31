module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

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
/-- An evaluation identity pulls back to a factor of a product theory.
The dual comparison may be any isomorphism intertwining the values. -/
theorem bigJFixed_pull_evaluation {Y W M S B D : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hW : IsDeligneMumford W) (hM : IsDeligneMumford M)
    (hS : IsAlgebraicStack S) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    {y : Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {p : W.toSchPseudofunctor ⟶ B.toSchPseudofunctor} {q : M.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {t : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} {g : M.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {d : B.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {u : D.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    (dt : t ≫ y ≅ p ≫ d) (e : g ≫ p ≅ q ≫ u)
    (A : RelativeDmCotangentPresentation y) (P : RelativeDmCotangentPresentation p)
    (L : RelativeDmCotangentPresentation q) {K : D[Y]} (φ : K ≅ A.cotangentObject hY hS)
    {E X : D[W]} (ψ : E ⟶ P.cotangentObject hW hB) (Θ : E ≅ complexDual X)
    (v : X ⟶ (dmStackDerivedPullback t hY hW).obj (complexDual K))
    (hΘ : pullbackToDual hW hY t K ≫ complexDualMap v ≫ Θ.inv ≫ ψ =
      (dmStackDerivedPullback t hY hW).map φ.hom ≫
        (RelativeDmCotangentDescent hY hW hS hB y p t d dt A P).val)
    {Z : D[M]} (i : (dmStackDerivedPullback g hW hM).obj (complexDual X) ≅ complexDual Z)
    (w : Z ⟶ (dmStackDerivedPullback (g ≫ t) hY hM).obj (complexDual K))
    (hw : (dmStackDerivedPullback g hW hM).map (complexDualMap v) ≫ i.hom =
      dualPullback hW hM g ((dmStackDerivedPullback t hY hW).obj (complexDual K)) ≫ complexDualMap ((dmDerivedPullbackCompIso t g hY hW hM).hom.app (complexDual K)) ≫
        complexDualMap w) :
    let H := dmStackDerivedPullback g hW hM
    let a := Bicategory.associator g t y ≪≫ Bicategory.whiskerLeftIso g dt ≪≫
      (Bicategory.associator g p d).symm ≪≫ Bicategory.whiskerRightIso e d ≪≫ Bicategory.associator q u d
    pullbackToDual hM hY (g.vcomp t) K ≫ complexDualMap w ≫ (H.mapIso Θ ≪≫ i).inv ≫
      H.map ψ ≫ (RelativeDmCotangentDescent hW hM hB hD p q g u e P L).val =
      (dmStackDerivedPullback (g ≫ t) hY hM).map φ.hom ≫
        (RelativeDmCotangentDescent hY hM hS hD y q (g ≫ t) (u ≫ d) a A L).val := by
  intro H a
  let C := dmDerivedPullbackCompIso t g hY hW hM
  have hc : H.map (pullbackToDual hW hY t K) ≫ dualPullback hW hM g ((dmStackDerivedPullback t hY hW).obj (complexDual K)) =
      C.inv.app K ≫ pullbackToDual hM hY (g.vcomp t) K ≫ complexDualMap (C.inv.app (complexDual K)) := by
    simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      dmEtaleDerivedTwoMorphism_refl_app, Category.comp_id, H, C] using
      pullbackToDual_comp hW hM hY g t (Iso.refl _) K
  have hval : H.map (pullbackToDual hW hY t K ≫ complexDualMap v) ≫ i.hom =
      C.inv.app K ≫ pullbackToDual hM hY (g.vcomp t) K ≫ complexDualMap w := by
    rw [H.map_comp, Category.assoc, hw, reassoc_of% hc, ← Category.assoc (complexDualMap (C.inv.app (complexDual K))),
      ← complexDualMap_comp,
      Iso.hom_inv_id_app, complexDualMap_id, Category.id_comp]
  have hval' := congrArg (fun z => C.hom.app K ≫ z ≫ i.inv) hval
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_app_assoc] at hval'
  have paste := relativeDmCotangentDescent_comp hY hW hM hS hB hD (e := dt) (e' := e) A P L
  dsimp only [Iso.trans_inv, Functor.mapIso_inv]
  have hh := congrArg (fun f => C.hom.app K ≫ H.map f ≫
    (RelativeDmCotangentDescent hW hM hB hD p q g u e P L).val) hΘ
  rw [paste, Category.assoc i.inv, ← Category.assoc _ i.inv, ← Category.assoc, ← hval']
  simp only [H.map_comp, Category.assoc] at hh ⊢
  refine hh.trans ?_
  exact (C.hom.naturality_assoc φ.hom _).symm

end HodgeAtoms.Stack
