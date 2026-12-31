module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.theory_summand
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_evaluation_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
public section

set_option autoImplicit false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

open DerivedCategory

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option cleanup.letToHave false
/-- Pull a marked differential through both summands, with the actual
pulled section map and its specified target comparison. -/
theorem bigJFixed_summand_explicit {Y W N M A₁ D₁ D : StackInGroupoids.{0}} {S₁ : Scheme.{0}}
    (hY : IsDeligneMumford Y) {hW : IsDeligneMumford W} {hN : IsDeligneMumford N}
    {hM : IsDeligneMumford M} (hS : IsAlgebraicStack (schemeStack S₁))
    {hA : IsAlgebraicStack A₁} {hD₁ : IsAlgebraicStack D₁} {hD : IsAlgebraicStack D}
    {y : Y.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor}
    {p : W.toSchPseudofunctor ⟶ A₁.toSchPseudofunctor}
    {k₁ : N.toSchPseudofunctor ⟶ D₁.toSchPseudofunctor}
    {k : M.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {E : RelativePerfectObstructionTheory p hW hA}
    {G₁ : RelativePerfectObstructionTheory k₁ hN hD₁}
    {G : RelativePerfectObstructionTheory k hM hD}
    {π : N.toSchPseudofunctor ⟶ W.toSchPseudofunctor}
    {x : M.toSchPseudofunctor ⟶ N.toSchPseudofunctor}
    (Sm : TheorySummand E G₁ π) (L : TheorySummand G₁ G x)
    {t : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {d : A₁.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor} (dt : t ≫ y ≅ p ≫ d)
    (Ay : RelativeDmCotangentPresentation y) {K : D[Y]}
    (φ : K ≅ Ay.cotangentObject hY hS)
    {V X : D[W]} (m : V ⟶ E.presentation.cotangentObject hW hA) (Θ : V ≅ complexDual X)
    (v : X ⟶ (dmStackDerivedPullback t hY hW).obj (complexDual K))
    (hΘ : pullbackToDual hW hY t K ≫ complexDualMap v ≫ Θ.inv ≫ m =
      (dmStackDerivedPullback t hY hW).map φ.hom ≫
        (RelativeDmCotangentDescent hY hW hS hA y p t d dt Ay E.presentation).val)
    {s : M.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (ε : (x ≫ π) ≫ t ≅ s)
    {b : D.toSchPseudofunctor ⟶ (schemeStack S₁).toSchPseudofunctor}
    (β : (L.base ≫ Sm.base) ≫ d ≅ b) (δ : s ≫ y ≅ k ≫ b)
    (c : (dmStackDerivedPullback (x ≫ π) hW hM).obj (complexDual X) ≅
      complexDual ((dmStackDerivedPullback (x ≫ π) hW hM).obj X))
    (hc : c.hom = dualPullback hW hM (x ≫ π) X) :
    let a := (dmDerivedPullbackCompIso t (x ≫ π) hY hW hM).symm ≪≫ dmEtaleDerivedTwoMorphism hY hM ε
    let w := (dmStackDerivedPullback (x ≫ π) hW hM).map v ≫ a.hom.app (complexDual K)
    let cV := (dmDerivedPullbackCompIso π x hW hN hM).app V
    pullbackToDual hM hY s K ≫ complexDualMap w ≫
        ((dmStackDerivedPullback (x ≫ π) hW hM).mapIso Θ ≪≫ c).inv ≫
        (cV.hom ≫ (dmStackDerivedPullback x hN hM).map
          ((dmStackDerivedPullback π hW hN).map m ≫
            (RelativeDmCotangentDescent hW hN hA hD₁ p k₁ π Sm.base Sm.cell E.presentation
              G₁.presentation).val) ≫
          (RelativeDmCotangentDescent hN hM hD₁ hD k₁ k x L.base L.cell G₁.presentation
            G.presentation).val) =
      (dmStackDerivedPullback s hY hM).map φ.hom ≫
        (RelativeDmCotangentDescent hY hM hS hD y k s b δ Ay G.presentation).val := by
  intro a w cV
  let cc : (x ≫ π) ≫ p ≅ k ≫ (L.base ≫ Sm.base) :=
    Bicategory.associator x π p ≪≫ Bicategory.whiskerLeftIso x Sm.cell ≪≫
      (Bicategory.associator x k₁ Sm.base).symm ≪≫ Bicategory.whiskerRightIso L.cell Sm.base ≪≫
      Bicategory.associator k L.base Sm.base
  have hδ : Bicategory.whiskerRightIso ε y ≪≫ δ =
      (Bicategory.associator (x ≫ π) t y ≪≫ Bicategory.whiskerLeftIso (x ≫ π) dt ≪≫
        (Bicategory.associator (x ≫ π) p d).symm ≪≫ Bicategory.whiskerRightIso cc d ≪≫
        Bicategory.associator k (L.base ≫ Sm.base) d) ≪≫ Bicategory.whiskerLeftIso k β := by
    apply Iso.ext
    ext b obj
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := S₁) b _ _
  have hw : (dmStackDerivedPullback (x ≫ π) hW hM).map (complexDualMap v) ≫ c.hom =
      dualPullback hW hM (x ≫ π) ((dmStackDerivedPullback t hY hW).obj (complexDual K)) ≫
        complexDualMap (a.inv.app (complexDual K)) ≫ complexDualMap w := by
    unfold w
    rw [hc, dualPullback_naturality, complexDualMap_comp,
      ← Category.assoc (complexDualMap (a.inv.app _)), ← complexDualMap_comp,
      Iso.hom_inv_id_app, complexDualMap_id, Category.id_comp]
  have hid := bigJFixed_pull_evaluation_cell hY hW hM hS hA hD dt cc Ay
    E.presentation G.presentation φ m Θ v hΘ ε β δ hδ c w hw
  have paste := relativeDmCotangentDescent_comp hW hN hM hA hD₁ hD (e := Sm.cell) (e' := L.cell)
    E.presentation G₁.presentation G.presentation
  have nat := (dmDerivedPullbackCompIso π x hW hN hM).hom.naturality m
  have hm : (dmStackDerivedPullback (x ≫ π) hW hM).map m ≫
      (RelativeDmCotangentDescent hW hM hA hD p k (x ≫ π) (L.base ≫ Sm.base) cc E.presentation
        G.presentation).val =
      (dmDerivedPullbackCompIso π x hW hN hM).hom.app V ≫
        (dmStackDerivedPullback x hN hM).map
          ((dmStackDerivedPullback π hW hN).map m ≫
            (RelativeDmCotangentDescent hW hN hA hD₁ p k₁ π Sm.base Sm.cell E.presentation
              G₁.presentation).val) ≫
        (RelativeDmCotangentDescent hN hM hD₁ hD k₁ k x L.base L.cell G₁.presentation
          G.presentation).val := by
    rw [paste, Functor.map_comp, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ _) nat).trans (Category.assoc _ _ _))
  exact (congrArg (fun z => pullbackToDual hM hY s K ≫ complexDualMap w ≫
    ((dmStackDerivedPullback (x ≫ π) hW hM).mapIso Θ ≪≫ c).inv ≫ z) hm.symm).trans hid

end HodgeAtoms.Stack
