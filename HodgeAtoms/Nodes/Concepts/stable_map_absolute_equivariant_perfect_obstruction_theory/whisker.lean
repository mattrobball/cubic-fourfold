module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Precomposition by the cotangent comparison of an isomorphism of maps. -/
theorem relativeDmCotangentDescent_whisker
    {X Y B C : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    {g p : St X ⟶ St B} {p' : St Y ⟶ St C} (ψ : g ≅ p)
    (τ : St Y ⟶ St X) (i : St C ⟶ St B) (e : τ ≫ p ≅ p' ≫ i)
    (L : RelativeDmCotangentPresentation g) (P : RelativeDmCotangentPresentation p)
    (P' : RelativeDmCotangentPresentation p') :
    (dmStackDerivedPullback τ hX hY).map
      ((dmDerivedPullbackIdentityIso X hX).inv.app (L.cotangentObject hX hB) ≫
        (RelativeDmCotangentDescent hX hX hB hB g p (𝟙 _) (𝟙 _)
          (Bicategory.leftUnitor g ≪≫ ψ ≪≫ (Bicategory.rightUnitor p).symm) L P).val) ≫
      (RelativeDmCotangentDescent hX hY hB hC p p' τ i e P P').val =
      (RelativeDmCotangentDescent hX hY hB hC g p' τ i
        (Bicategory.whiskerLeftIso τ ψ ≪≫ e) L P').val := by
  let w := Bicategory.leftUnitor g ≪≫ ψ ≪≫ (Bicategory.rightUnitor p).symm
  let K := L.cotangentObject hX hB
  let a := dmEtaleDerivedTwoMorphism hX hY (Bicategory.rightUnitor τ)
  have hu : a.inv.app K =
      (dmStackDerivedPullback τ hX hY).map ((dmDerivedPullbackIdentityIso X hX).inv.app K) ≫
        (dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hY).inv.app K := by
    have h := congrArg (fun f => f.inv.app K) (dmEtaleDerivedPullbackRightUnit hX hY τ)
    simp only [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, Functor.leftUnitor_inv_app, Category.id_comp] at h
    exact h
  apply (cancel_epi (a.hom.app K)).mp
  apply (cancel_epi (a.inv.app K)).mp
  rw [Iso.inv_hom_id_app_assoc, hu, (dmStackDerivedPullback τ hX hY).map_comp,
    Category.assoc, Category.assoc]
  congr 1
  apply (cancel_epi ((dmDerivedPullbackCompIso (𝟙 (St X)) τ hX hX hY).hom.app K)).mp
  rw [Iso.hom_inv_id_app_assoc]
  rw [← relativeDmCotangentDescent_comp hX hX hY hB hB hC (e := w) (e' := e) L P P']
  refine (relativeDmCotangentDescent_val_congr_bottom _ _ _ L P' hX hY hB hC
    (β := Bicategory.rightUnitor i) rfl).trans ?_
  symm
  refine relativeDmCotangentDescent_val_congr_left _ _ _ L P' hX hY hB hC
    (α := Bicategory.rightUnitor τ) ?_
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  change (g.app T).toFunctor.map (𝟙 _) ≫
      ((ψ.hom.as.app T).toNatTrans.app ((τ.app T).toFunctor.obj x) ≫
        (e.hom.as.app T).toNatTrans.app x) =
    (𝟙 _ ≫ (𝟙 _ ≫ (ψ.hom.as.app T).toNatTrans.app ((τ.app T).toFunctor.obj x) ≫ 𝟙 _) ≫
      𝟙 _ ≫ (e.hom.as.app T).toNatTrans.app x ≫ 𝟙 _) ≫ 𝟙 _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end HodgeAtoms.Stack
