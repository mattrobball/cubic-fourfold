module
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackRightUnit
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
/-- Remove the two unit constraints from equal pasted maps over a stack morphism. -/
theorem bigJFixed_unit_transport {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {K M : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))} {N L : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))}
    (a : (dmStackDerivedPullback (𝟙 X.toSchPseudofunctor) hX hX).obj K ⟶ M)
    (b : (dmStackDerivedPullback g hX hY).obj M ⟶ L)
    (c : (dmStackDerivedPullback g hX hY).obj K ⟶ N)
    (d : (dmStackDerivedPullback (𝟙 Y.toSchPseudofunctor) hY hY).obj N ⟶ L)
    (hp : HEq ((dmDerivedPullbackCompIso (𝟙 X.toSchPseudofunctor) g hX hX hY).hom.app K ≫
      (dmStackDerivedPullback g hX hY).map a ≫ b)
      ((dmDerivedPullbackCompIso g (𝟙 Y.toSchPseudofunctor) hX hY hY).hom.app K ≫
        (dmStackDerivedPullback (𝟙 Y.toSchPseudofunctor) hY hY).map c ≫ d)) :
    c ≫ (dmDerivedPullbackIdentityIso Y hY).inv.app N ≫ d =
      (dmStackDerivedPullback g hX hY).map ((dmDerivedPullbackIdentityIso X hX).inv.app K ≫ a) ≫ b := by
  have hl := strongTrans_id_comp_eq g
  have hr : g ≫ 𝟙 X.toSchPseudofunctor = g :=
    by
      refine cat_strongTrans_ext (fun V => rfl) fun f x => heq_of_eq ?_
      simp
      change 𝟙 _ ≫ (g.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ ≫ 𝟙 _ = _
      simp
  have le : (λ_ g) = eqToIso hl := by
    apply Iso.ext
    ext U
    rw [eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app]
    rfl
  have re : (ρ_ g) = eqToIso hr := by
    apply Iso.ext
    ext U
    rw [eqToIso.hom, Pseudofunctor.StrongTrans.eqToHom_as_app]
    rfl
  have drop {f : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (e : f = g)
      (m : (dmStackDerivedPullback f hX hY).obj K ⟶ L) :
      HEq ((dmEtaleDerivedTwoMorphism hX hY (eqToIso e)).inv.app K ≫ m) m := by
    subst f
    have h := dmEtaleDerivedTwoMorphism_refl_app hX hY g K
    have w := (dmEtaleDerivedTwoMorphism hX hY (Iso.refl g)).inv_hom_id_app K
    rw [h, Category.comp_id] at w
    rw [eqToIso_refl, w, Category.id_comp]
  have eq := eq_of_heq ((drop hl _).trans (hp.symm.trans (drop hr _).symm))
  rw [← le, ← re, dmEtaleDerivedPullbackLeftUnit, dmEtaleDerivedPullbackRightUnit] at eq
  simp only [Iso.trans_inv, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app_assoc,
    Functor.leftUnitor_inv_app, Functor.rightUnitor_inv_app, Category.id_comp,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.whiskerLeft_app,
    Functor.whiskerRight_app] at eq
  rw [Functor.map_comp, Category.assoc]
  have hn : (dmDerivedPullbackIdentityIso Y hY).inv.app _ ≫
      (dmStackDerivedPullback (𝟙 Y.toSchPseudofunctor) hY hY).map c =
      c ≫ (dmDerivedPullbackIdentityIso Y hY).inv.app N :=
    ((dmDerivedPullbackIdentityIso Y hY).inv.naturality c).symm
  rw [← Category.assoc, hn, Category.assoc] at eq
  exact eq

end HodgeAtoms.Stack

