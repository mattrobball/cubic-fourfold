module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test_edge.lift
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- Pulling a comparison back around a commuting pasting gives a natural transformation on the cover. -/
theorem dmKernelPair_natural_of_paste {P Z R : StackInGroupoids.{0}} (q : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (hR : IsDeligneMumford R)
    (a b : StackInGroupoids.Hom R P) (d : StackInGroupoids.Hom P R)
    (c : (a ≫ q : R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) ≅ b ≫ q)
    {I : P.toSchPseudofunctor ⟶ P.toSchPseudofunctor}
    (ha : (I : P.toSchPseudofunctor ⟶ P.toSchPseudofunctor) ≅ d ≫ a)
    (hb : (I : P.toSchPseudofunctor ⟶ P.toSchPseudofunctor) ≅ d ≫ b)
    (hL : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ha q ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) d a q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) d b q).symm =
      Iso.refl _ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hb q) :
    let θ := dmDerivedPullbackSquareOfTwoCell q a q b c hZ hP hP hR
      ∀ (E K : DerivedCategory (DifferentialStackModules Z))
        (f : (dmStackDerivedPullback q hZ hP).obj E ⟶ (dmStackDerivedPullback q hZ hP).obj K),
        (dmStackDerivedPullback d hR hP).map
          ((dmStackDerivedPullback a hP hR).map f ≫ θ.hom.app K) =
        (dmStackDerivedPullback d hR hP).map
          (θ.hom.app E ≫ (dmStackDerivedPullback b hP hR).map f) := by
  intro θ
  let s := hb.symm ≪≫ ha
  have hWlrefl (v : R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) :
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d (Iso.refl v) =
        Iso.refl (d ≫ v) := by
    apply Iso.ext
    simp
  have hIso : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) s q =
      ((Bicategory.associator (B := SchPseudofunctor.{0}) d b q) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d (Iso.refl (b ≫ q : R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)) ≪≫
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d c).symm ≪≫
        ((Bicategory.associator (B := SchPseudofunctor.{0}) d a q) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d (Iso.refl (a ≫ q : R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor))).symm) := by
    rw [Iso.refl_trans] at hL
    dsimp only [s]
    rw [hWlrefl, hWlrefl, Iso.trans_refl, Iso.refl_trans,
      HodgeAtoms.whiskerRightIso_trans, HodgeAtoms.whiskerRightIso_symm, ← hL]
    simp only [Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc,
      Iso.symm_self_id, Iso.trans_refl]
  have hθcell := congrArg Iso.hom hIso
  have hmain : ∀ M : DerivedCategory (DifferentialStackModules Z),
      (dmStackDerivedPullback d hR hP).map (θ.hom.app M) =
        (dmDerivedPullbackCompIso a d hP hR hP).inv.app
            ((dmStackDerivedPullback q hZ hP).obj M) ≫
          (dmEtaleDerivedTwoMorphism hP hP
            s).inv.app
            ((dmStackDerivedPullback q hZ hP).obj M) ≫
          (dmDerivedPullbackCompIso b d hP hR hP).hom.app
            ((dmStackDerivedPullback q hZ hP).obj M) := by
    intro M
    have hfact : (dmDerivedPullbackCompIso (a.vcomp q) d hZ hR hP).hom.app M ≫
          (dmStackDerivedPullback d hR hP).map
            ((dmEtaleDerivedTwoMorphism hZ hR (@Iso.refl (R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (a.vcomp q)).symm).hom.app M ≫
              (dmDerivedPullbackCompIso q a hZ hP hR).hom.app M) ≫
          (dmDerivedPullbackCompIso a d hP hR hP).inv.app
            ((dmStackDerivedPullback q hZ hP).obj M) ≫
          (dmEtaleDerivedTwoMorphism hP hP
            s).inv.app
            ((dmStackDerivedPullback q hZ hP).obj M) ≫
          (dmDerivedPullbackCompIso b d hP hR hP).hom.app
            ((dmStackDerivedPullback q hZ hP).obj M) =
        (dmEtaleDerivedTwoMorphism hZ hP
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d c)).hom.app M ≫
          (dmDerivedPullbackCompIso (b.vcomp q) d hZ hR hP).hom.app M ≫
          (dmStackDerivedPullback d hR hP).map
            ((dmEtaleDerivedTwoMorphism hZ hR (@Iso.refl (R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (b.vcomp q)).symm).hom.app M ≫
              (dmDerivedPullbackCompIso q b hZ hP hR).hom.app M) :=
      HodgeAtoms.Stack.dmDerivedPullback_factorisation_coherence
        (X := Z) (Y := P) (Z := R) (T := R) (U := P) hZ hP hR hR hP
        (a.vcomp q) q (b.vcomp q) a d d b (Iso.refl _)
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d c).symm (Iso.refl _)
        s hθcell M
    simp only [Iso.refl_symm, dmEtaleDerivedTwoMorphism_refl_app,
      Category.id_comp] at hfact
    have hW : (dmEtaleDerivedTwoMorphism hZ hP
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d c)).hom.app M ≫
          (dmDerivedPullbackCompIso (b.vcomp q) d hZ hR hP).hom.app M =
        (dmDerivedPullbackCompIso (a.vcomp q) d hZ hR hP).hom.app M ≫
          (dmStackDerivedPullback d hR hP).map
            ((dmEtaleDerivedTwoMorphism hZ hR c).hom.app M) :=
      dmDerivedPullbackCompIso_whiskerLeft_app hZ hR hP d c M
    have hcancelled :
        (dmStackDerivedPullback d hR hP).map
            ((dmDerivedPullbackCompIso q a hZ hP hR).hom.app M) ≫
          ((dmDerivedPullbackCompIso a d hP hR hP).inv.app
              ((dmStackDerivedPullback q hZ hP).obj M) ≫
            (dmEtaleDerivedTwoMorphism hP hP
              s).inv.app
              ((dmStackDerivedPullback q hZ hP).obj M) ≫
            (dmDerivedPullbackCompIso b d hP hR hP).hom.app
              ((dmStackDerivedPullback q hZ hP).obj M)) =
        (dmStackDerivedPullback d hR hP).map
            ((dmEtaleDerivedTwoMorphism hZ hR c).hom.app M) ≫
          (dmStackDerivedPullback d hR hP).map
            ((dmDerivedPullbackCompIso q b hZ hP hR).hom.app M) := by
      apply (cancel_epi ((dmDerivedPullbackCompIso (a.vcomp q) d hZ hR hP).hom.app M)).mp
      rw [hfact, ← Category.assoc
        ((dmEtaleDerivedTwoMorphism hZ hP
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) d c)).hom.app M)
        ((dmDerivedPullbackCompIso (b.vcomp q) d hZ hR hP).hom.app M)
        ((dmStackDerivedPullback d hR hP).map
          ((dmDerivedPullbackCompIso q b hZ hP hR).hom.app M)), hW, Category.assoc]
    have hΦ : ((dmDerivedPullbackCompIso a d hP hR hP).inv.app
            ((dmStackDerivedPullback q hZ hP).obj M) ≫
          (dmEtaleDerivedTwoMorphism hP hP
            s).inv.app
            ((dmStackDerivedPullback q hZ hP).obj M) ≫
          (dmDerivedPullbackCompIso b d hP hR hP).hom.app
            ((dmStackDerivedPullback q hZ hP).obj M)) =
        (dmStackDerivedPullback d hR hP).map
            ((dmDerivedPullbackCompIso q a hZ hP hR).inv.app M) ≫
          ((dmStackDerivedPullback d hR hP).map
              ((dmEtaleDerivedTwoMorphism hZ hR c).hom.app M) ≫
            (dmStackDerivedPullback d hR hP).map
              ((dmDerivedPullbackCompIso q b hZ hP hR).hom.app M)) := by
      rw [← hcancelled]
      conv_rhs => rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
                        CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hΦ]
    have hθexpand : θ.hom.app M =
        (dmDerivedPullbackCompIso q a hZ hP hR).inv.app M ≫
          (dmEtaleDerivedTwoMorphism hZ hR c).hom.app M ≫
          (dmDerivedPullbackCompIso q b hZ hP hR).hom.app M :=
      dmDerivedPullbackSquareOfTwoCell_hom_app q a q b c
        hZ hP hP hR M
    rw [hθexpand]
    simp only [Functor.map_comp]
  intro E K f
  have hnat : (dmStackDerivedPullback d hR hP).map
        ((dmStackDerivedPullback a hP hR).map f) ≫
      ((dmDerivedPullbackCompIso a d hP hR hP).inv.app
          ((dmStackDerivedPullback q hZ hP).obj K) ≫
        (dmEtaleDerivedTwoMorphism hP hP
          s).inv.app
          ((dmStackDerivedPullback q hZ hP).obj K) ≫
        (dmDerivedPullbackCompIso b d hP hR hP).hom.app
          ((dmStackDerivedPullback q hZ hP).obj K)) =
    ((dmDerivedPullbackCompIso a d hP hR hP).inv.app
        ((dmStackDerivedPullback q hZ hP).obj E) ≫
      (dmEtaleDerivedTwoMorphism hP hP
        s).inv.app
        ((dmStackDerivedPullback q hZ hP).obj E) ≫
      (dmDerivedPullbackCompIso b d hP hR hP).hom.app
        ((dmStackDerivedPullback q hZ hP).obj E)) ≫
    (dmStackDerivedPullback d hR hP).map
      ((dmStackDerivedPullback b hP hR).map f) := by
    have h := ((dmDerivedPullbackCompIso a d hP hR hP).symm ≪≫
      (dmEtaleDerivedTwoMorphism hP hP
        s).symm ≪≫
      dmDerivedPullbackCompIso b d hP hR hP).hom.naturality f
    simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.comp_map] using h
  rw [Functor.map_comp, Functor.map_comp, hmain K, hmain E]
  exact hnat

/-- On the diagonal the two pullbacks of any arrow agree under the kernel pair comparison. -/
theorem dmKernelPair_diagonal {P Z : StackInGroupoids.{0}} (q : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hR : IsDeligneMumford (twoFibreProductStack q q)) :
    let R := twoFibreProductStack q q
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} q q
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} q q
    let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
      q a q b (twoFibreProductComm.{0,1} q q) hZ hP hP hR
    ∃ d : StackInGroupoids.Hom P R,
      d.vcomp a = Pseudofunctor.StrongTrans.id P.toSchPseudofunctor ∧
      d.vcomp b = Pseudofunctor.StrongTrans.id P.toSchPseudofunctor ∧
      ∀ (E K : DerivedCategory (DifferentialStackModules Z))
        (f : (dmStackDerivedPullback q hZ hP).obj E ⟶ (dmStackDerivedPullback q hZ hP).obj K),
        (dmStackDerivedPullback d hR hP).map
          ((dmStackDerivedPullback a hP hR).map f ≫ θ.hom.app K) =
        (dmStackDerivedPullback d hR hP).map
          (θ.hom.app E ≫ (dmStackDerivedPullback b hP hR).map f) := by
  intro R a b θ
  let d : StackInGroupoids.Hom P R :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} q q
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor) (Iso.refl _)
  have ha : d.vcomp a = Pseudofunctor.StrongTrans.id P.toSchPseudofunctor :=
    twoFiberProduct_lift_comp_fst_eq
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor) (Iso.refl _)
  have hb : d.vcomp b = Pseudofunctor.StrongTrans.id P.toSchPseudofunctor :=
    twoFiberProduct_lift_comp_snd_eq
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor) (Iso.refl _)
  refine ⟨d, ha, hb, ?_⟩
  exact dmKernelPair_natural_of_paste q hP hZ hR a b d (twoFibreProductComm.{0,1} q q)
    (I := Pseudofunctor.StrongTrans.id P.toSchPseudofunctor) (eqToIso ha.symm) (eqToIso hb.symm)
    (twoFiberProduct_lift_cell (P := P) (W := P) (D := P) q q
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.id P.toSchPseudofunctor) (Iso.refl _))
end HodgeAtoms
