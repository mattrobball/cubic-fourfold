module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_cell_rigidity
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.transfer
import Mathlib.CategoryTheory.Monoidal.Mon

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqCell" h:arg =>
  @CategoryTheory.eqToIso (@Quiver.Hom SchPseudofunctor _ _ _)
    (Pseudofunctor.StrongTrans.homCategory) _ _ h

/-- The forward transfer map between the two action products, followed by the unit section of
the trivial action of the base-changed split torus, agrees up to a cell with the unit section of
the given action of the affine split torus. -/
noncomputable def splitTorusUnitCell {k : Type} [Field k] {r : ℕ}
    (Y : AffineEquivariantDMStack k r)
    (action : DmStackGroupAction (S := Spec (CommRingCat.of k))
      (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X) Y.toStackOver.X
      Y.toStackOver.toBase)
    (φ : StackInGroupoids.Hom
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X)
    (hφfst : Cell((groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left;
      φ.vcomp (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase),
      (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase).vcomp
        (schemeStackMap (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom.left)))
    (hφsnd : Cell((groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      φ.vcomp (TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase),
      TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase)) :
    Cell(Y.toStackOver.X,
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X;
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)))
        Y.stack).unitMap.vcomp φ, action.unitMap) := by
  let e : splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)) ≅
      TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)) :=
    splitTorusOverSpecIso k (ULift.{0} (Fin r))
  let trivialAct : DmStackGroupAction (S := Spec (CommRingCat.of k))
      (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
      Y.toStackOver.X Y.toStackOver.toBase :=
    trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) Y.stack
  have hunit_sg : (Over.forget (Spec (CommRingCat.of k))).map
        (η[(splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X]) ≫
        e.hom.hom.hom.left =
      (Over.forget (Spec (CommRingCat.of k))).map
        (η[(TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X]) := by
    have h1 : η[(splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X] ≫
          e.hom.hom.hom =
        η[(TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X] :=
      IsMonHom.one_hom _
    have h2 := congrArg (Over.forget (Spec (CommRingCat.of k))).map h1
    rw [Functor.map_comp] at h2
    exact h2
  have hε₁ : Cell(Y.toStackOver.X,
      schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left;
      (trivialAct.unitMap.vcomp φ).vcomp
        (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase),
      action.unitMap.vcomp
        (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase)) := by
    apply Iso.trans (eqCell (strongTrans_vcomp_assoc trivialAct.unitMap φ
      (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase)))
    apply Iso.trans (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
      trivialAct.unitMap hφfst)
    apply Iso.trans (eqCell (strongTrans_vcomp_assoc trivialAct.unitMap
      (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase)
      (schemeStackMap e.hom.hom.hom.left)).symm)
    apply Iso.trans (eqCell (congrArg
      (fun φ => φ.vcomp (schemeStackMap e.hom.hom.hom.left)) trivialAct.unitMap_fst))
    apply Iso.trans (eqCell (strongTrans_vcomp_assoc Y.toStackOver.toBase
      (schemeStackMap ((Over.forget (Spec (CommRingCat.of k))).map
        (η[(splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X])))
      (schemeStackMap e.hom.hom.hom.left)))
    apply Iso.trans (eqCell (congrArg
      (fun φ => Y.toStackOver.toBase.vcomp φ) (schemeStackMap_comp_eq _ _).symm))
    apply Iso.trans (eqCell (congrArg
      (fun t => Y.toStackOver.toBase.vcomp (schemeStackMap t)) hunit_sg))
    exact eqCell action.unitMap_fst.symm
  have hε₂ : Cell(Y.toStackOver.X, Y.toStackOver.X;
      (trivialAct.unitMap.vcomp φ).vcomp
        (TauCeti.Stack.twoFiberProduct.snd
          (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
          Y.toStackOver.toBase),
      action.unitMap.vcomp
        (groupSchemeActionProjectionPseudofunctor
          (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver)) := by
    apply Iso.trans (eqCell (strongTrans_vcomp_assoc trivialAct.unitMap φ
      (TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase)))
    apply Iso.trans (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
      trivialAct.unitMap hφsnd)
    apply Iso.trans (eqCell trivialAct.unitMap_snd)
    exact eqCell action.unitMap_snd.symm
  exact twoFibreProductHomIso
    (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
    Y.toStackOver.toBase hε₁ hε₂

/-- The first projection of the composite of the backward and forward transfer maps agrees up
to a cell with the first projection of the identity. -/
noncomputable def splitTorusCompCellFst {k : Type} [Field k] {r : ℕ}
    (Y : AffineEquivariantDMStack k r)
    (φ : StackInGroupoids.Hom
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X)
    (ψ : StackInGroupoids.Hom
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X)
    (hφfst : Cell((groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left;
      φ.vcomp (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase),
      (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase).vcomp
        (schemeStackMap (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom.left)))
    (hψfst : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X.left;
      ψ.vcomp (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase),
      (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase).vcomp
        (schemeStackMap (splitTorusOverSpecIso k (ULift.{0} (Fin r))).inv.hom.hom.left))) :
    Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left;
      (ψ.vcomp φ).vcomp
        (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase),
      (Pseudofunctor.StrongTrans.id
        (StackInGroupoids.toSchPseudofunctor
          (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
            Y.toStackOver).X)).vcomp
        (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase)) := by
  let e : splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)) ≅
      TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)) :=
    splitTorusOverSpecIso k (ULift.{0} (Fin r))
  have hcomp_gs : e.inv.hom.hom.left ≫ e.hom.hom.hom.left =
      𝟙 ((TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left) := by
    have h := congrArg
      (fun φ : TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)) ⟶
        TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)) => φ.hom.hom.left) e.inv_hom_id
    exact h
  have hid_sch : schemeStackMap
        (𝟙 ((TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left)) =
      Pseudofunctor.StrongTrans.id
        (schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left).toSchPseudofunctor :=
    strongTrans_eq_of_pt
      (P := yoneda.obj ((TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left))
      (fun _ _ => rfl)
  apply Iso.trans (eqCell (strongTrans_vcomp_assoc ψ φ
    (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase)))
  apply Iso.trans (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ψ hφfst)
  apply Iso.trans (eqCell (strongTrans_vcomp_assoc ψ
    (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase)
    (schemeStackMap e.hom.hom.hom.left)).symm)
  apply Iso.trans (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hψfst
    (schemeStackMap e.hom.hom.hom.left))
  apply Iso.trans (eqCell (strongTrans_vcomp_assoc
    (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase)
    (schemeStackMap e.inv.hom.hom.left)
    (schemeStackMap e.hom.hom.hom.left)))
  apply Iso.trans (eqCell (congrArg
    (fun φ => (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase).vcomp φ)
    (schemeStackMap_comp_eq _ _).symm))
  apply Iso.trans (eqCell (congrArg
    (fun t => (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase).vcomp (schemeStackMap t))
    hcomp_gs))
  apply Iso.trans (eqCell (congrArg
    (fun φ => (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase).vcomp φ)
    hid_sch))
  exact eqCell (vcomp_id_eq_id_vcomp
    (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase))

/-- The second projection of the composite of the backward and forward transfer maps agrees up
to a cell with the second projection of the identity. -/
noncomputable def splitTorusCompCellSnd {k : Type} [Field k] {r : ℕ}
    (Y : AffineEquivariantDMStack k r)
    (φ : StackInGroupoids.Hom
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X)
    (ψ : StackInGroupoids.Hom
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X)
    (hφsnd : Cell((groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      φ.vcomp (TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase),
      TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase))
    (hψsnd : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      ψ.vcomp (TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase),
      TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase)) :
    Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      (ψ.vcomp φ).vcomp
        (TauCeti.Stack.twoFiberProduct.snd
          (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
          Y.toStackOver.toBase),
      (Pseudofunctor.StrongTrans.id
        (StackInGroupoids.toSchPseudofunctor
          (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
            Y.toStackOver).X)).vcomp
        (TauCeti.Stack.twoFiberProduct.snd
          (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
          Y.toStackOver.toBase)) := by
  apply Iso.trans (eqCell (strongTrans_vcomp_assoc ψ φ
    (TauCeti.Stack.twoFiberProduct.snd
      (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase)))
  apply Iso.trans (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ψ hφsnd)
  apply Iso.trans hψsnd
  let σs : StackInGroupoids.Hom
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X Y.toStackOver.X :=
    TauCeti.Stack.twoFiberProduct.snd
      (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase
  have hidv : σs =
      (Pseudofunctor.StrongTrans.id
        (StackInGroupoids.toSchPseudofunctor
          (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
            Y.toStackOver).X)).vcomp σs :=
    (Category.id_comp (obj := StackInGroupoids.{0}) _).symm
  exact eqCell hidv

/-- The backward transfer map followed by the forward transfer map between the two action
products agrees up to a cell with the identity. -/
noncomputable def splitTorusCompCell {k : Type} [Field k] {r : ℕ}
    (Y : AffineEquivariantDMStack k r)
    (φ : StackInGroupoids.Hom
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X)
    (ψ : StackInGroupoids.Hom
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X)
    (hφfst : Cell((groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left;
      φ.vcomp (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase),
      (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase).vcomp
        (schemeStackMap (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom.left)))
    (hφsnd : Cell((groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      φ.vcomp (TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase),
      TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase))
    (hψfst : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X.left;
      ψ.vcomp (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase),
      (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase).vcomp
        (schemeStackMap (splitTorusOverSpecIso k (ULift.{0} (Fin r))).inv.hom.hom.left)))
    (hψsnd : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      ψ.vcomp (TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase),
      TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase)) :
    Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X;
      ψ.vcomp φ,
      Pseudofunctor.StrongTrans.id
        (StackInGroupoids.toSchPseudofunctor
          (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
            Y.toStackOver).X)) := by
  have hσ₁ : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left;
      (ψ.vcomp φ).vcomp
        (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase),
      (Pseudofunctor.StrongTrans.id
        (StackInGroupoids.toSchPseudofunctor
          (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
            Y.toStackOver).X)).vcomp
        (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase)) :=
    splitTorusCompCellFst Y φ ψ hφfst hψfst
  have hσ₂ : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      (ψ.vcomp φ).vcomp
        (TauCeti.Stack.twoFiberProduct.snd
          (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
          Y.toStackOver.toBase),
      (Pseudofunctor.StrongTrans.id
        (StackInGroupoids.toSchPseudofunctor
          (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
            Y.toStackOver).X)).vcomp
        (TauCeti.Stack.twoFiberProduct.snd
          (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
          Y.toStackOver.toBase)) :=
    splitTorusCompCellSnd Y φ ψ hφsnd hψsnd
  exact twoFibreProductHomIso
    (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
    Y.toStackOver.toBase hσ₁ hσ₂

/-- Two 2-isomorphisms between maps from the product of the affine split torus and a stack to a
separated Deligne-Mumford stack are equal when they agree after whiskering with the unit section
of the action. -/
theorem splitTorus_cell_eq_of_unit {k : Type} [Field k] {r : ℕ}
    (Y : AffineEquivariantDMStack k r)
    (action : DmStackGroupAction (S := Spec (CommRingCat.of k))
      (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X) Y.toStackOver.X Y.toStackOver.toBase)
    {Z : StackOver (Spec (CommRingCat.of k))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {f g : StackInGroupoids.Hom (groupSchemeActionProduct
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X Z.X}
    (α β : Cell((groupSchemeActionProduct
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X, Z.X; f, g))
    (h : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) action.unitMap α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) action.unitMap β) :
    α = β := by
  classical
  -- The canonical identification of the two models of the split torus.
  let e : splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r)) ≅
      TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r)) :=
    splitTorusOverSpecIso k (ULift.{0} (Fin r))
  -- The trivial action of the base-changed torus on the underlying stack.
  let trivialAct : DmStackGroupAction (S := Spec (CommRingCat.of k))
      (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
      Y.toStackOver.X Y.toStackOver.toBase :=
    trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) Y.stack
  -- Forward transfer map between the two action products.
  let Aφ : StackInGroupoids.Hom
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left) :=
    (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase).vcomp (schemeStackMap e.hom.hom.hom.left)
  let Bφ : StackInGroupoids.Hom
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X Y.toStackOver.X :=
    TauCeti.Stack.twoFiberProduct.snd
      (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase
  have hθφ : @Iso (StackInGroupoids.toSchPseudofunctor
        (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
          Y.toStackOver).X ⟶
      StackInGroupoids.toSchPseudofunctor (schemeStack (Spec (CommRingCat.of k))))
      Pseudofunctor.StrongTrans.homCategory
      (Aφ.vcomp (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)))
      (Bφ.vcomp Y.toStackOver.toBase) := by
    have step1 : Cell((groupSchemeActionProduct
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
        schemeStack (Spec (CommRingCat.of k));
        Aφ.vcomp (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)),
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase).vcomp
          ((schemeStackMap e.hom.hom.hom.left).vcomp
            (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)))) :=
      eqToIso (strongTrans_vcomp_assoc
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase)
        (schemeStackMap e.hom.hom.hom.left)
        (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)))
    have step2 : Cell((groupSchemeActionProduct
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
        schemeStack (Spec (CommRingCat.of k));
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase).vcomp
          ((schemeStackMap e.hom.hom.hom.left).vcomp
            (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))),
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase).vcomp
          (schemeStackMap (e.hom.hom.hom.left ≫
            (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.hom))) :=
      eqToIso (congrArg _ (schemeStackMap_comp_eq _ _).symm)
    have step3 : Cell((groupSchemeActionProduct
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
        schemeStack (Spec (CommRingCat.of k));
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase).vcomp
          (schemeStackMap (e.hom.hom.hom.left ≫
            (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.hom)),
        (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase).vcomp
          (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))) :=
      eqToIso (congrArg
        (fun t => (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
          Y.toStackOver.toBase).vcomp (schemeStackMap t))
        (Over.w e.hom.hom.hom))
    exact step1 ≪≫ step2 ≪≫ step3 ≪≫
      Stack.twoFibreProductComm
        (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase
  let φ : StackInGroupoids.Hom
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X :=
    Stack.twoFibreProductLift
      (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase Aφ Bφ hθφ
  have hφfst : Cell((groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X.left;
      φ.vcomp (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase), Aφ) :=
    Stack.twoFibreProductLift_fstIso
      (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase Aφ Bφ hθφ
  have hφsnd : Cell((groupSchemeActionProduct
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      φ.vcomp (TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase), Bφ) :=
    Stack.twoFibreProductLift_sndIso
      (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase Aφ Bφ hθφ
  -- Backward transfer map.
  let Aψ : StackInGroupoids.Hom
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (schemeStack (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X.left) :=
    (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      Y.toStackOver.toBase).vcomp (schemeStackMap e.inv.hom.hom.left)
  let Bψ : StackInGroupoids.Hom
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X Y.toStackOver.X :=
    TauCeti.Stack.twoFiberProduct.snd
      (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase
  have hθψ : @Iso (StackInGroupoids.toSchPseudofunctor
        (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
          Y.toStackOver).X ⟶
      StackInGroupoids.toSchPseudofunctor (schemeStack (Spec (CommRingCat.of k))))
      Pseudofunctor.StrongTrans.homCategory
      (Aψ.vcomp (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)))
      (Bψ.vcomp Y.toStackOver.toBase) := by
    apply Iso.trans (eqCell (strongTrans_vcomp_assoc
      (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase)
      (schemeStackMap e.inv.hom.hom.left)
      (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))))
    apply Iso.trans (eqCell (congrArg
      (fun φ => (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase).vcomp φ)
      (schemeStackMap_comp_eq _ _).symm))
    apply Iso.trans (eqCell (congrArg
      (fun t => (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase).vcomp (schemeStackMap t))
      (Over.w e.inv.hom.hom)))
    exact Stack.twoFibreProductComm
      (groupToBase (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase
  let ψ : StackInGroupoids.Hom
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X
      (groupSchemeActionProduct (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
        Y.toStackOver).X :=
    Stack.twoFibreProductLift
      (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase Aψ Bψ hθψ
  have hψfst : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      schemeStack (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X.left;
      ψ.vcomp (actFst (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X)
        Y.toStackOver.toBase), Aψ) :=
    Stack.twoFibreProductLift_fstIso
      (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase Aψ Bψ hθψ
  have hψsnd : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      Y.toStackOver.X;
      ψ.vcomp (TauCeti.Stack.twoFiberProduct.snd
        (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
        Y.toStackOver.toBase), Bψ) :=
    Stack.twoFibreProductLift_sndIso
      (groupToBase (G := (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X))
      Y.toStackOver.toBase Aψ Bψ hθψ
  -- Forward followed by the trivial unit agrees with the given unit, up to a cell.
  let ε : Cell(Y.toStackOver.X,
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X;
      trivialAct.unitMap.vcomp φ, action.unitMap) :=
    splitTorusUnitCell Y action φ hφfst hφsnd
  -- Backward followed by forward agrees with the identity, up to a cell.
  let σ : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X,
      (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
        Y.toStackOver).X;
      ψ.vcomp φ,
      Pseudofunctor.StrongTrans.id
        (StackInGroupoids.toSchPseudofunctor
          (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
            Y.toStackOver).X)) :=
    splitTorusCompCell Y φ ψ hφfst hφsnd hψfst hψsnd
  -- Transfer the whiskering equality across the unit cell.
  have key : ∀ τ : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X, Z.X; f, g),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (trivialAct.unitMap.vcomp φ) τ =
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ε f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) action.unitMap τ ≪≫
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ε g).symm := by
    intro τ
    calc Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
            (trivialAct.unitMap.vcomp φ) τ
        = (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
              (trivialAct.unitMap.vcomp φ) τ ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ε g) ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ε g).symm := by
          rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
      _ = Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ε f ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) action.unitMap τ ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) ε g).symm := by
          rw [← cell_interchange ε τ]
          exact Iso.trans_assoc _ _ _
  have hcomp : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        (trivialAct.unitMap.vcomp φ) α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        (trivialAct.unitMap.vcomp φ) β := by
    rw [key α, key β, h]
  have h' : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) trivialAct.unitMap
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ α) =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) trivialAct.unitMap
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ β) := by
    apply schIso_ext
    intro V x
    have hh := congrArg (fun τ => ((τ.hom.as.app V).toNatTrans.app x)) hcomp
    simp only [Bicategory.whiskerLeftIso_hom] at hh ⊢
    exact hh
  -- Apply rigidity for the base-changed torus.
  have hαβ : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ β := by
    exact torus_cell_eq_of_unit (action := trivialAct) hDM hSep
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ α)
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ β) h'
  -- Cancel the forward map by the backward map.
  have hcomp₂ : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ψ.vcomp φ) α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ψ.vcomp φ) β := by
    show Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ψ ≫ φ) α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ψ ≫ φ) β
    rw [whisker_comp_left, whisker_comp_left, hαβ]
  have key₂ : ∀ τ : Cell((groupSchemeActionProduct
        (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X Y.toStackOver).X, Z.X; f, g),
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
          (Pseudofunctor.StrongTrans.id
            (StackInGroupoids.toSchPseudofunctor
              (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
                Y.toStackOver).X)) τ =
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) σ f).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ψ.vcomp φ) τ ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) σ g := by
    intro τ
    calc Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
            (Pseudofunctor.StrongTrans.id
              (StackInGroupoids.toSchPseudofunctor
                (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
                  Y.toStackOver).X)) τ
        = (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) σ f).symm ≪≫
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) σ f ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
                (Pseudofunctor.StrongTrans.id
                  (StackInGroupoids.toSchPseudofunctor
                    (groupSchemeActionProduct
                      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
                      Y.toStackOver).X)) τ) := by
          rw [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
      _ = (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) σ f).symm ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ψ.vcomp φ) τ ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) σ g := by
          rw [cell_interchange σ τ]
  have hid : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        (Pseudofunctor.StrongTrans.id
          (StackInGroupoids.toSchPseudofunctor
            (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
              Y.toStackOver).X)) α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        (Pseudofunctor.StrongTrans.id
          (StackInGroupoids.toSchPseudofunctor
            (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
              Y.toStackOver).X)) β := by
    rw [key₂ α, key₂ β, hcomp₂]
  -- Whiskering by the identity is conjugation by the left unitor.
  have hαeq : α = (Bicategory.leftUnitor f).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        (Pseudofunctor.StrongTrans.id
          (StackInGroupoids.toSchPseudofunctor
            (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
              Y.toStackOver).X)) α ≪≫ Bicategory.leftUnitor g := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
    exact Bicategory.id_whiskerLeft_symm (B := SchPseudofunctor.{0}) α.hom
  have hβeq : β = (Bicategory.leftUnitor f).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
        (Pseudofunctor.StrongTrans.id
          (StackInGroupoids.toSchPseudofunctor
            (groupSchemeActionProduct (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X
              Y.toStackOver).X)) β ≪≫ Bicategory.leftUnitor g := by
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom]
    exact Bicategory.id_whiskerLeft_symm (B := SchPseudofunctor.{0}) β.hom
  rw [hαeq, hβeq, hid]

end HodgeAtoms
