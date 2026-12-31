module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
public import HodgeAtoms.Nodes.«def».stack_layer.absolute_edidin_graham_mixed_spaces
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.good_pair_cech_action_transition
public import HodgeAtoms.Nodes.Concepts.good_pair_marked_action_overlap
public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.def.stack_layer.edidin_graham_descended_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.comparisons
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Topology.Category.TopCat.Monoidal

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_group_label
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_torsor
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension sliceExtensionTotalComparison stackActionQuotientForget
/-- The neutral comparison identifies the quotient atlas with the marked unit on total categories. -/
def HasMarkedNeutralCell {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    let P := stackActionQuotientSlicePresentation T X.stack X.action
    let I := sliceExtensionTotalComparison X.stack.val
    let N := (stackActionQuotient_unit_marked_exists T X.stack X.action).choose_spec.2.choose
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let L := trivialTorsorFunctor T
    ∀ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n), Prop := by
  intro S T M q F A P I N W L n E β
  exact ∃ (eK : map A ⋙ W ≅ I ⋙ N.functor)
      (eQ : map q.left ⋙ sliceExtensionTotalComparison F ≅ W ⋙ Pseudofunctor.CoGrothendieck.forget _),
      (∀ x, ∃ h, (totalProj F).map (eQ.hom.app x) = eqToHom h) ∧
      (∀ x : M.X.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (I.obj x).base = (schemeStackTotalFunctor S).obj ((map M.toBase).obj x),
          eQ.inv.app ((map A).obj x) ≫
            (sliceExtensionTotalComparison F).map (totalModificationComponent β x).hom ≫
            E.hom.app ((map M.toBase).obj x) =
              (eK.hom.app x).base ≫ eqToHom (Functor.congr_obj N.functor_forget (I.obj x)) ≫ L.map (eqToHom h))

/-- The atlas square is marked by the tautological section of the good pair. -/
def HasMarkedAtlasSection {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ {i : ℤ} (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left))
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n), Prop := by
  intro S T M q F A i a P U z u t cover p e sqAtlas n E β
  let L := trivialTorsorFunctor T
  let R := torsorTotalSpace T ⋙ Mod.forget (D := Over S) T.X
  let d : L ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ 𝟭 _ :=
      eqToIso (trivialTorsorFunctor_forget T)
  exact ∃ (counitMap : L.obj U.E ⟶ (⟨a.pair.quotient, U⟩ : F.CoGrothendieck))
      (_hc : (trivialTorsorPointedFamily T).sec U.E ≫ R.map counitMap = d.hom.app U.E)
      (hf : ∀ V, IsGroupoid (F.obj ⟨V⟩)) (hs : F.IsStack (Scheme.fppfTopology.over S))
      (H : MarkedSectionSquare F hf hs L n E U.E a.pair.quotient U.π U counitMap a.classifying.left),
      let cc := twoFibreProductComm.{0, 1} z (schemeStackMap U.π.left)
      let mc := twoFibreProductComm.{0, 1} q.left a.classifying.left
      ∀ V x, (q.left.app V).toFunctor.map (cellAt sqAtlas.hom V x) ≫
        cellAt β.hom V ((p.app V).toFunctor.obj x) ≫
        (n.app V).toFunctor.map (cellAt e.hom V x) ≫
        cellAt H.cell.hom V ((u.app V).toFunctor.obj x) ≫
        (a.classifying.left.app V).toFunctor.map (cellAt cc.inv V x) =
      cellAt mc.hom V ((cover.app V).toFunctor.obj x)

/-- The quotient atlas uses right translation by the actual group element on
the marked neutral torsor and is normalized at the identity. -/
def HasLabelledAtlasCell {k : Type} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let M := X.toStackOver
    let q := stackActionQuotientForget T X.stack X.action
    let F := quotientSlice T.X (Over.mk (𝟙 S))
    let A := (stackActionQuotientAtlasMap T X.stack X.action).left
    ∀ (act : DmStackGroupAction (G := T.X) M.X M.toBase)
      (actAtlasCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (act.smul.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)
        ((groupSchemeActionProjectionPseudofunctor T.X M).vcomp
          (stackActionQuotientAtlasMap T X.stack X.action).left)),
    ∀ {i : ℤ} (a : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension),
    let P := a.principalCover q
    let U := a.pair.torsorObject
    let z := (StackOver.twoFibreProductSnd q a.classifying).left
    let u : StackInGroupoids.Hom P.X (schemeStack U.E.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} z (schemeStackMap U.π.left)
    let t := schemeStackMap U.E.hom
    let cover := (a.principalProjection q).left
    ∀ (p : StackInGroupoids.Hom P.X M.X)
      (e : (p ≫ M.toBase : P.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
      (sqAtlas : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := P.X.toSchPseudofunctor)
          (G := (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor))
        (cover.vcomp (a.toQuotient q).left)
        (p.vcomp (stackActionQuotientAtlasMap T X.stack X.action).left)), Prop := by
  intro S T M q F A act actAtlasCell i a P U z u t cover p e sqAtlas
  exact ∃ (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (E : map n ⋙ sliceExtensionTotalComparison F ≅ schemeStackTotalFunctor S ⋙ trivialTorsorFunctor T)
      (_he : ∀ x, ∃ h, (totalProj F).map (E.hom.app x) = eqToHom h)
      (β : (A ≫ q.left : M.X.toSchPseudofunctor ⟶ (sliceExtension F)) ≅ M.toBase ≫ n),
      IsTwoCartesianWithCell (F := (stackActionQuotient T X.stack X.action).X)
        (X := (quotientStackOver T.X (Over.mk (𝟙 S))).X) (F' := M.X) (X' := schemeStack S)
        q.left n A M.toBase β ∧
      AtlasGroupLabel T M act A q.left n E β actAtlasCell ∧
      (∀ V x, ∃ h, cellAt actAtlasCell.hom V ((act.unitMap.app V).toFunctor.obj x) = eqToHom h) ∧
      HasMarkedNeutralCell X n E β ∧ HasMarkedAtlasSection X a p e sqAtlas n E β

end HodgeAtoms
