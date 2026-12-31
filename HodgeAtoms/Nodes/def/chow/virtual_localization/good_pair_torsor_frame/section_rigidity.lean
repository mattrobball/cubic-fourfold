module

public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_rigidity
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_cell_rigidity
import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc

/-!
# Rigidity of 2-cells on the product of a torus and a stack

Two 2-isomorphisms between maps from the product of a split torus and a stack to a separated
Deligne-Mumford stack are equal when they agree along the unit section.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Two 2-isomorphisms between maps from the product of a split torus and a stack to a separated
Deligne-Mumford stack are equal when they agree along the unit section. -/
theorem splitTorus_cell_eq_of_section {k : Type} [Field k] {r : ℕ}
    {F : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom F (schemeStack (Spec (CommRingCat.of k)))}
    (w : StackInGroupoids.Hom F (groupSchemeActionProduct
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X ⟨F, toBase⟩).X)
    (wf : w.vcomp (actFst (G := (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X)
      toBase) = toBase.vcomp (schemeStackMap (η[(TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X]).left))
    (ws : w.vcomp (groupSchemeActionProjectionPseudofunctor
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X ⟨F, toBase⟩) =
        Pseudofunctor.StrongTrans.id F.toSchPseudofunctor)
    {Z : StackOver (Spec (CommRingCat.of k))} (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    {f g : StackInGroupoids.Hom (groupSchemeActionProduct
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X ⟨F, toBase⟩).X Z.X}
    (α β : Cell((groupSchemeActionProduct
      (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))).X ⟨F, toBase⟩).X, Z.X; f, g))
    (h : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w β) :
    α = β := by
  let S := Spec (CommRingCat.of k)
  let G := splitTorusOver S (ULift.{0} (Fin r))
  let H := TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
  let Y : StackOver S := ⟨F, toBase⟩
  let e : G ≅ H := splitTorusOverSpecIso k (ULift.{0} (Fin r))
  let φ := groupSchemeActionProductChangeGroup e.hom.hom.hom Y
  let ψ := groupSchemeActionProductChangeGroup e.inv.hom.hom Y
  have assoc : ∀ {A B C D : StackInGroupoids.{0}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a.vcomp b).vcomp c = a.vcomp (b.vcomp c) := fun a b c => strongTrans_vcomp_assoc a b c
  have proj : ψ.vcomp φ =
      Pseudofunctor.StrongTrans.id (groupSchemeActionProduct H.X Y).X.toSchPseudofunctor := by
    apply equivariantLinearization_hbq_action_product_hom_ext (G := H.X) (toBase := toBase)
    · refine (assoc ψ φ _).trans ?_
      rw [show φ.vcomp (actFst (G := H.X) toBase) = _ from
        groupSchemeActionProductChangeGroup_fst e.hom.hom.hom Y, ← assoc]
      rw [show ψ.vcomp (actFst (G := G.X) Y.toBase) = _ from
        groupSchemeActionProductChangeGroup_fst e.inv.hom.hom Y]
      apply strongTrans_eq_of_pt (P := yoneda.obj H.X.left)
      intro V x
      have hb : e.inv.hom.hom.left ≫ e.hom.hom.hom.left = 𝟙 H.X.left :=
        congrArg (fun l => l.hom.hom.left) e.inv_hom_id
      exact (Category.assoc _ _ _).trans ((congrArg (fun l => _ ≫ l) hb).trans (Category.comp_id _))
    · refine (assoc ψ φ _).trans ?_
      rw [show φ.vcomp (groupSchemeActionProjectionPseudofunctor H.X Y) = _ from
        groupSchemeActionProductChangeGroup_snd e.hom.hom.hom Y]
      exact (groupSchemeActionProductChangeGroup_snd e.inv.hom.hom Y).trans
        (@Category.id_comp StackInGroupoids.{0} _ (groupSchemeActionProduct H.X Y).X F (groupSchemeActionProjectionPseudofunctor H.X Y)).symm
  have wf' : (w.vcomp ψ).vcomp (actFst (G := G.X) toBase) =
      toBase.vcomp (schemeStackMap (η[G.X]).left) := by
    refine (assoc w ψ _).trans ?_
    rw [show ψ.vcomp (actFst (G := G.X) toBase) = _ from
      groupSchemeActionProductChangeGroup_fst e.inv.hom.hom Y, ← assoc, wf]
    apply strongTrans_eq_of_pt (P := yoneda.obj G.X.left)
    intro V x
    have hu : η[H.X] ≫ e.inv.hom.hom = η[G.X] := IsMonHom.one_hom _
    exact (Category.assoc _ _ _).trans (congrArg (fun l => _ ≫ l) (congrArg (fun l => l.left) hu))
  have ws' : (w.vcomp ψ).vcomp (groupSchemeActionProjectionPseudofunctor G.X Y) =
      Pseudofunctor.StrongTrans.id F.toSchPseudofunctor := by
    refine (assoc w ψ _).trans ?_
    rw [show ψ.vcomp (groupSchemeActionProjectionPseudofunctor G.X Y) = _ from
      groupSchemeActionProductChangeGroup_snd e.inv.hom.hom Y]
    exact ws
  have back : (w.vcomp ψ).vcomp φ = w :=
    (assoc w ψ φ).trans ((congrArg (fun t => w.vcomp t) proj).trans
      (Category.comp_id (obj := StackInGroupoids.{0}) w))
  have hw : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ((w.vcomp ψ).vcomp φ) α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ((w.vcomp ψ).vcomp φ) β := by
    rw [back]
    exact h
  have agree := torus_cell_eq_of_section (toBase := toBase) (r := r) (w.vcomp ψ) wf' ws' hDM hSep
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ α)
    (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) φ β)
    (strongTrans_iso_ext _ _ fun V x => congrArg
      (fun ca => (ca.hom.as.app V).toNatTrans.app x) hw)
  have hh : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ψ.vcomp φ) α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (ψ.vcomp φ) β :=
    strongTrans_iso_ext _ _ fun V x => congrArg
      (fun ca => (ca.hom.as.app V).toNatTrans.app ((ψ.app V).toFunctor.obj x)) agree
  rw [proj] at hh
  exact strongTrans_iso_ext _ _ fun V x => congrArg
    (fun ca => (ca.hom.as.app V).toNatTrans.app x) hh

end HodgeAtoms
