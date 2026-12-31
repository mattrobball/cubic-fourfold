module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.double_unit
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.section_rigidity
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

attribute [local instance] Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {k : Type} [Field k] {r : ℕ}
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme k (ULift (Fin r)))

/-- Equality of cells on the torus action nerve is detected at the double unit. -/
theorem exists_rigidDoubleUnit {Y Z : StackOver (Spec (CommRingCat.of k))}
    (a : DmStackGroupAction (G := T) Y.X Y.toBase)
    (hDM : IsDeligneMumford Z.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (q : StackInGroupoids.Hom (groupSchemeActionProduct T (groupSchemeActionProduct T Y)).X
      (tripDom (G := T) Y.toBase))
    (e : Cell(tripDom (G := T) Y.toBase, tripDom (G := T) Y.toBase;
      a.assoc.vcomp q, Pseudofunctor.StrongTrans.id _)) :
    ∃ s : StackInGroupoids.Hom Y.X (tripDom (G := T) Y.toBase),
      s.vcomp a.faceDrop = a.unitMap ∧ s.vcomp a.mulWhisker = a.unitMap ∧
      s.vcomp (a.assoc.vcomp a.actWhisker) = a.unitMap ∧
      ∀ {l m : StackInGroupoids.Hom (tripDom (G := T) Y.toBase) Z.X}
        (α β : Cell(tripDom (G := T) Y.toBase, Z.X; l, m)),
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s α =
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s β → α = β := by
  obtain ⟨w, wf, ws⟩ := exists_actionOuterUnit T (groupSchemeActionProduct T Y)
  obtain ⟨s, s₀, s₁, s₂, sa⟩ := exists_actionDoubleUnit a w wf ws
  refine ⟨s, s₀, s₁, s₂, ?_⟩
  intro l m α β hs
  have move (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x y : (tripDom (G := T) Y.toBase).toSchPseudofunctor.obj V) (i : x ≅ y)
      (h : (α.hom.as.app V).toNatTrans.app x = (β.hom.as.app V).toNatTrans.app x) :
      (α.hom.as.app V).toNatTrans.app y = (β.hom.as.app V).toNatTrans.app y := by
    rw [← cancel_epi ((l.app V).toFunctor.map i.hom)]
    exact ((α.hom.as.app V).toNatTrans.naturality i.hom).trans
      ((congrArg (· ≫ _) h).trans ((β.hom.as.app V).toNatTrans.naturality i.hom).symm)
  have he (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : (tripDom (G := T) Y.toBase).toSchPseudofunctor.obj V) :
      ((a.assoc.vcomp q).app V).toFunctor.obj x ≅ x :=
    ⟨(e.hom.as.app V).toNatTrans.app x, (e.inv.as.app V).toNatTrans.app x,
      congrArg (fun z => (z.as.app V).toNatTrans.app x) e.hom_inv_id,
      congrArg (fun z => (z.as.app V).toNatTrans.app x) e.inv_hom_id⟩
  have eq : Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q α =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q β := by
    apply splitTorus_cell_eq_of_section (F := (groupSchemeActionProduct T Y).X)
      (toBase := (groupSchemeActionProduct T Y).toBase) (r := r) w (wf.trans (actionGroupOne_def _)) ws hDM hSep
    apply splitTorus_cell_eq_of_section (F := Y.X) (toBase := Y.toBase) (r := r)
      a.unitMap a.unitMap_fst a.unitMap_snd hDM hSep
    apply strongTrans_iso_ext
    intro V x
    have kx := congrArg (fun t => (t.app V).toFunctor.obj x) sa
    exact move V _ _ ((he V ((s.app V).toFunctor.obj x)).symm ≪≫
      (q.app V).toFunctor.mapIso (eqToIso kx))
      (congrArg (fun z => (z.hom.as.app V).toNatTrans.app x) hs)
  exact strongTrans_iso_ext _ _ fun V x => move V _ _ (he V x)
    (congrArg (fun z => (z.hom.as.app V).toNatTrans.app ((a.assoc.app V).toFunctor.obj x)) eq)

end HodgeAtoms
