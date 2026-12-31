module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.chartCompatible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change

/-!
# The L2 bridge for maps through a closed immersion

Two facts let us descend an equality of arrows in the Grothendieck construction along a closed
immersion `w`:

* on each fibre, `w` is faithful, so two arrows with the same base and the same image under
  `map w` are equal;
* a closed base change chart arrow of `w` is terminal, so two arrows whose images under `map w`
  agree after composing with the chart arrow are equal.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion of stacks is injective on arrows of the Grothendieck construction with the
same source, target and base. -/
theorem coGrothendieck_map_eq_of_isClosedImmersion
    {W Z : StackInGroupoids.{u}} (w : StackInGroupoids.Hom W Z) (hw : IsClosedImmersion w)
    {x y : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor}
    {m m' : x ⟶ y} (hbase : m.base = m'.base)
    (hmap : (Pseudofunctor.CoGrothendieck.map w).map m =
      (Pseudofunctor.CoGrothendieck.map w).map m') :
    m = m' := by
  rcases m with ⟨bm, fm⟩
  rcases m' with ⟨bm', fm'⟩
  simp only at hbase
  subst bm'
  have hf_heq :
      HEq ((Pseudofunctor.CoGrothendieck.map w).map
          (⟨bm, fm⟩ : x ⟶ y)).fiber
        ((Pseudofunctor.CoGrothendieck.map w).map
          (⟨bm, fm'⟩ : x ⟶ y)).fiber :=
    hmap ▸ HEq.rfl
  have hfZ :
      ((Pseudofunctor.CoGrothendieck.map w).map
          (⟨bm, fm⟩ : x ⟶ y)).fiber =
        ((Pseudofunctor.CoGrothendieck.map w).map
          (⟨bm, fm'⟩ : x ⟶ y)).fiber :=
    eq_of_heq hf_heq
  simp only [Pseudofunctor.CoGrothendieck.map_map_fiber] at hfZ
  let φIso : _ ≅ _ :=
    { hom := (w.naturality bm.op.toLoc).hom.toNatTrans.app y.fiber
      inv := (w.naturality bm.op.toLoc).inv.toNatTrans.app y.fiber
      hom_inv_id := congrArg (fun k => k.toNatTrans.app y.fiber)
        (w.naturality bm.op.toLoc).hom_inv_id
      inv_hom_id := congrArg (fun k => k.toNatTrans.app y.fiber)
        (w.naturality bm.op.toLoc).inv_hom_id }
  have hf := congrArg (fun k => k ≫ φIso.inv) hfZ
  have hφ_inv : (w.naturality bm.op.toLoc).hom.toNatTrans.app y.fiber ≫ φIso.inv = 𝟙 _ :=
    φIso.hom_inv_id
  have hf' :
      (w.app ⟨op x.base⟩).toFunctor.map fm =
        (w.app ⟨op x.base⟩).toFunctor.map fm' := by
    simpa [hφ_inv] using hf
  letI : (w.app ⟨op x.base⟩).toFunctor.Faithful :=
    (isClosedImmersion_fibrewise_fullyFaithful w hw x.base).1
  have hfm : fm = fm' := Functor.Faithful.map_injective hf'
  rw [hfm]

/-- Two arrows into the chart object of a closed base change chart are equal if their images
under `w`, followed by the chart arrow, are equal. -/
theorem eq_of_map_comp_chartArrow_eq
    {W Z : StackInGroupoids.{u}} {w : StackInGroupoids.Hom W Z}
    (B : ClosedBaseChangeChart w)
    {x : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor}
    {m m' : x ⟶ B.u}
    (h : (Pseudofunctor.CoGrothendieck.map w).map m ≫ B.arrow =
      (Pseudofunctor.CoGrothendieck.map w).map m' ≫ B.arrow) :
    m = m' := by
  have hγ := (terminal_arrow_iff (ν := w) B.arrow).1 B.cartesian x
    ((Pseudofunctor.CoGrothendieck.map w).map m ≫ B.arrow)
  have hm : (Pseudofunctor.CoGrothendieck.map w).map m ≫ B.arrow =
      (Pseudofunctor.CoGrothendieck.map w).map m ≫ B.arrow := rfl
  have hm' : (Pseudofunctor.CoGrothendieck.map w).map m' ≫ B.arrow =
      (Pseudofunctor.CoGrothendieck.map w).map m ≫ B.arrow := h.symm
  exact hγ.unique hm hm'

end HodgeAtoms.Stack
