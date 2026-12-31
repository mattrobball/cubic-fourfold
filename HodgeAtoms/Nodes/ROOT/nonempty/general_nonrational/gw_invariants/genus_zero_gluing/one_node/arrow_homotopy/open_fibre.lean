module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.line_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_cancel_full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- Composing the top arrow of a 2-cartesian square with the identity keeps the square 2-cartesian. -/
theorem isTwoCartesian_vcomp_id {A B C D : StackInGroupoids.{0}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian top left right bottom) :
    IsTwoCartesian (top.vcomp (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor)) left right bottom := by
  let a : A.toSchPseudofunctor ⟶ B.toSchPseudofunctor := top
  exact isTwoCartesian_of_iso_top_bot (top := a) (top' := a ≫ 𝟙 B.toSchPseudofunctor)
    (Bicategory.rightUnitor a).symm (Iso.refl _) h

/-- The inclusion of the open complement of a closed substack is fully faithful over every scheme. -/
theorem openComplement_fullyFaithful (X : StackOver S) (T : ClosedSubstack X.X)
    (b : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    ((T.openComplement X).2.left.app b).toFunctor.Full ∧
      ((T.openComplement X).2.left.app b).toFunctor.Faithful :=
  ⟨inferInstanceAs ((T.openComplementObjects X.X).prop b).ι.Full,
    inferInstanceAs ((T.openComplementObjects X.X).prop b).ι.Faithful⟩

/-- Let `U` be an open substack of `Y × A¹` that contains the fibre over a point `i` of `A¹`. Then the
fibre of `U ⟶ A¹` over `i` maps to `Y` by a fibrewise equivalence. -/
theorem openFibre_isFiberwiseEquiv {Y : StackOver S}
    (T : ClosedSubstack (arrowHomotopyProdA1 (K := K) Y).X)
    (i : StackOver.Hom (arrowHomotopyPtStack (K := K)) (arrowHomotopyA1Stack (K := K)))
    (t : StackOver.Hom (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1
      (arrowHomotopyA1Stack (K := K)))
    (ht : Nonempty (((T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2.left ≫
      (arrowHomotopyProdSnd (K := K) Y).left :
        (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1.X.toSchPseudofunctor ⟶ _) ≅ t.left))
    (hl : ∃ g : StackOver.Hom (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i)
      (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).1,
      g.left.vcomp (T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2.left =
        (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left) :
    StackInGroupoids.Hom.IsFiberwiseEquiv
      ((StackOver.twoFibreProductFst t i).left.vcomp
        ((T.openComplement (arrowHomotopyProdA1 (K := K) Y)).2.left.vcomp
          (arrowHomotopyProdFst (K := K) Y).left)) := by
  obtain ⟨θ⟩ := ht
  obtain ⟨g, hg⟩ := hl
  let P := arrowHomotopyProdA1 (K := K) Y
  let j : StackOver.Hom (T.openComplement P).1 P := (T.openComplement P).2
  let q := StackOver.twoFibreProductBaseChange t (arrowHomotopyProdSnd (K := K) Y) i j θ
  have hq := (StackOver.twoFibreProductBaseChange_isTwoCartesian t
    (arrowHomotopyProdSnd (K := K) Y) i j θ).1
  obtain ⟨c⟩ := hq.twoCell
  have hO : IsTwoCartesian
      ((StackOver.twoFibreProductFst t i).left.vcomp
        (Pseudofunctor.StrongTrans.id (T.openComplement P).1.X.toSchPseudofunctor))
      q.left j.left (g.left.vcomp j.left) := by
    rw [hg]
    exact isTwoCartesian_vcomp_id (isTwoCartesian_swap hq)
  have hid : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((Pseudofunctor.StrongTrans.id (T.openComplement P).1.X.toSchPseudofunctor).app b).toFunctor.Full ∧
      ((Pseudofunctor.StrongTrans.id
        (T.openComplement P).1.X.toSchPseudofunctor).app b).toFunctor.Faithful :=
    fun b => ⟨inferInstanceAs (𝟭 _).Full, inferInstanceAs (𝟭 _).Faithful⟩
  have hc := isTwoCartesian_cancel_full (r := Pseudofunctor.StrongTrans.id _) hid
    (openComplement_fullyFaithful P T) (Iso.refl _) hO
  have hqe : q.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom (isTwoCartesian_swap hc)
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
  have hY := lineProduct_fibre (K := K) Y i
  have hcomp : StackInGroupoids.Hom.IsFiberwiseEquiv (q.left.vcomp
      ((StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left.vcomp
        (arrowHomotopyProdFst (K := K) Y).left)) := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff] at hqe hY ⊢
    intro b
    have h₁ := hqe b
    have h₂ := hY b
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂
  refine isFiberwiseEquiv_of_iso ?_ hcomp
  let a : (StackOver.twoFibreProduct t i).X.toSchPseudofunctor ⟶ _ :=
    (StackOver.twoFibreProductFst t i).left
  let j' : (T.openComplement P).1.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor := j.left
  let f : P.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := (arrowHomotopyProdFst (K := K) Y).left
  let q' : (StackOver.twoFibreProduct t i).X.toSchPseudofunctor ⟶
    (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).X.toSchPseudofunctor := q.left
  let w : (StackOver.twoFibreProduct (arrowHomotopyProdSnd (K := K) Y) i).X.toSchPseudofunctor ⟶
    P.X.toSchPseudofunctor := (StackOver.twoFibreProductFst (arrowHomotopyProdSnd (K := K) Y) i).left
  let c' : q' ≫ w ≅ a ≫ j' := c
  exact (Bicategory.associator a j' f).symm ≪≫ Bicategory.whiskerRightIso c'.symm f ≪≫
    Bicategory.associator q' w f

end HodgeAtoms.Stack
