module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- In a smooth base change of a closed immersion with finite type DM ambient stack,
one can choose a single affine étale surjective chart and compatible smooth conormal
chart, with the induced map of closed subschemes cartesian. -/
theorem exists_affine_conormal_square {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} {w : StackOver.Hom W Z}
    (hZ : IsSeparatedDMFiniteType Z) (hw : IsClosedImmersion w.left)
    {F X : StackInGroupoids.{u}} {f : StackInGroupoids.Hom F X}
    {pW : StackInGroupoids.Hom W.X F} {pZ : StackInGroupoids.Hom Z.X X}
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pZ))
    (hsq : IsTwoCartesian pW w.left f pZ)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ) :
    ∃ (B : ClosedBaseChangeChart w.left) (j : StackInGroupoids.Hom (schemeStack B.u.base) W.X)
      (A : ClosedBaseChangeChart f)
      (a : (Pseudofunctor.CoGrothendieck.map pW).obj B.u ⟶ A.u)
      (b : (Pseudofunctor.CoGrothendieck.map pZ).obj (schemePointObject B.t) ⟶
        schemePointObject A.t),
      IsAffine B.T ∧ IsAffine B.u.base ∧
      IsRepresentableWith (HoldsViaSome @Etale) B.t ∧
      IsRepresentableWith (HoldsViaSome @Surjective) B.t ∧
      IsTwoCartesian j (schemeStackMap B.immersion) w.left B.t ∧
      (j.app ⟨op B.u.base⟩).toFunctor.obj ⟨⟨𝟙 B.u.base⟩⟩ = B.u.fiber ∧
      IsRepresentableWith (HoldsViaSome @Smooth) A.t ∧
      (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
        squareCellComponent pW f w.left pZ cell B.u ≫
          (Pseudofunctor.CoGrothendieck.map pZ).map B.arrow ≫ b ∧
      IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
        (show B.T ⟶ A.T from b.base) A.immersion := by
  obtain ⟨T, p, haff, -, het, hsurj⟩ := exists_affine_etale_atlas Z hZ.1 hZ.2.2
  obtain ⟨U, i, j, hi, hcart⟩ := exists_scheme_closed_chart w.left hw p.left
  obtain ⟨c, hc, hterm⟩ := hcart.exists_terminal_arrow
  have hci : AlgebraicGeometry.IsClosedImmersion (show U ⟶ T.left from c.base) := hc ▸ hi
  let B : ClosedBaseChangeChart w.left :=
    { T := T.left, t := p.left, u := schemePointObject j, arrow := c,
      closed := hci, cartesian := hterm }
  have hsm (t : StackInGroupoids.Hom (schemeStack T.left) Z.X)
      (m : schemePointObject p.left ⟶ schemePointObject t) (hm : m.base = 𝟙 _) :
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp pZ) := by
    obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow p.left t m (𝟙 T.left) hm
    rw [schemeStackMap_id_eq] at e
    have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
      isRepresentableWith_of_iso (e.symm ≪≫ (Pseudofunctor.StrongTrans.leftUnitor
        (F := (schemeStack T.left).toSchPseudofunctor) (G := Z.X.toSchPseudofunctor) t)) het
    exact compositionRepresentableEtaleSmooth _ _ ht hpZ
  have hclosed : AlgebraicGeometry.IsClosedImmersion (show B.u.base ⟶ B.T from B.arrow.base) := B.closed
  obtain ⟨A, hA, a, a', b, b', haa', hbb', hb'b, ha'a, hab⟩ :=
    exists_closedBaseChangeChart_of_square cell hsq hw (v := B.u) (p := schemePointObject B.t)
      B.arrow B.cartesian hsm
  have ha : IsIso (show B.u.base ⟶ A.u.base from a.base) :=
    ⟨a'.base, congrArg (fun k => k.base) haa', congrArg (fun k => k.base) ha'a⟩
  have hb : IsIso (show B.T ⟶ A.T from b.base) :=
    ⟨b'.base, congrArg (fun k => k.base) hbb', congrArg (fun k => k.base) hb'b⟩
  have hbc : IsTwoCartesian j (schemeStackMap B.immersion) w.left B.t := by
    change IsTwoCartesian j (schemeStackMap (show U ⟶ T.left from c.base)) w.left p.left
    rw [hc]
    exact hcart
  refine ⟨B, j, A, a, b, haff, isAffine_of_isAffineHom i, het, hsurj, hbc, rfl, hA,
    hab, IsPullback.of_vert_isIso ⟨?_⟩⟩
  have h : a.base ≫ A.arrow.base = (squareCellComponent pW f w.left pZ cell B.u).base ≫
      B.arrow.base ≫ b.base := congrArg (fun k => k.base) hab
  rw [squareCellComponent_base] at h
  exact (h.trans (Category.id_comp _)).symm

end HodgeAtoms.Stack
