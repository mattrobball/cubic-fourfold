module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.adjust_pasting
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Pull the embedding back to the chosen ambient centre. The source
square is obtained by cancelling the Cartesian obstruction square. -/
theorem regularSpecialization_cartesianFrame {X X' B B' : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {p' : X'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {i : B'.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    (e : g ≫ p ≅ p' ≫ i) (hi : IsClosedImmersion i)
    (cart : IsTwoCartesian p' g i p) (W : RelativeConeEmbeddingChart p)
    {P : Scheme.{0}} (r : P ⟶ W.P) (t : StackInGroupoids.Hom (schemeStack P) B')
    (ht : IsTwoCartesian t (schemeStackMap r) i W.toTarget)
    (Z : ∀ P : Scheme.{0}, (P ⟶ W.P) → Prop) (hz : Z P r) :
    ∃ (C : RelativeConeEmbeddingChart p')
      (sq : RelativeChartSquare (g := g) (i := i) e W C (fun _ => True)),
      IsTwoCartesian C.toTarget (schemeStackMap sq.r) i W.toTarget ∧
      IsTwoCartesian C.toSource (schemeStackMap sq.h) g W.toSource ∧ Z C.P sq.r := by
  let D := Limits.pullback r W.i
  let d : D ⟶ P := Limits.pullback.fst r W.i
  let h : D ⟶ W.U := Limits.pullback.snd r W.i
  have pb : IsPullback d h r W.i := IsPullback.of_hasPullback _ _
  have full := isTwoCartesian_paste_left ht (schemePullbackIsTwoCartesian pb) rfl rfl
  let emb : (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor :=
    schemeStackMap W.i
  let tgt : (schemeStack W.P).toSchPseudofunctor ⟶ B.toSchPseudofunctor := W.toTarget
  let src : (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := W.toSource
  let iso : emb ≫ tgt ≅ src ≫ p :=
    Bicategory.whiskerRightIso (eqToIso (schemeStackMap_def W.i)) tgt ≪≫ W.overTarget
  obtain ⟨s, hs, ⟨o⟩⟩ := exists_isTwoCartesian_of_paste (t := W.toSource) cart iso.symm full
  have cl : AlgebraicGeometry.IsClosedImmersion d :=
    MorphismProperty.of_isPullback pb.flip W.isClosedImmersion
  let C : RelativeConeEmbeddingChart p' :=
    { U := D, P := P, i := d, isClosedImmersion := cl
      toSource := s, etale := isRepresentableWith_fst_of_isTwoCartesian hs W.etale
      toTarget := t, smooth := isRepresentableWith_fst_of_isTwoCartesian ht W.smooth
      overTarget := (Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
        (eqToIso (schemeStackMap_def d)) t).symm ≪≫ o.symm }
  obtain ⟨a, _⟩ := hs.exists_lift_isEquivalence
  obtain ⟨b, _⟩ := ht.exists_lift_isEquivalence
  obtain ⟨o', ho⟩ := regularSpecialization_adjustPasting e hi W C h r pb a b
  exact ⟨{C with overTarget := o'}, ⟨h, r, trivial, pb, a, b, ho⟩, ht, hs, hz⟩

end HodgeAtoms.Stack
