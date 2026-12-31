module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_algebraic_stack_of_fiberwiseEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart

/-! # Local finite type of a fiberwise-equivalent stack over a scheme

If `e : X ⟶ Y` is a morphism of stacks over a scheme `S` which restricts to an equivalence on
fibress, and `Y` is locally of finite type over `S`, then so is `X`: an atlas of `Y` lifts through
`e` to an atlas of `X`, the two atlases have the same structure map to `S` (the lifted atlas
maps to the chosen one by components of the fiberwise equivalence), and algebraicity transports
by `isAlgebraicStack_of_fiberwiseEquiv`. -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If `X` over a scheme `S` admits a fiberwise-equivalent morphism to `Y` over `S` locally of
finite type over `S`, then `X` is locally of finite type over `S`. -/
@[blueprint "expected_dimension_and_chow_degree.isLocallyOfFiniteTypeStack_of_fiberwiseEquiv"]
theorem isLocallyOfFiniteTypeStack_of_fiberwiseEquiv {S : Scheme.{u}} {X Y : StackOver S}
    (e : StackOver.Hom X Y) (he : e.left.IsFiberwiseEquiv)
    (hY : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Y) :
    dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X := by
  obtain ⟨hYalg, A, hAlf⟩ := (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff Y).mp hY
  refine (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff X).mpr
    ⟨isAlgebraicStack_of_fiberwiseEquiv e.left he hYalg, ?_⟩
  obtain ⟨L', ⟨hL'⟩⟩ := exists_lift_of_isFiberwiseEquiv e.left he A.U A.map
  have hSm : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) L' :=
    isRepresentableWith_of_postcomp_fiberwiseEquiv L' e.left he
      (isRepresentableWith_of_iso hL'.symm A.isSmooth)
  have hSu : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Surjective) L' :=
    isRepresentableWith_of_postcomp_fiberwiseEquiv L' e.left he
      (isRepresentableWith_of_iso hL'.symm A.isSurjective)
  let A' : SmoothAtlas X.X.toSchPseudofunctor := ⟨A.U, L', hSm, hSu⟩
  refine ⟨A', ?_⟩
  have hstr : X.atlasStr A' = Y.atlasStr A := by
    have h1 := StackOver.Hom.str_app e (T := A.U)
      (x := (L'.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
    show X.str ((L'.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) =
      Y.str ((A.map.app (.mk (op A.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
    rw [← h1]
    show pt (yoneda.obj S) _ = pt (yoneda.obj S) _
    refine hom_eq (yoneda.obj S) ((Y.toBase.app (.mk (op A.U))).toFunctor.map ?_)
    exact (hL'.hom.as.app (.mk (op A.U))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  rw [hstr]
  exact hAlf

end HodgeAtoms.Stack
