module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_difference_comparison_squares.smooth_of_smooth_comp
public noncomputable section
open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Cancel a representable étale chart on the right, retaining smoothness as a
property of the induced morphism of scheme stacks. -/
theorem representableSmooth_of_etale_chart_composite {F : SchPseudofunctor.{u}}
    {P P' : Scheme.{u}} (x : (schemeStack P).toSchPseudofunctor.StrongTrans F)
    (q : P' ⟶ P) (hx : IsRepresentableWith (HoldsViaSome @Etale) x)
    (h : IsRepresentableWith (HoldsViaSome @Smooth) ((schemeStackMap q).vcomp x)) :
    IsRepresentableWith (HoldsViaSome @Smooth) (schemeStackMap q) := by
  have hq : Smooth q := smooth_of_smooth_comp_etaleRep x q hx h
  refine ⟨h.1, hx.1, fun T t => ?_⟩
  let g : T ⟶ P := yoneda.preimage (homOfStrongTrans t)
  have hg : yoneda.map g = homOfStrongTrans t := yoneda.map_preimage _
  have hr_hom : homOfStrongTrans (schemeStackMap q) = yoneda.map q := by
    ext b x
    rfl
  have hpb : IsPullback (yoneda.map (Limits.pullback.fst q g))
      (yoneda.map (Limits.pullback.snd q g))
      (homOfStrongTrans (schemeStackMap q)) (homOfStrongTrans t) := by
    rw [hr_hom, ← hg]
    exact (IsPullback.of_hasPullback q g).map yoneda
  obtain ⟨R, he, htoBase⟩ := exists_spaceRep_toBase_eq
    (X := AlgSpace.ofScheme.obj P') (Y := AlgSpace.ofScheme.obj P)
    (m := schemeStackMap q) (t := t)
    (IsAlgebraicSpace.yoneda_obj (Limits.pullback q g)) hpb
  let e : yoneda.obj (Limits.pullback q g) ≅ R.space := (eqToIso he).symm
  let π : EtalePresentation R.space :=
    ⟨Limits.pullback q g, e.hom, (EtaleAtlas.of_isIso (𝟙 _)).comp_iso e⟩
  refine ⟨R, π, ?_⟩
  have hcomp : π.a ≫ R.toBase = yoneda.map (Limits.pullback.snd q g) := by
    rw [htoBase]
    simp [π, e]
  change Smooth (yoneda.preimage (π.a ≫ R.toBase))
  rw [hcomp, yoneda.preimage_map]
  infer_instance


end HodgeAtoms.Stack
