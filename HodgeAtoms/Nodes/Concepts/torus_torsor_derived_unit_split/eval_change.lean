module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_section_pairs

public section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of a section of a direct image commutes with a morphism
of section pairs over a change of base chart. -/
theorem evaluateDirectImageSection_chart_change {X Y : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {W W' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (s : (sectionPairPresheaf q V hX hY).obj (op W))
    (s' : (sectionPairPresheaf q V' hX hY).obj (op W'))
    (a : V ⟶ V') (f : W ⟶ W')
    (hf : (sectionPairPresheaf q V' hX hY).map f.op s' =
      ((sectionPairFunctor q hX hY).map a).hom.app (op W) s)
    (F : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))) :
    let g := (inducedEtaleRingedToposMorphism q hX hY).geometric
    ∀ x : (g.R.obj F).obj.obj (op V'),
      evaluateDirectImageSection g
        ((sectionPairsToEtaleInverseImage hX hY q V).hom.app (op W) s)
        ((g.R.obj F).obj.map a.op x) =
      F.obj.map f.op (evaluateDirectImageSection g
        ((sectionPairsToEtaleInverseImage hX hY q V').hom.app (op W') s') x) := by
  intro g x
  let p := sectionPairsToEtaleInverseImage hX hY q V
  let p' := sectionPairsToEtaleInverseImage hX hY q V'
  refine (evaluateDirectImageSection_section_map g F a (p.hom.app (op W) s) x).trans ?_
  refine Eq.trans ?_ (evaluateDirectImageSection_point_map g F f (p'.hom.app (op W') s') x)
  apply congrArg (fun t => evaluateDirectImageSection (F := F) g t x)
  exact (congrArg (fun m => m.hom.app (op W) s)
    (sectionPairsToEtaleInverseImage_natural q hX hY a).symm).trans
      ((congrArg (p'.hom.app (op W)) hf.symm).trans (p'.hom.naturality_apply f.op s'))

end HodgeAtoms.Stack
