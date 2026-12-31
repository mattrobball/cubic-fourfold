module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.sums
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit_biprod
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit_unit
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit_cocycle
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit_twist
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit_basis
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.orbit_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.recover

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.factor

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option cleanup.letToHave false in
/-- On a separated finite type complex DM stack with split torus action and DM action and triple products, let d be an equivariant morphism of linearized quasi-coherent modules. Every ordinary map from a linearized finite locally free module to the source of d killed by d factors through an equivariant map from a linearized finite locally free module also killed by d. The first factor may be nonequivariant. -/
theorem equivariantOrbitSpan {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hsep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T)
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) X.toBase)) :
    let S := Spec (CommRingCat.of ℂ)
    let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X X) hX hp
    let A := dmModulePullback a.smul hX hp
    ∀ (B F H : DifferentialStackModules X.X)
      (_ : SheafOfModules.isFiniteLocallyFree R B)
      (_ : SheafOfModules.isQuasicoherent R F)
      (_ : SheafOfModules.isQuasicoherent R H)
      (_ : DmStackModuleLinearization S T.X hX a hp ht B)
      (l : DmStackModuleLinearization S T.X hX a hp ht F)
      (r : DmStackModuleLinearization S T.X hX a hp ht H)
      (d : F ⟶ H) (_ : P.map d ≫ r.lin.hom = l.lin.hom ≫ A.map d)
      (v : B ⟶ F), v ≫ d = 0 →
      ∃ (E : DifferentialStackModules X.X) (_ : SheafOfModules.isFiniteLocallyFree R E)
        (e : DmStackModuleLinearization S T.X hX a hp ht E)
        (j : B ⟶ E) (w : E ⟶ F),
        j ≫ w = v ∧ w ≫ d = 0 ∧ P.map w ≫ l.lin.hom = e.lin.hom ≫ A.map w := by
  classical
  intro S R P A B F H hB hF hH b l r d hd v hv
  let U := dmModulePullback a.unitMap hp hX
  let M := dmModulePullback a.mulWhisker hp ht
  let D := dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht
  let R' := dmModulePullback a.faceDrop hp ht
  have : P.Additive := dmModulePullback_additive (groupSchemeActionProjectionPseudofunctor T.X X) hX hp
  have : A.Additive := dmModulePullback_additive a.smul hX hp
  have : U.Additive := dmModulePullback_additive a.unitMap hp hX
  have : M.Additive := dmModulePullback_additive a.mulWhisker hp ht
  have : D.Additive := dmModulePullback_additive (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht
  have : R'.Additive := dmModulePullback_additive a.faceDrop hp ht
  have basis := dmOrbitBasis hX hft hsep T hT a hp ht
  have b₁ := basis.choose_spec
  let c := b₁.choose
  have b₂ := b₁.choose_spec
  let z := b₂.choose
  have b₃ := b₂.choose_spec
  let y := b₃.choose
  have props := b₃.choose_spec
  have hu := props.1
  have ho := props.2.1
  have hi := props.2.2.1
  have hm := props.2.2.2.1
  have hex := props.2.2.2.2.1
  have hin := props.2.2.2.2.2.1
  have hout := props.2.2.2.2.2.2
  have coc := dmOrbitCocycle hX T a hp ht
  let γ := coc.choose
  let δ := coc.choose_spec.choose
  have hγ := coc.choose_spec.choose_spec b l v
  exact orbitFactorOfExpansion P A U M D R' (SheafOfModules.isFiniteLocallyFree R)
    (fun h k => isFiniteLocallyFree_biprod (structureSheafCommRing X.X.toSchPseudofunctor) h k)
    (DmStackModuleLinearization S T.X hX a hp ht) (fun e => e.lin) (dmOrbitBiprod hX T a hp ht)
    (B:=B) (F:=F) (H:=H) hB b l r d hd v hv (dmOrbitUnit hX T a hp ht b l v)
    γ δ hγ c z y hu ho hi hm
    (fun i => dmOrbitTwist hX T a hp ht (c i) (z i) (y i) (hu i) (ho i) (hi i) (hm i) b)
    (hex B F hB hF _) (hin B H hH)
    (hout (P.obj B) (P.obj F) (dmModulePullback_isQuasicoherent
      (groupSchemeActionProjectionPseudofunctor T.X X) hX hp F hF))

end HodgeAtoms
