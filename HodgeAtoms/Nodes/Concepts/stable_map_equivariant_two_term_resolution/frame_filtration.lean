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

public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_filtration

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.stable_torsor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.torsor_modules
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.local_frames

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- The stable-map stack admits a quasi-affine smooth atlas affine over the stack whose algebra of functions is a filtered colimit of duals of torus-linearized vector bundles. The inclusions remain monic after tensoring with any quasi-coherent module. -/
theorem stableFrameFiltration (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let _G := groupSchemeActionProduct T.X M
    let hG := groupSchemeActionProduct_isDeligneMumford T M hM
    let a := act.descendedAction
    ∀ (ht : IsDeligneMumford (tripDom (G := T.X) M.toBase)),
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (AffineFrameFiltration hM
        (fun B => DmStackModuleLinearization S T.X hM a hG ht B) p) := by
  intro S M hM _G hG a ht
  obtain ⟨p,hp,ha,⟨fr⟩⟩ := stableQuasiAffineFrameTorsor Y T hT n β act
  refine ⟨p,hp,ha,?_⟩
  obtain ⟨H,add,modu,coal,F,e,hd,J,V,v,hv,hj,G,hc,⟨triv⟩⟩ :=
    frameTorsorAssociatedModules (M := M) hM a hG ht p fr
  exact affineFrameFiltrationOfLocalFrames (M := M) hM
    (fun B => DmStackModuleLinearization S T.X hM a hG ht B) p ℂ H F e hd V v hv hj G triv

end HodgeAtoms
