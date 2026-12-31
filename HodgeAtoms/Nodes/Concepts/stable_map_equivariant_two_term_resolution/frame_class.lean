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

public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
public import HodgeAtoms.Nodes.def.stack_layer.torsor_classifying_map
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

open scoped ZeroObject
namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- A smooth affine group scheme, a classifying map to its classifying stack with an invariant structure satisfying the unit and multiplication laws for the acting group, and a two-Cartesian square identifying the given smooth atlas with the classified torsor. -/
structure EquivariantFrameClassifyingMap {S : Scheme.{0}} {M : StackOver S}
    {T : Over S} [GrpObj T] (a : DmStackGroupAction (G := T) M.X M.toBase)
    (p : SmoothAtlas M.X.toSchPseudofunctor) where
  /-- The frame group. -/
  D : Grp (Over S)
  [aff : IsAffineHom D.X.hom]
  [sm : Smooth D.X.hom]
  /-- The classifying map. -/
  g : StackOver.Hom M (quotientStackOver D.X (Over.mk (𝟙 S)))
  /-- The given atlas is its torsor of frames. -/
  cart : IsTwoCartesian (A := schemeStack p.U) (B := schemeStack S) (C := M.X)
    (D := (quotientStackOver D.X (Over.mk (𝟙 S))).X)
    (Pseudofunctor.StrongTrans.vcomp p.map M.toBase) p.map
    (quotientAtlasMap D.X (Over.mk (𝟙 S))) g.left
  /-- Moving by the action identifies the two pullbacks. -/
  lin : Iso (C := (groupSchemeActionProduct T M).X.toSchPseudofunctor ⟶
      (quotientStackOver D.X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
    (Pseudofunctor.StrongTrans.vcomp
      (groupSchemeActionProjectionPseudofunctor (G := T) M) g.left)
    (Pseudofunctor.StrongTrans.vcomp a.smul g.left)
  /-- The identity acts trivially. -/
  unit :
    let hu : a.unitMap.vcomp ((groupSchemeActionProjectionPseudofunctor (G := T) M).vcomp g.left) =
      a.unitMap.vcomp (a.smul.vcomp g.left) := by
      rw [← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc, a.one_smul]
      exact congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k g.left) a.unitMap_snd
    Pseudofunctor.StrongTrans.whiskerLeft a.unitMap lin.hom =
      eqToHom (C := M.X.toSchPseudofunctor ⟶
        (quotientStackOver D.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) hu
  /-- The two ways to act by a pair of group elements agree. -/
  mult :
    let q := groupSchemeActionProjectionPseudofunctor (G := T) M
    let m := a.mulWhisker
    let b := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
    let r := a.faceDrop
    let h₁ : m.vcomp (q.vcomp g.left) = r.vcomp (q.vcomp g.left) := by
      rw [← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc]
      exact congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k g.left)
        (a.mulWhisker_snd.trans a.faceDrop_snd.symm)
    let h₂ : r.vcomp (a.smul.vcomp g.left) = b.vcomp (q.vcomp g.left) := by
      rw [← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc]
      exact congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k g.left)
        (equivariantLinearization_hbq S T a).symm
    let h₃ : b.vcomp (a.smul.vcomp g.left) = m.vcomp (a.smul.vcomp g.left) := by
      rw [← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc]
      exact congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k g.left) a.mul_smul.symm
    Pseudofunctor.StrongTrans.whiskerLeft m lin.hom =
      eqToHom (C := (tripDom (G := T) M.toBase).toSchPseudofunctor ⟶
        (quotientStackOver D.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) h₁ ≫
      Pseudofunctor.StrongTrans.whiskerLeft r lin.hom ≫
      eqToHom (C := (tripDom (G := T) M.toBase).toSchPseudofunctor ⟶
        (quotientStackOver D.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) h₂ ≫
      Pseudofunctor.StrongTrans.whiskerLeft b lin.hom ≫
      eqToHom (C := (tripDom (G := T) M.toBase).toSchPseudofunctor ⟶
        (quotientStackOver D.X (Over.mk (𝟙 S))).X.toSchPseudofunctor) h₃

end HodgeAtoms
