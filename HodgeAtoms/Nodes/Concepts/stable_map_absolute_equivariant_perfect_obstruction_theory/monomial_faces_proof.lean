module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.linearized_cochain.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.character_projection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.character_faces
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.charts
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.rank
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_modification
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency true

/-- Explicit-term form of `actionMonomialCoproduct`: both character coproducts and the
multiplication and action laws, with every let of the main statement written out. -/
theorem actionMonomialCoproductExplicit
    (T : Grp (Over (Spec (.of ℂ)))) (hs : IsSplitTorusOver T)
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack (Spec (.of ℂ)))}
    (hX : IsDeligneMumford X)
    (a : DmStackGroupAction (G := T.X) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T.X ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := T.X) toBase))
    (Y : DifferentialStackModules X)
    (y : (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y ≅
      (dmModulePullback a.smul hX hG).obj Y)
    (hq : Y.IsQuasicoherent) :
    ∃ (I : Type 1) (i₀ : I)
      (s : I → ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y ⟶ (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y))
      (t : I → ((dmModulePullback a.faceDrop hG hT).obj ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y) ⟶ (dmModulePullback a.faceDrop hG hT).obj ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y))),
      Nonempty (IsColimit (Cofan.mk _ fun i : I => (dmModulePullbackAdj (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).homEquiv Y ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y) (s i))) ∧
      Nonempty (IsColimit (Cofan.mk _ fun i : I => (dmModulePullbackAdj a.faceDrop hG hT).homEquiv ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y) ((dmModulePullback a.faceDrop hG hT).obj ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y)) (t i))) ∧
      s i₀ = 𝟙 _ ∧
      (∀ i, (dmModulePullbackSquare hT hG hG hX a.mulWhisker (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.faceDrop (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm.hom.app Y ≫ (dmModulePullback a.mulWhisker hG hT).map (s i) ≫ (dmModulePullbackSquare hT hG hG hX a.mulWhisker (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.faceDrop (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm.inv.app Y = (dmModulePullback a.faceDrop hG hT).map (s i) ≫ t i) ∧
      ∀ i, (dmModulePullbackSquare hT hG hG hX (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.faceDrop a.smul (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm.hom.app Y ≫ (dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hG hT).map (s i) ≫ (dmModulePullbackSquare hT hG hG hX (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.faceDrop a.smul (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm.inv.app Y ≫ (dmModulePullback a.faceDrop hG hT).map y.inv = (dmModulePullback a.faceDrop hG hT).map y.inv ≫ t i := by
  classical
  obtain ⟨r, ⟨φ⟩⟩ := dmOrbitRank T hs
  let e : T.X ≅ (splitTorusOver (Spec (.of ℂ)) (ULift.{0} (Fin r))).X :=
    (Grp.forget _).mapIso φ
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  have : Smooth (splitTorusOver (Spec (.of ℂ)) (ULift.{0} (Fin r))).X.hom :=
    smooth_splitTorusOver r
  have : Smooth T.X.hom := by
    rw [← Over.w e.hom]
    infer_instance
  have : IsAffineHom T.X.hom := by
    rw [← Over.w e.hom]
    infer_instance
  have charts := dmOrbitCharts (X := ⟨X, toBase⟩) hX T a hG hT r φ
  let k := charts.choose
  let j := charts.choose_spec.choose
  have h := charts.choose_spec.choose_spec
  have faces := dmOrbitFaces (X := ⟨X, toBase⟩) hX T a hG hT r φ k j h.2.2.2.2.1 h.2.2.2.2.2
  let c := faces.choose
  let z := faces.choose_spec.choose
  let u := faces.choose_spec.choose_spec.choose
  have f := faces.choose_spec.choose_spec.choose_spec
  have ha := coinductionCharacterCoproduct (X := ⟨X, toBase⟩) hX hG
      (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) r k h.1 h.2.2.1 c
      f.2.2.2.2.1 Y hq
  have hb := coinductionCharacterCoproduct (X := groupSchemeActionProduct T.X ⟨X, toBase⟩) hG hT
      a.faceDrop r j h.2.1 h.2.2.2.1 z f.2.2.2.2.2
      ((dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG).obj Y)
      (dmModulePullback_isQuasicoherent (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG Y hq)
  let P : DifferentialStackModules X ⥤
      DifferentialStackModules (groupSchemeActionProduct T.X ⟨X, toBase⟩).X :=
    dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) hX hG
  let Q : DifferentialStackModules (groupSchemeActionProduct T.X ⟨X, toBase⟩).X ⥤
      DifferentialStackModules (tripDom (G := T.X) toBase) :=
    dmModulePullback a.faceDrop hG hT
  refine ⟨ULift.{1} (TauCeti.SplitTorus.characterGroup (Fin r)), ULift.up 1,
    fun i => (c i.down).hom.app (P.obj Y),
    fun i => (z i.down).hom.app (Q.obj (P.obj Y)),
    ?_, ?_, ?_, ?_, ?_⟩
  · convert ha.1 using 2
  · convert hb.1 using 2
  · convert ha.2 using 2
  · intro i
    exact (actionCharacterFaceLaws
      (dmModulePullback a.faceDrop hG hT) (dmModulePullback a.mulWhisker hG hT)
      (dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hG hT)
      y.inv
      ((dmModulePullbackSquare hT hG hG hX a.mulWhisker
        (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.faceDrop
        (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩)
        (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm.app Y)
      ((dmModulePullbackSquare hT hG hG hX
        (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
        (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.faceDrop a.smul
        (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm.app Y)
      (c i.down) (z i.down) (u i.down) (f.2.1 i.down _) (f.2.2.1 i.down _)
      (f.2.2.2.1 i.down _)).1
  · intro i
    exact (actionCharacterFaceLaws
      (dmModulePullback a.faceDrop hG hT) (dmModulePullback a.mulWhisker hG hT)
      (dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hG hT)
      y.inv
      ((dmModulePullbackSquare hT hG hG hX a.mulWhisker
        (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.faceDrop
        (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩)
        (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm.app Y)
      ((dmModulePullbackSquare hT hG hG hX
        (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
        (groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩) a.faceDrop a.smul
        (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm.app Y)
      (c i.down) (z i.down) (u i.down) (f.2.1 i.down _) (f.2.2.1 i.down _)
      (f.2.2.2.1 i.down _)).2
end HodgeAtoms
