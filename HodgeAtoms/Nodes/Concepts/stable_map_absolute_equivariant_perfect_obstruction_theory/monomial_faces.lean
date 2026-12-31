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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.monomial_faces_proof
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
set_option cleanup.letToHave false

/-- Character coproducts on both projections with the multiplication and action laws. -/
theorem actionMonomialCoproduct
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
    let p := groupSchemeActionProjectionPseudofunctor T.X ⟨X, toBase⟩
    let b := Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker
    let Q := dmModulePullback a.faceDrop hG hT
    let M := dmModulePullback a.mulWhisker hG hT
    let B := dmModulePullback b hG hT
    let m := (dmModulePullbackSquare hT hG hG hX a.mulWhisker p a.faceDrop p
      (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm
    let w := (dmModulePullbackSquare hT hG hG hX b p a.faceDrop a.smul
      (equivariantLinearization_hbq (Spec (.of ℂ)) T.X a)).symm
    let P := dmModulePullback p hX hG
    let ad := dmModulePullbackAdj p hX hG
    let aq := dmModulePullbackAdj a.faceDrop hG hT
    ∃ (I : Type 1) (i₀ : I)
      (s : I → (P.obj Y ⟶ P.obj Y)) (t : I → (Q.obj (P.obj Y) ⟶ Q.obj (P.obj Y))),
      Nonempty (IsColimit (Cofan.mk _ fun i : I => ad.homEquiv Y (P.obj Y) (s i))) ∧
      Nonempty (IsColimit (Cofan.mk _ fun i : I => aq.homEquiv (P.obj Y) (Q.obj (P.obj Y)) (t i))) ∧
      s i₀ = 𝟙 _ ∧
      (∀ i, m.hom.app Y ≫ M.map (s i) ≫ m.inv.app Y = Q.map (s i) ≫ t i) ∧
      ∀ i, w.hom.app Y ≫ B.map (s i) ≫ w.inv.app Y ≫ Q.map y.inv = Q.map y.inv ≫ t i := by
  exact actionMonomialCoproductExplicit T hs hX a hG hT Y y hq
end HodgeAtoms
