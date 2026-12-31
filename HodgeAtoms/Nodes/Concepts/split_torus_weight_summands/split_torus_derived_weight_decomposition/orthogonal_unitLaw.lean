module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.common_target_unit
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_counit_eval
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.orthogonal_unit_law
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.face_cocycle

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.face_scalars
public noncomputable section
open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp
namespace HodgeAtoms
universe u

set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism

open scoped Classical in
/-- Orthogonal idempotent coefficients of an invertible map on the pullback
force the unit law for the trivial torus action. -/
theorem splitTorus_unitLaw_of_orthogonal {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) H)
    (e : TauCeti.SplitTorus.characterGroup (Fin r) → (H ⟶ H))
    (ho : ∀ i k, e i ≫ e k = if i = k then e i else 0) :
    ∀ (l : ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).obj H) ≅ (dmModulePullback (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).obj H),
      (∀ i, e i = dmModuleWeightProjectorOfProjFormula r (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
        (splitTorusProjectionFormula r ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) H hH (l.hom ≫
          (dmModulePullbackCongr hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) Y)).hom.app H) i) →
      twoTermUnitLaw S (splitTorusOver S (ULift.{u} (Fin r))).X hY (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) l := by
  intro l he
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let Z₀ := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Z : StackOver S := ⟨Z₀.X, Z₀.toBase⟩
  let act := trivialDmStackGroupAction T Y
  let P := (groupSchemeActionProduct T.X Z).X
  let p : StackInGroupoids.Hom P Z.X := groupSchemeActionProjectionPseudofunctor T.X Z
  let hP := groupSchemeActionProduct_isDeligneMumford T Z hY
  let L := dmModulePullback p hY hP
  let N := L.obj H
  have hs : act.smul = p := trivialDmStackGroupAction_smul_eq_proj T Y
  let α : N ≅ N := l ≪≫ (dmModulePullbackCongr hY hP hs).app H
  have h := splitTorus_weight_detection r Z hY H hH e ho α he
  dsimp only at h
  obtain ⟨ha, hd⟩ := h
  refine twoTermUnitLaw_of_map_eq_id hY act hP l hs.symm rfl α
    (dmModulePullback_iso_trans_heq hY hP hs H l) ?_
  exact pullback_eq_id_of_unit_scalar hY hP p act.unitMap α.hom e
    (fun i => splitTorusMonomialMultiplication Z i) ha (hd hY act.unitMap)
    (fun i => unitPullback_monomialMul_eq_id r Z hY act.unitMap act.unitMap_fst i N)

end HodgeAtoms
