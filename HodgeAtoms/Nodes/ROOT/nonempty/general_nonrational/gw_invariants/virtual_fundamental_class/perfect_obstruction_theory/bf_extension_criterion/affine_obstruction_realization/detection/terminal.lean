module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.affine_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_direct_image_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.representable

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
local notation "I(" X ")" => schemeEtaleObj X (𝟙 X)

/-- For a specified map into an affine direct image of quasi-coherent modules,
it suffices to test invertibility on the identity chart. -/
theorem affineDirectImage_isIso_of_terminal {T U : Scheme.{u}} (f : T ⟶ U)
    [IsAffineHom f] [IsAffine U]
    {M : SheafOfModules.{u + 1} (O(U))} {N : SheafOfModules.{u + 1} (O(T))}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (a : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (D(U)) (D(T)))).obj N) (ha : Function.Bijective (a.val.app (op (I(U))))) :
    IsIso a := by
  let G := (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
    (D(U)) (D(T)))).obj N
  have hG : G.IsQuasicoherent := affine_moduleDirectImage_isQuasicoherent
    (schemeStackMap f) (D(U)) (D(T)) (schemeStackMap_affineOverTest f) N hN
  let c := (structureSheafComparison (schemeStack U)).symm
  let F := SheafOfModules.restrictScalars.{u + 1} c.hom
  haveI : F.IsEquivalence := (sheafRestrictEquiv.{u + 1} c).isEquivalence_functor
  let E := SheafOfModules.evaluation (structureSheaf (schemeStack U).toSchPseudofunctor)
    (op (I(U)))
  have hM' : (F.obj M).IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso c hM
  have hG' : (F.obj G).IsQuasicoherent := isQuasicoherent_restrictScalars_of_iso c hG
  let b : F.obj M ⟶ F.obj G := F.map a
  let i : E.obj (F.obj M) ≅ E.obj (F.obj G) :=
    (LinearEquiv.ofBijective (E.map b).hom ha).toModuleIso
  have hi : E.map b = i.hom := rfl
  obtain ⟨d, hd⟩ := (HodgeAtoms.affineEtaleTerminal_evaluation_bijective U
    inferInstance (F.obj G) (F.obj M) hG').2 i.inv
  change E.map d = i.inv at hd
  haveI : IsIso (F.map a) := by
    change IsIso b
    refine ⟨d, ?_, ?_⟩
    · apply (HodgeAtoms.affineEtaleTerminal_evaluation_bijective U
        inferInstance (F.obj M) (F.obj M) hM').1
      change E.map (b ≫ d) = E.map (𝟙 _)
      rw [E.map_comp, E.map_id, hi, hd, i.hom_inv_id]
    · apply (HodgeAtoms.affineEtaleTerminal_evaluation_bijective U
        inferInstance (F.obj G) (F.obj G) hG').1
      change E.map (d ≫ b) = E.map (𝟙 _)
      rw [E.map_comp, E.map_id, hi, hd, i.inv_hom_id]
  exact isIso_of_reflects_iso a F

end HodgeAtoms.Stack
