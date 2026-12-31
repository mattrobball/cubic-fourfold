module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal

public section
open CategoryTheory

namespace HodgeAtoms.Stack

variable {C D : Type 1} [Category.{1} C] [Category.{1} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{1}} {S : Sheaf K CommRingCat.{1}}

/-- A ringed endomorphism cell with identity direct image is the identity. -/
private theorem unitOfBeta {F : Sheaf.RingedToposMorphism R S}
    (a : Sheaf.RingedToposMorphism.Iso F F)
    (ha : a.toGeometricIso.beta = Iso.refl _) :
    a = Sheaf.RingedToposMorphism.Iso.refl F := by
  let r := Sheaf.RingedToposMorphism.Iso.refl F
  have h := congrArg (fun i : Sheaf.RingedToposMorphism.Iso F F => i.toGeometricIso.beta)
    (ringedIso_refl_trans r)
  change (r.trans r).toGeometricIso.beta = r.toGeometricIso.beta at h
  rw [ringedIso_trans_beta] at h
  have hr : r.toGeometricIso.beta.hom = 𝟙 _ := by
    apply (cancel_mono r.toGeometricIso.beta.hom).mp
    rw [Category.id_comp]
    exact congrArg Iso.hom h
  apply ringedIso_eq_of_beta_hom
  intro A
  rw [ha]
  exact congrArg (fun f => NatTrans.app f A) hr.symm

/-- Identity of the pasted cell on the right, tested after direct image. -/
theorem bigJFixed_site_right (F : Sheaf.RingedToposMorphism R S)
    {G : Sheaf.RingedToposMorphism S S}
    (z : Sheaf.RingedToposMorphism.Iso G (Sheaf.RingedToposMorphism.id S))
    (σ : Sheaf.RingedToposMorphism.Iso F (F.comp G))
    (h : σ.toGeometricIso.beta =
      (Functor.isoWhiskerRight z.toGeometricIso.beta F.geometric.R ≪≫
        F.geometric.R.leftUnitor).symm) :
    (σ.trans (ringedToposCompWhiskerSecondIso F z)).trans
      (Sheaf.RingedToposMorphism.rightUnitor F) = Sheaf.RingedToposMorphism.Iso.refl F := by
  have u : (Sheaf.RingedToposMorphism.rightUnitor F).toGeometricIso.beta =
      F.geometric.R.leftUnitor := by
    apply Iso.ext_inv
    exact NatTrans.ext (funext (Sheaf.ringedRightUnitor_beta_inv_app F))
  have w := compBetaWhiskerLeft F z (ringedToposCompWhiskerSecondIso F z)
    (ringedToposCompWhiskerSecondIso_alpha F z)
  apply unitOfBeta
  rw [ringedIso_trans_beta, ringedIso_trans_beta, w, u, h]
  erw [Iso.trans_assoc, Iso.symm_self_id]

/-- Identity of the pasted cell on the left, tested after direct image. -/
theorem bigJFixed_site_left (F : Sheaf.RingedToposMorphism R S)
    {G : Sheaf.RingedToposMorphism R R}
    (z : Sheaf.RingedToposMorphism.Iso G (Sheaf.RingedToposMorphism.id R))
    (σ : Sheaf.RingedToposMorphism.Iso F (G.comp F))
    (h : σ.toGeometricIso.beta =
      (Functor.isoWhiskerLeft F.geometric.R z.toGeometricIso.beta ≪≫
        F.geometric.R.rightUnitor).symm) :
    (σ.trans (ringedToposCompWhiskerFirstIso z F)).trans
      (Sheaf.RingedToposMorphism.leftUnitor F) = Sheaf.RingedToposMorphism.Iso.refl F := by
  have u : (Sheaf.RingedToposMorphism.leftUnitor F).toGeometricIso.beta =
      F.geometric.R.rightUnitor := by
    apply Iso.ext_inv
    exact NatTrans.ext (funext (Sheaf.ringedLeftUnitor_beta_inv_app F))
  have w := compBetaWhiskerRight z F (ringedToposCompWhiskerFirstIso z F)
    (ringedToposCompWhiskerFirstIso_alpha z F)
  apply unitOfBeta
  rw [ringedIso_trans_beta, ringedIso_trans_beta, w, u, h]
  erw [Iso.trans_assoc, Iso.symm_self_id]

end HodgeAtoms.Stack
