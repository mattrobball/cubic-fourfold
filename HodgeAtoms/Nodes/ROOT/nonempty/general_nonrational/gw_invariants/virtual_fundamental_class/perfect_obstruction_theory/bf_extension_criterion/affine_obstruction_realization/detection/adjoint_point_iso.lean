module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.conormal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.adjoint_bijective

public section

set_option autoImplicit false

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- A point detecting the adjoint on sections suffices when sections detect isomorphisms. -/
theorem conormal_adjoint_isIso_of_point
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{u + 1} (ringCatSheaf R)) (N : SheafOfModules.{u + 1} (ringCatSheaf S))
    (k : (modulePullback R S φ).obj M ⟶ N) {V : C} {U : D}
    (hiso : Function.Bijective
        (((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k).val.app (op V)) →
      IsIso ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N k))
    (p : (φ.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (he : Function.Bijective (evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N) φ.geometric p))
    (hk : Function.Bijective (fun m : M.val.obj (op V) =>
      (k.val.app (op U)).hom (modulePullbackPointValue φ M p m))) :
    ∀ Z : SheafOfModules.{u + 1} (ringCatSheaf R),
      Function.Bijective (fun g : Z ⟶ M => (modulePullback R S φ).map g ≫ k) := by
  intro Z
  let adj := modulePullbackDirectImageAdjunction R S φ
  have h := hiso (modulePullback_homEquiv_bijective_of_point φ M N k p he hk)
  apply (adj.homEquiv Z N).bijective.of_comp_iff' _ |>.mp
  simp only [Function.comp_def, adj.homEquiv_naturality_left]
  let e := asIso (adj.homEquiv M N k)
  exact ⟨fun _ _ he => (cancel_mono e.hom).mp he,
    fun f => ⟨f ≫ e.inv, by change _ ≫ e.hom = _; rw [Category.assoc, e.inv_hom_id, Category.comp_id]⟩⟩

end HodgeAtoms.Stack
