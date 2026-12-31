module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_factor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
public import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback.section_api.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.rep_helpers

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The sheaf morphism of a tensor representative factors through the bilinear pairing. -/
theorem tensor_hrep_factor
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor)))
    (r : rationalSectionRepresentative Y
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj A))
    (q : rationalSectionRepresentative Y
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj B)) :
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let fromY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv
    let toY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom
    let A' := toY.obj (fromY.obj A)
    let B' := toY.obj (fromY.obj B)
    let P := TauCeti.SheafOfModules.tensorProduct R A B
    let eYA := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv
      (structureSheafComparison Y).hom_inv_id A
    let eYB := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv
      (structureSheafComparison Y).hom_inv_id B
    let eYP := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv
      (structureSheafComparison Y).hom_inv_id P
    let τY (M N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
      (TauCeti.SheafOfModules.tensorProductIso R M N) ≪≫ (M.tensorUnderlyingIso N).symm
    let rP := tensorRepresentative hY A B r q
    let incl : ∀ {D E : Set (dmFiniteTypeProperStacks.points Y)}, D ⊆ E →
        (denseOpenSubterminal Y D ⟶ denseOpenSubterminal Y E) := fun hDE =>
      { app := fun V => TypeCat.ofHom fun z => ⟨⟨fun T g x => hDE (z.down.down T g x)⟩⟩
        naturality := fun _ _ _ => rfl }
    let inclR := incl (D := rP.1.1) (E := r.1.1)
      (by rw [tensorRepresentative_denseOpen hY A B r q]; exact Set.inter_subset_left)
    let inclQ := incl (D := rP.1.1) (E := q.1.1)
      (by rw [tensorRepresentative_denseOpen hY A B r q]; exact Set.inter_subset_right)
    let presheafSheaf := presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))
    let g := presheafSheaf.map inclR ≫
      rationalSectionRepresentative.toSheafHom hY (fromY.obj A) r
    let k := presheafSheaf.map inclQ ≫
      rationalSectionRepresentative.toSheafHom hY (fromY.obj B) q
    let κ := ((eYA.hom ⊗ₘ eYB.hom) ≫ (τY A B).inv ≫ eYP.inv)
    let pairR := CartesianMonoidalCategory.lift g k ≫
      CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A' B'
    let underR := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
    rationalSectionRepresentative.toSheafHom hY (fromY.obj P) rP =
      pairR ≫ underR.map κ := by
  dsimp only
  let R := structureSheafCommRing Y.toSchPseudofunctor
  let fromY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv
  let toY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom
  let A' := toY.obj (fromY.obj A)
  let B' := toY.obj (fromY.obj B)
  let P := TauCeti.SheafOfModules.tensorProduct R A B
  let eYA := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison Y).hom (structureSheafComparison Y).inv
    (structureSheafComparison Y).hom_inv_id A
  let eYB := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison Y).hom (structureSheafComparison Y).inv
    (structureSheafComparison Y).hom_inv_id B
  let eYP := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison Y).hom (structureSheafComparison Y).inv
    (structureSheafComparison Y).hom_inv_id P
  let τY (M N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
    (TauCeti.SheafOfModules.tensorProductIso R M N) ≪≫ (M.tensorUnderlyingIso N).symm
  let underR := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
    sheafCompose (etaleTopology Y.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
  let rP := tensorRepresentative hY A B r q
  let incl : ∀ {D E : Set (dmFiniteTypeProperStacks.points Y)}, D ⊆ E →
      (denseOpenSubterminal Y D ⟶ denseOpenSubterminal Y E) := fun hDE =>
    { app := fun V => TypeCat.ofHom fun z => ⟨⟨fun T g x => hDE (z.down.down T g x)⟩⟩
      naturality := fun _ _ _ => rfl }
  have hD_r : rP.1.1 ⊆ r.1.1 := by
    rw [tensorRepresentative_denseOpen hY A B r q]
    exact Set.inter_subset_left
  have hD_q : rP.1.1 ⊆ q.1.1 := by
    rw [tensorRepresentative_denseOpen hY A B r q]
    exact Set.inter_subset_right
  let inclR := incl (D := rP.1.1) (E := r.1.1) hD_r
  let inclQ := incl (D := rP.1.1) (E := q.1.1) hD_q
  let presheafSheaf := presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))
  let g := presheafSheaf.map inclR ≫
    rationalSectionRepresentative.toSheafHom hY (fromY.obj A) r
  let k := presheafSheaf.map inclQ ≫
    rationalSectionRepresentative.toSheafHom hY (fromY.obj B) q
  let κ := ((eYA.hom ⊗ₘ eYB.hom) ≫ (τY A B).inv ≫ eYP.inv)
  let pairR := CartesianMonoidalCategory.lift g k ≫
    CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A' B'
  have hFactor :
      rationalSectionRepresentative.toSheafHom hY (fromY.obj P) rP =
        pairR ≫ underR.map κ := by
    exact tensorRepresentative_toSheafHom_pairing hY A B r q inclR inclQ
  exact hFactor

end HodgeAtoms.Stack
