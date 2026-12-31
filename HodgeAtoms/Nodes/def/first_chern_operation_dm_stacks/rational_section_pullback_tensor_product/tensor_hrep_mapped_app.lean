module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_mapped
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_hrep_factor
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

/-- The mapped pairing equation for two fixed rational section representatives. -/
theorem tensor_hrep_mapped_app
    {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor)))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullDense : ∀ D : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) D →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) D →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' D))
    (r : rationalSectionRepresentative Y
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj A))
    (q : rationalSectionRepresentative Y
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj B)) :
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing X.toSchPseudofunctor
    let ρ := inducedEtaleRingedToposMorphism φ hY hX
    let F := CategoryTheory.Sheaf.modulePullback R S ρ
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
    letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal R S ρ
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
    let underS := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
    ρ.geometric.L.map
        (rationalSectionRepresentative.toSheafHom hY (fromY.obj P) rP) ≫
      CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (toY.obj (fromY.obj P)) =
    CartesianMonoidalCategory.lift
        (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A')
        (ρ.geometric.L.map k ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B') ≫
      CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B') ≫
      underS.map (Functor.Monoidal.μIso F A' B').hom ≫
        underS.map (F.map κ) := by
  let incl : ∀ {D E : Set (dmFiniteTypeProperStacks.points Y)}, D ⊆ E →
      (denseOpenSubterminal Y D ⟶ denseOpenSubterminal Y E) := fun hDE =>
    { app := fun V => TypeCat.ofHom fun z => ⟨⟨fun T g x => hDE (z.down.down T g x)⟩⟩
      naturality := fun _ _ _ => rfl }
  let inclR := incl (D := (tensorRepresentative hY A B r q).1.1) (E := r.1.1)
    (by rw [tensorRepresentative_denseOpen hY A B r q]; exact Set.inter_subset_left)
  let inclQ := incl (D := (tensorRepresentative hY A B r q).1.1) (E := q.1.1)
    (by rw [tensorRepresentative_denseOpen hY A B r q]; exact Set.inter_subset_right)
  let presheafSheaf := presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))
  let g := presheafSheaf.map inclR ≫
    rationalSectionRepresentative.toSheafHom hY
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj A) r
  let k := presheafSheaf.map inclQ ≫
    rationalSectionRepresentative.toSheafHom hY
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj B) q
  have hFactor := tensor_hrep_factor hY A B r q
  exact tensor_hrep_mapped
    (structureSheafCommRing Y.toSchPseudofunctor) (structureSheafCommRing X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism φ hY hX)
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj A))
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj B))
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj
        (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing Y.toSchPseudofunctor) A B)))
    ((((Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
        (structureSheafComparison Y).hom (structureSheafComparison Y).inv
        (structureSheafComparison Y).hom_inv_id A)).hom ⊗ₘ ((Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
        (structureSheafComparison Y).hom (structureSheafComparison Y).inv
        (structureSheafComparison Y).hom_inv_id B)).hom) ≫
      ((TauCeti.SheafOfModules.tensorProductIso (structureSheafCommRing Y.toSchPseudofunctor) A B) ≪≫
        (A.tensorUnderlyingIso B).symm).inv ≫
      ((Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
        (structureSheafComparison Y).hom (structureSheafComparison Y).inv
        (structureSheafComparison Y).hom_inv_id (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing Y.toSchPseudofunctor) A B))).inv)
    (presheafSheaf.obj (denseOpenSubterminal Y (tensorRepresentative hY A B r q).1.1))
    g k
    (rationalSectionRepresentative.toSheafHom hY
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj
        (TauCeti.SheafOfModules.tensorProduct (structureSheafCommRing Y.toSchPseudofunctor) A B))
      (tensorRepresentative hY A B r q))
    hFactor

end HodgeAtoms.Stack
