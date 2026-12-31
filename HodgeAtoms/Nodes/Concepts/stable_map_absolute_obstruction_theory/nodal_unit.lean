module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h4_unit_single
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.derived_unit
import StacksFrontier.CategoryTheory.Monoidal.InternalHomUnitHomothety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public section

open CategoryTheory.MonoidalCategory
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "ℂₛ" => Spec (CommRingCat.of ℂ)

private theorem isIso_unit_of_tensorUnit_iso {A B : Type*} [Category* A] [Category* B]
    [MonoidalCategory A] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R)
    (e : 𝟙_ A ≅ R.obj (L.obj (𝟙_ A))) : IsIso (adj.unit.app (𝟙_ A)) := by
  let a := adj.unit.app (𝟙_ A) ≫ e.inv
  let b := e.hom ≫ (L ⋙ R).map e.hom ≫ R.map (adj.counit.app (L.obj (𝟙_ A))) ≫ e.inv
  have hab : a ≫ b = 𝟙 _ := by
    dsimp only [a, b]
    rw [Category.assoc, e.inv_hom_id_assoc, ← adj.unit.naturality_assoc,
      adj.right_triangle_components_assoc, Functor.id_map, e.hom_inv_id]
    rfl
  have : IsIso a := ⟨b, hab, (Stacks.CategoryTheory.MonoidalCategory.comp_comm_tensorUnit b a).trans hab⟩
  exact IsIso.of_isIso_comp_right _ e.inv

/-- For a genus-zero family with nodal charts the derived adjunction unit
is invertible on any shift of a finite locally free coefficient. -/
theorem isIso_nodalUnit_single {C M : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hc : hasAffineNodalSchemeCharts π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (V : Mod[M.X]) (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ring[M.X])) V)
    (n : ℤ) :
    let adj := (derivedPullbackDirectImageAdjunction (Ring[M.X]) (Ring[C.X])
      (inducedEtaleRingedToposMorphism π.left hM hC)).derivedAdj
    IsIso (adj.unit.app ((DerivedCategory.singleFunctor (Mod[M.X]) n).obj V)) := by
  intro adj
  apply contractionUnit_single_isIso π.left hC hM V hV n
  let φ := inducedEtaleRingedToposMorphism π.left hM hC
  let L := ringedToposTotalLeftPullback (Ring[M.X]) (Ring[C.X]) φ
  let R := unboundedTotalDirectImage φ
  let : L.Braided := pullback_symmetric_monoidal (Ring[M.X]) (Ring[C.X]) φ
  obtain ⟨e⟩ := derivedUnitIsoOfNodal π hC hM hc hFibre
  apply (NatTrans.isIso_app_iff_of_iso adj.unit (etaleDerivedTensorUnitIso M.X)).mp
  apply isIso_unit_of_tensorUnit_iso adj
  exact etaleDerivedTensorUnitIso M.X ≪≫ e ≪≫
    R.mapIso ((etaleDerivedTensorUnitIso C.X).symm ≪≫ Functor.Monoidal.εIso L)

end HodgeAtoms.Stack
