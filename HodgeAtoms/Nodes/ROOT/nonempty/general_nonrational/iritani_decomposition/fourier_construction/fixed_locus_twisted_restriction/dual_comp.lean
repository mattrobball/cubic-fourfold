module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
public section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Dual comparisons commute with a monoidal isomorphism from a composite. -/
theorem bigJFixed_dual_comp_general {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed E]
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (θ : F ⋙ G ≅ H) [NatTrans.IsMonoidal θ.hom] (A : C) :
    G.map ((F.ihomComparison A).app (𝟙_ C) ≫
        (ihom (F.obj A)).map (Functor.OplaxMonoidal.η F)) ≫
      (G.ihomComparison (F.obj A)).app (𝟙_ D) ≫
        (ihom (G.obj (F.obj A))).map (Functor.OplaxMonoidal.η G) =
    θ.hom.app ((ihom A).obj (𝟙_ C)) ≫
      (H.ihomComparison A).app (𝟙_ C) ≫
      (ihom (H.obj A)).map (Functor.OplaxMonoidal.η H) ≫
      (MonoidalClosed.pre (θ.hom.app A)).app (𝟙_ E) := by
  have hη : θ.hom.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η H =
      Functor.OplaxMonoidal.η (F ⋙ G) := by
    rw [← Functor.Monoidal.εIso_inv, ← Functor.Monoidal.εIso_inv]
    apply (cancel_epi (Functor.Monoidal.εIso (F ⋙ G)).hom).mp
    rw [← Category.assoc, Functor.Monoidal.εIso_hom, NatTrans.IsMonoidal.unit,
      ← Functor.Monoidal.εIso_hom, ← Functor.Monoidal.εIso_hom, Iso.hom_inv_id, Iso.hom_inv_id]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev]
  conv_rhs =>
    rw [← Category.assoc _ _ ((MonoidalClosed.pre _).app _),
      whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
      MonoidalClosed.id_tensor_pre_app_comp_ev, MonoidalCategory.whisker_exchange_assoc,
      Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev]
  slice_rhs 1 2 => rw [← MonoidalCategory.tensorHom_def']
  slice_rhs 1 2 => rw [← NatTrans.IsMonoidal.tensor]
  slice_rhs 2 3 => rw [← θ.hom.naturality]
  simp only [Functor.id_obj, Category.assoc]
  rw [hη, Functor.LaxMonoidal.comp_μ,
    Functor.OplaxMonoidal.comp_η, Functor.comp_map]
  simp only [Category.assoc, Functor.comp_obj, Functor.map_comp]

/-- The canonical comparison with the dual of a derived pullback
respects a composite identified by a two-cell. -/
theorem bigJFixed_dual_comp {M N Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hN : IsDeligneMumford N) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom N M)
    (t : StackInGroupoids.Hom M Y) {u : StackInGroupoids.Hom N Y} (ε : Cell(N, Y; g.vcomp t, u))
    (A : D[Y]) :
    let e := dmEtaleDerivedTriangleComparison t g u ε hM hY hN
    (dmStackDerivedPullback g hM hN).map (dualPullback hY hM t A) ≫ dualPullback hM hN g _ =
      e.hom.app (complexDual A) ≫ dualPullback hY hN u A ≫ complexDualMap (e.hom.app A) := by
  intro e
  let : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  let : MonoidalClosed D[N] := derivedSheafMonoidalClosedData Ret[N]
  let : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  let : (dmStackDerivedPullback t hY hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t hY hM)
  let : (dmStackDerivedPullback g hM hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism g hM hN)
  let : (dmStackDerivedPullback u hY hN).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism u hY hN)
  have : NatTrans.IsMonoidal e.hom := dmEtaleDerivedTriangleComparison_isMonoidal t g u ε hM hY hN
  rw [dualPullback_eq, dualPullback_eq, dualPullback_eq, Category.assoc _ _ (complexDualMap _)]
  exact bigJFixed_dual_comp_general _ _ _ e A

end HodgeAtoms.Stack
