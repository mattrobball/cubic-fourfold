module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_retract_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- A section comparison that commutes with the specified evaluations
induces a single dual comparison for all those evaluations. -/
theorem bigJFixed_pull_value_iso {W Q : StackInGroupoids.{0}} (hW : IsDeligneMumford W)
    (hQ : IsDeligneMumford Q) (g : StackInGroupoids.Hom Q W) {X : D[W]} {Z : D[Q]}
    (e : (dmStackDerivedPullback g hW hQ).obj X ≅ Z)
    (h : IsIso (dualPullback hW hQ g X)) :
    let L := dmStackDerivedPullback g hW hQ
    ∃ i : L.obj (complexDual X) ≅ complexDual Z,
      i.hom = dualPullback hW hQ g X ≫ complexDualMap e.inv ∧
      ∀ {A : D[W]} {B : D[Q]} (v : X ⟶ A) (w : Z ⟶ B) (a : L.obj A ≅ B),
        L.map v ≫ a.hom = e.hom ≫ w →
        L.map (complexDualMap v) ≫ i.hom =
          dualPullback hW hQ g A ≫ complexDualMap a.inv ≫ complexDualMap w := by
  intro L
  have := bigJFixed_dual_map_isIso e.inv inferInstance
  refine ⟨asIso (dualPullback hW hQ g X ≫ complexDualMap e.inv),rfl,?_⟩
  intro A B v w a hv
  have h' : e.inv ≫ L.map v = w ≫ a.inv := by
    apply (cancel_mono a.hom).mp
    rw [Category.assoc,hv,e.inv_hom_id_assoc,Category.assoc,a.inv_hom_id,Category.comp_id]
  rw [asIso_hom,← Category.assoc,dualPullback_naturality,Category.assoc,← complexDualMap_comp,
    h',complexDualMap_comp]
end HodgeAtoms.Stack
