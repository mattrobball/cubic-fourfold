module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Evaluating a marked map at a point commutes with a change of its representative,
the comparison of domains, and postcomposition into the ambient target. -/
theorem bigJFixed_nocut_value {n : ℕ} {B C : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) {T : Scheme.{0}}
    {A D E : B.toSchPseudofunctor.obj ⟨op T⟩} (f : A ⟶ D) (g : D ⟶ E)
    {U V : SchemePresheaf.{0}}
    (z : yoneda.obj T ⟶ (m.family A).space.left.obj) (z₂ : yoneda.obj T ⟶ V)
    (b : (m.family E).space.left.obj ⟶ U) (a : U ⟶ V)
    {K L H Y F : Scheme.{0}}
    (t : (m.family A).space.left.obj ⟶ yoneda.obj K)
    (t' : (m.family D).space.left.obj ⟶ yoneda.obj L)
    (v : V ⟶ yoneda.obj H)
    (i : F ⟶ Y) (r : K ⟶ Y) (r' : L ⟶ Y) (u : L ⟶ H) (h : H ⟶ F)
    (hz : z ≫ (m.familyMap (f ≫ g)).hom ≫ b ≫ a = z₂)
    (hf : (m.familyMap f).hom ≫ t' ≫ yoneda.map r' = t ≫ yoneda.map r)
    (hg : (m.familyMap g).hom ≫ b ≫ a ≫ v = t' ≫ yoneda.map u)
    (hv : u ≫ h ≫ i = r') :
    z ≫ t ≫ yoneda.map r = z₂ ≫ v ≫ yoneda.map h ≫ yoneda.map i := by
  have comp : (m.familyMap (f ≫ g)).hom = (m.familyMap f).hom ≫ (m.familyMap g).hom := by
    unfold CurveStackModel.familyMap
    rw [Functor.map_comp, familyHom_comp_left_hom]
  rw [comp] at hz
  rw [← hz, ← hf, ← hv]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% hg]
end HodgeAtoms.Stack
