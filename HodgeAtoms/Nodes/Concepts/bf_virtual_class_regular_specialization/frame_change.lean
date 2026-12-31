module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack_hom_t.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_lift_data.api
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack

theorem frameUnitPasting {B : Type*} [Bicategory B] {X Y Z T : B}
    (a : X ⟶ Y) (b : Y ⟶ T) (f : X ⟶ Z) (p : Z ⟶ T) (q : a ≫ b ≅ f ≫ p) :
    whiskerRightIso q (𝟙 T) ≪≫ α_ f p (𝟙 T) ≪≫
      whiskerLeftIso f ((λ_ p) ≪≫ (ρ_ p).symm).symm ≪≫ (α_ f (𝟙 Z) p).symm =
    (α_ a b (𝟙 T)) ≪≫ whiskerLeftIso a (ρ_ b) ≪≫ q ≪≫ whiskerRightIso (ρ_ f).symm p := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_hom, whiskerLeftIso_hom]
  bicategory

theorem coneSchemeMapComp_eq {U V T : Scheme.{0}} (f : U ⟶ V) (g : V ⟶ T) :
      coneSchemeMapComp f g = eqToIso (C := (schemeStack U).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) (schemeStackMap_comp_eq f g) := by
    apply Iso.ext
    ext A x
    rfl

theorem frameChangePasting {B : Type*} [Bicategory B] {X Y Z T U V : B}
    (a : X ⟶ Y) (b : Y ⟶ T) (f : X ⟶ Z) (p : Z ⟶ T)
    (i : U ⟶ V) (t : V ⟶ T) (s : U ⟶ Z) (r : Y ⟶ V) (h : X ⟶ U)
    (u : b ≅ r ≫ t) (v : f ≅ h ≫ s) (w : a ≫ r ≅ h ≫ i) (z : i ≫ t ≅ s ≫ p)
    (w' : a ≫ r ≅ h ≫ i) (e : a ≅ a) (e' : i ≅ i)
    (hw : w = w') (he : e = Iso.refl a) (he' : e' = Iso.refl i) :
    α_ a b (𝟙 T) ≪≫ whiskerLeftIso a (ρ_ b) ≪≫
      (whiskerRightIso e b ≪≫ whiskerLeftIso a u ≪≫ (α_ a r t).symm ≪≫
       whiskerRightIso w t ≪≫ α_ h i t ≪≫ whiskerLeftIso h z ≪≫ (α_ h s p).symm ≪≫
       whiskerRightIso v.symm p) ≪≫ whiskerRightIso (ρ_ f).symm p =
    α_ a b (𝟙 T) ≪≫ whiskerLeftIso a ((ρ_ b) ≪≫ u) ≪≫ (α_ a r t).symm ≪≫
      whiskerRightIso w' t ≪≫ α_ h i t ≪≫
      whiskerLeftIso h (whiskerRightIso e' t ≪≫ z) ≪≫ (α_ h s p).symm ≪≫
      whiskerRightIso ((ρ_ f) ≪≫ v).symm p := by
  subst w' e e'
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp, comp_whiskerRight,
    whiskerLeft_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
theorem NormalSheafChartChange.frameSquare {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {C W : RelativeConeEmbeddingChart p}
    (q : NormalSheafChartChange p coneSchemeMapComp C W) :
    ∃ sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      ((λ_ p) ≪≫ (ρ_ p).symm) W C, sq.h = q.ambient.chartMap ∧
      sq.r = q.ambient.ambientMap ∧ HEq sq.c₁ ( (ρ_ (show (schemeStack C.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor from C.toSource)) ≪≫ q.sourceCell) := by
  refine ⟨⟨q.ambient.chartMap, q.ambient.ambientMap, q.ambient.commutingSquare,
    (ρ_ (show (schemeStack C.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor from C.toSource)) ≪≫ q.sourceCell, (ρ_ (show (schemeStack C.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor from C.toTarget)) ≪≫ q.ambient.overTarget.symm, ?_⟩, rfl, rfl, HEq.rfl⟩
  rw [chartPastingIsoA_def, chartPastingIsoComm_def]
  dsimp only
  rw [frameUnitPasting, q.coherent]
  refine frameChangePasting (B := SchPseudofunctor.{0}) (schemeStackMap C.i) C.toTarget C.toSource p (schemeStackMap W.i)
    W.toTarget W.toSource (schemeStackMap q.ambient.ambientMap) (schemeStackMap q.ambient.chartMap)
    q.ambient.overTarget.symm q.sourceCell _ W.overTarget _ _ _ ?_ rfl rfl
  apply Iso.ext
  ext A x
  rfl

end HodgeAtoms.Stack
