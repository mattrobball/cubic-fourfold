module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.chart_cell_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projectiveLine_translation_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.projection_cell_artin_constant
public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

open TauCeti.AlgebraicGeometry.Spaces

theorem projectiveLine_translation_test
    {K : Type} [Field K] [IsAlgClosed K] {D : Scheme.{0}} (d : D ⟶ Spec (.of K))
    {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B)
    (a b : St (schemeStack (Spec (.of K))) ⟶ St B)
    (c : (schemeStackMap d ≫ a : St (schemeStack D) ⟶ St B) ≅ schemeStackMap d ≫ b)
    (j : projectiveLine K ⟶ D) (r : Spec (.of K) ⟶ Spec (.of K))
      (hj : j ≫ d = (projectiveLine K ↘ Spec (.of K)) ≫ r)
    (R : SpaceRep a b) (z : yoneda.obj D ⟶ R.space)
    (ev : ∀ {T : Scheme.{0}} (t : T ⟶ D),
      yonedaEquiv (yoneda.map t ≫ z) = R.pointOf (b := op T)
        (((TauCeti.Stack.twoFiberProduct.lift a b (schemeStackMap d) (schemeStackMap d) c).app
          ⟨op T⟩).toFunctor.obj (schemePt t)))
    (Y : Scheme.{0}) (l : Spec (.of K) ⟶ Y) [IsClosedImmersion l] (hn : IsNilpotent l.ker)
    (x : Y ⟶ projectiveLine K)
    (hx : l ≫ x = projectiveLine.polynomialPoint K (RingHom.id K) 1 0) :
    yoneda.map x ≫ yoneda.map j ≫ z =
      yoneda.map x ≫ yoneda.map (projectiveLine K ↘ Spec (.of K)) ≫
        yoneda.map (projectiveLine.polynomialPoint K (RingHom.id K) 1 0) ≫ yoneda.map j ≫ z := by
  obtain ⟨X₀, X, f, hf, i, hi, hs, hnil, t, u, v, g, g', hif, hu, hv, hg, hg', hi', hu', hvg, hvg'⟩ :=
    projectiveLine_translation_family Y l hn x hx
  let p := projectiveLine K ↘ Spec (.of K)
  let q := f ≫ x ≫ p ≫ r
  have hq (k : X ⟶ projectiveLine K) (h : k ≫ p = f ≫ x ≫ p) : (k ≫ j) ≫ d = q := by
    dsimp only [q, p] at *
    rw [Category.assoc, hj, ← Category.assoc, h, Category.assoc, Category.assoc]
  obtain ⟨Z, hZ, w, hw⟩ := chart_cell_ratio d hB a b c R z ev (g ≫ j) (g' ≫ j) q
    (hq g hg) (hq g' hg')
  have hu0 : u ≫ g ≫ j = u ≫ g' ≫ j := by rw [← Category.assoc, hu', Category.assoc]
  have h0 : yoneda.map i ≫ w = yoneda.map t ≫ yoneda.map (l ≫ u) ≫ w := by
    rw [← Functor.map_comp_assoc]
    symm
    have hbase : (t ≫ l ≫ u) ≫ q = i ≫ q := by
      dsimp only [q]
      rw [Category.assoc, Category.assoc, ← Category.assoc u f, hu, Category.id_comp,
        ← Category.assoc i f, hif, Category.assoc]
    apply (hw (t ≫ l ≫ u) i hbase (by simp only [Category.assoc, hu0])).mpr
    rw [← Category.assoc i g, hi', Category.assoc]
  have hh := projection_cell_artin_constant f i hnil hZ w t (yoneda.map (l ≫ u) ≫ w) h0 u v hu hv
  have eq := (hw u v (by dsimp only [q]; rw [← Category.assoc u f, ← Category.assoc v f, hu, hv]) hu0).mp hh
  rw [← Category.assoc v g, ← Category.assoc v g', hvg, hvg'] at eq
  simpa only [Functor.map_comp, Category.assoc] using eq

end HodgeAtoms.Stack
