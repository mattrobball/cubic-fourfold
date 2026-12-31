module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_chart_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.marked_unique_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.prestable_expansion_overlap
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open MarkedCurveSections

/-- The comparison on a common scheme refinement induces the unique
arrow required for descent over the original curve presheaf. -/
@[blueprint "HodgeAtoms.Stack.expansion_overlap_family"]
theorem expansion_overlap_family {S S' T : Scheme.{u}} {n : ℕ}
    (Q : PointedPrestableFamily S n) (δ : S ⟶ Q.total) (hδ : δ ≫ Q.toBase = 𝟙 S)
    (F : PrestableMap Q.toBase (n + 1)) (hF : GenusZero F.curve.toBase)
    (sF : F.IsStableMap) (h0 : F.curve.marking 0 ≫ F.map = δ)
    (hs : ∀ j : Fin n, F.curve.marking j.succ ≫ F.map = Q.marking j)
    (hc : IsForgottenMarkFiberContraction F
      (⟨Q, 𝟙 _, Category.id_comp _⟩ : PrestableMap Q.toBase n) 0 F.map F.w)
    (Q' : PointedPrestableFamily S' n) (δ' : S' ⟶ Q'.total) (hδ' : δ' ≫ Q'.toBase = 𝟙 S')
    (F' : PrestableMap Q'.toBase (n + 1)) (hF' : GenusZero F'.curve.toBase)
    (sF' : F'.IsStableMap) (h0' : F'.curve.marking 0 ≫ F'.map = δ')
    (hs' : ∀ j : Fin n, F'.curve.marking j.succ ≫ F'.map = Q'.marking j)
    (hc' : IsForgottenMarkFiberContraction F'
      (⟨Q', 𝟙 _, Category.id_comp _⟩ : PrestableMap Q'.toBase n) 0 F'.map F'.w)
    (g : T ⟶ S) (g' : T ⟶ S') (R : PointedPrestableFamily T n) (hR : GenusZero R.toBase)
    (b : pullback Q.toBase g ≅ R.total)
    (hb : b.hom ≫ R.toBase = pullback.snd Q.toBase g)
    (hm : ∀ j, (Q.pullback g).marking j ≫ b.hom = R.marking j)
    (b' : pullback Q'.toBase g' ≅ R.total)
    (hb' : b'.hom ≫ R.toBase = pullback.snd Q'.toBase g')
    (hm' : ∀ j, (Q'.pullback g').marking j ≫ b'.hom = R.marking j)
    (hd : pullback.lift (g ≫ δ) (𝟙 T)
        (by rw [Category.assoc, hδ, Category.comp_id, Category.id_comp]) ≫ b.hom =
      pullback.lift (g' ≫ δ') (𝟙 T)
        (by rw [Category.assoc, hδ', Category.comp_id, Category.id_comp]) ≫ b'.hom) 
    {B W : Scheme.{u}ᵒᵖ ⥤ Type u}
    (p : yoneda.obj R.total ⟶ W) (w : W ⟶ B) (t : yoneda.obj T ⟶ B)
    (hp : IsPullback p (yoneda.map R.toBase) w t)
    {X Y : Family (n + 1) T}
    (a : familyOf X ≅ MarkedCurveFamily.ofPointed (F.curve.pullback g))
    (a' : familyOf Y ≅ MarkedCurveFamily.ofPointed (F'.curve.pullback g'))
    (r : (familyOf X).space.left.obj ⟶ W)
    (r' : (familyOf Y).space.left.obj ⟶ W)
    (hr : a.hom.1.left.hom ≫ yoneda.map ((F.pullback g).map ≫ b.hom) ≫ p = r)
    (hr' : a'.hom.1.left.hom ≫ yoneda.map ((F'.pullback g').map ≫ b'.hom) ≫ p = r') :
    ∃! m : X ⟶ Y, (familyHom m).left.hom ≫ r' = r := by
  have e := prestableExpansion_overlap Q δ hδ F hF sF h0 hs hc Q' δ' hδ' F' hF' sF'
    h0' hs' hc' g g' R hR b hb hm b' hb' hm' hd
  have f := forgettingMarkedUnique_over (F.curve.pullback g) (F'.curve.pullback g')
    R.toBase ((F.pullback g).map ≫ b.hom)
    (by erw [Category.assoc, hb]; exact (F.pullback g).w)
    ((F'.pullback g').map ≫ b'.hom)
    (by erw [Category.assoc, hb']; exact (F'.pullback g').w) e p w t hp
  rw [← hr, ← hr']
  exact forgettingChartFamilyHom a a' _ _ f

end HodgeAtoms.Stack
