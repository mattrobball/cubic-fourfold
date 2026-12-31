module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.vertical_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

universe u

/-- The two first-marking stabilizations over a test scheme agree after a
target embedding. The comparison is unique over the contraction of curves. -/
theorem mixedForgetVertical_curveIso {S V W : Scheme.{u}} {q : V ⟶ S} {p : W ⟶ S}
    [IsSeparated p] {n : ℕ} (h : V ⟶ W) [Mono h] (hh : h ≫ p = q)
    (F : PrestableMap q (n+1)) (G : PrestableMap q n)
    (F' : PrestableMap p (n+1)) (G' : PrestableMap p n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase) (hs : G.IsStableMap)
    (hF' : GenusZero F'.curve.toBase) (hG' : GenusZero G'.curve.toBase) (hs' : G'.IsStableMap)
    (e : F'.curve.total ≅ F.curve.total)
    (eb : e.hom ≫ F.curve.toBase = F'.curve.toBase)
    (em : ∀ i, F'.curve.marking i ≫ e.hom = F.curve.marking i)
    (ev : e.hom ≫ F.map ≫ h = F'.map)
    (r : F.curve.total ⟶ G.curve.total) (r' : F'.curve.total ⟶ G'.curve.total)
    (b : r ≫ G.curve.toBase = F.curve.toBase) (b' : r' ≫ G'.curve.toBase = F'.curve.toBase)
    (v : r ≫ G.map = F.map) (v' : r' ≫ G'.map = F'.map)
    (m : ∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i)
    (m' : ∀ i : Fin n, F'.curve.marking i.succ ≫ r' = G'.curve.marking i)
    (a : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl _) r b
      (F.curve.marking 0 ≫ r) (by rw [Category.assoc, b, F.curve.marking_comp_toBase]))
    (a' : extraMarkFiberDescription (Nat.succ_pos n) F' G' (Iso.refl _) r' b'
      (F'.curve.marking 0 ≫ r') (by rw [Category.assoc, b', F'.curve.marking_comp_toBase])) :
    ∃! i : G' ≅ G.postcomp h hh, r' ≫ i.hom.curve.hom = e.hom ≫ r := by
  have c := isForgottenMarkFiberContraction_of_extraMarkFiberDescription F G hF hG hs r b _ _ a
  have c' := isForgottenMarkFiberContraction_of_extraMarkFiberDescription F' G' hF' hG' hs' r' b' _ _ a'
  have d := isForgottenMarkFiberContraction_postcomp_mono 0 c h hh
  have be : (e.hom ≫ r) ≫ G.curve.toBase = F'.curve.toBase := by
    rw [Category.assoc, b, eb]
  have ei : IsIso e.hom := inferInstance
  have de := @isForgottenMarkFiberContraction_precomp_iso W S p (n+1) n F'
    (F.postcomp h hh) (G.postcomp h hh) 0 e.hom ei eb em ev r b d be
  refine @existsUnique_iso_of_isForgottenMarkFiberContraction S W p (n+1) n _ F' hF' 0
    G' (G.postcomp h hh) hG' hG r' b' (e.hom ≫ r) be c' de v' ?_
    (fun i => F'.curve.marking i.succ) m' ?_
  · change (e.hom ≫ r) ≫ G.map ≫ h = F'.map
    rw [Category.assoc, ← Category.assoc r, v, ev]
  · intro i
    change F'.curve.marking i.succ ≫ e.hom ≫ r = G.curve.marking i
    rw [← Category.assoc, em, m]

end HodgeAtoms.Stack
