module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_factor
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.pushout_legs
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

theorem markedBranchChartFactor {S Z U V : Scheme.{0}} {n m k : ℕ}
    {A L : MarkedCurveFamily S n} {R : MarkedCurveFamily S m} {B : MarkedCurveFamily S k}
    (j : Fin n) (u : U ⟶ S) (v : V ⟶ S) (g : U ⟶ V) (hg : g ≫ v = u)
    (P : PointedPrestableFamily U n)
    (c : pullback A.space.hom.hom (yoneda.map u) ≅ yoneda.obj P.total) (hc : IsCurveChart A u P c)
    (l : L.space.left.obj ⟶ B.space.left.obj) (r : R.space.left.obj ⟶ B.space.left.obj)
    {X Y D Q : Scheme.{0}} {a : X ⟶ Q} {b : Y ⟶ Q} {s : D ⟶ X} {t : D ⟶ Y}
    [AlgebraicGeometry.IsClosedImmersion s] [AlgebraicGeometry.IsClosedImmersion t]
    (hp : IsPushout s t a b)
    (d : pullback B.space.hom.hom (yoneda.map v) ≅ yoneda.obj Q)
    (dx : yoneda.obj X ⟶ L.space.left.obj) (dy : yoneda.obj Y ⟶ R.space.left.obj)
    (hl : yoneda.map a ≫ d.inv ≫ pullback.fst _ _ = dx ≫ l)
    (hr : yoneda.map b ≫ d.inv ≫ pullback.fst _ _ = dy ≫ r)
    (f : A.space.left.obj ⟶ B.space.left.obj) (hf : f ≫ B.space.hom.hom = A.space.hom.hom)
    (i : Z ⟶ S) (hi : Surjective i)
    (avoid : ∀ (W : Scheme.{0}) (w : W ⟶ Z) (x : yoneda.obj W ⟶ A.space.left.obj)
      (y : yoneda.obj W ⟶ R.space.left.obj), x ≫ A.space.hom.hom = yoneda.map w ≫ yoneda.map i →
      x ≫ f = y ≫ r → x = x ≫ A.space.hom.hom ≫ (A.marking j).hom) :
    ∃ p : pullback A.space.hom.hom (yoneda.map u) ⟶ L.space.left.obj,
      p ≫ l = pullback.fst _ _ ≫ f := by
  let α := c.inv ≫ pullback.fst _ _
  have hα : α ≫ A.space.hom.hom = yoneda.map P.toBase ≫ yoneda.map u := by
    dsimp [α]
    rw [Category.assoc, pullback.condition, ← hc.toBase, Category.assoc, Iso.inv_hom_id_assoc]
  have he : (α ≫ f) ≫ B.space.hom.hom = yoneda.map (P.toBase ≫ g) ≫ yoneda.map v := by
    rw [Category.assoc, hf, hα, ← yoneda.map_comp, ← yoneda.map_comp, Category.assoc, hg]
  let F := yoneda.preimage (pullback.lift _ _ he ≫ d.hom)
  have hF : yoneda.map F ≫ d.inv ≫ pullback.fst _ _ = α ≫ f := by
    dsimp [F]
    rw [yoneda.map_preimage, Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst]
  have off (W : Scheme.{0}) (x : W ⟶ P.total) (y : W ⟶ Y) (w : W ⟶ Z)
      (hw : (x ≫ P.toBase) ≫ u = w ≫ i) (hxy : x ≫ F = y ≫ b) :
      x = (x ≫ P.toBase) ≫ P.marking j := by
    have h := avoid W w (yoneda.map x ≫ α) (yoneda.map y ≫ dy)
      (by rw [Category.assoc, hα, ← yoneda.map_comp, ← yoneda.map_comp, ← yoneda.map_comp, ← Category.assoc, hw])
      (by rw [Category.assoc, ← hF, ← Category.assoc, ← yoneda.map_comp, hxy,
            yoneda.map_comp, Category.assoc, hr, Category.assoc])
    apply yoneda.map_injective
    apply (cancel_mono c.inv).mp
    apply pullback.hom_ext
    · rw [Category.assoc, yoneda.map_comp, Category.assoc, Category.assoc, hc.marking]
      refine h.trans ?_
      rw [Category.assoc, ← Category.assoc α, hα, yoneda.map_comp, Category.assoc, Category.assoc]
    · simp only [Category.assoc, ← hc.toBase, Iso.inv_hom_id_assoc, ← yoneda.map_comp,
        P.marking_comp_toBase, Category.comp_id]
  obtain ⟨ha, hb⟩ := isClosedImmersion_of_isPushout_legs hp
  obtain ⟨O, hd, ho⟩ := qrrMarkingDense P j
  obtain ⟨m, hm⟩ := qrrGluedFactor hp F O hd (by
    rintro x hx ⟨y, hy⟩
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := F) (g := b) x y hy.symm
    let σ := pullback.fst F b ≫ P.toBase ≫ u
    let π := pullback.fst σ i
    obtain ⟨z', hz'⟩ := (show Surjective π from inferInstance).surj z
    have ho' := off _ (π ≫ pullback.fst F b) (π ≫ pullback.snd F b) (pullback.snd σ i)
      (by simp only [Category.assoc]; exact pullback.condition)
      (by rw [Category.assoc, pullback.condition, Category.assoc])
    apply ho x hx
    refine ⟨((π ≫ pullback.fst F b) ≫ P.toBase) z', ?_⟩
    rw [← Scheme.Hom.comp_apply, ← ho', Scheme.Hom.comp_apply, hz', hz])
  refine ⟨c.hom ≫ yoneda.map m ≫ dx, ?_⟩
  rw [Category.assoc, Category.assoc, ← hl, ← Category.assoc (yoneda.map m), ← yoneda.map_comp,
    hm, hF]
  simp only [α, Category.assoc, Iso.hom_inv_id_assoc]

end HodgeAtoms
