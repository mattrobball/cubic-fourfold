module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.extra_mark_step.pointed_curves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.pullback_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The forgotten-mark fibre contraction condition for two prestable maps only depends on their
maps to the target up to equality. -/
theorem isForgottenMarkFiberContraction_congr_map {V S : Scheme.{u}} {q : V ⟶ S} {n m : ℕ}
    {C : PointedPrestableFamily S n} {C' : PointedPrestableFamily S m}
    {f f' : C.total ⟶ V} {g g' : C'.total ⟶ V} {w : f ≫ q = C.toBase} {w' : f' ≫ q = C.toBase}
    {v : g ≫ q = C'.toBase} {v' : g' ≫ q = C'.toBase} (x : Fin n) (hf : f = f') (hg : g = g')
    {ρ : C.total ⟶ C'.total} {hρ : ρ ≫ C'.toBase = C.toBase}
    (h : IsForgottenMarkFiberContraction (⟨C, f, w⟩ : PrestableMap q n)
      (⟨C', g, v⟩ : PrestableMap q m) x ρ hρ) :
    IsForgottenMarkFiberContraction (⟨C, f', w'⟩ : PrestableMap q n)
      (⟨C', g', v'⟩ : PrestableMap q m) x ρ hρ := by
  subst hf hg
  exact h

/-- A last-mark contraction of stable genus-zero curves can be base changed: there are pulled-back
families with cartesian maps to the original ones, and a last-mark contraction between them lying
over the original one. -/
theorem exists_pullback_lastMark_contraction {B T : Scheme.{u}} {r : ℕ}
    (D : PointedPrestableFamily B (r + 1)) (G : PointedPrestableFamily B r)
    (c : D.total ⟶ G.total) (hc : c ≫ G.toBase = D.toBase)
    (hfib : IsForgottenMarkFiberContraction
      (⟨D, D.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 B) (r + 1))
      (⟨G, G.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 B) r) (Fin.last r) c hc)
    (hm : ∀ i : Fin r, D.marking i.castSucc ≫ c = G.marking i)
    (hD : GenusZero D.toBase)
    (hDs : (⟨D, D.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 B) (r + 1)).IsStableMap)
    (hG : GenusZero G.toBase) (a : T ⟶ B) :
    ∃ (Da : PointedPrestableFamily T (r + 1)) (Ga : PointedPrestableFamily T r)
      (pD : Da.total ⟶ D.total) (pG : Ga.total ⟶ G.total) (ca : Da.total ⟶ Ga.total)
      (hca : ca ≫ Ga.toBase = Da.toBase),
      IsPullback pD Da.toBase D.toBase a ∧ (∀ i, Da.marking i ≫ pD = a ≫ D.marking i) ∧
      IsPullback pG Ga.toBase G.toBase a ∧ (∀ i, Ga.marking i ≫ pG = a ≫ G.marking i) ∧
      ca ≫ pG = pD ≫ c ∧
      GenusZero Da.toBase ∧
      (⟨Da, Da.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1)).IsStableMap ∧
      GenusZero Ga.toBase ∧
      IsForgottenMarkFiberContraction
        (⟨Da, Da.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
        (⟨Ga, Ga.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r) (Fin.last r) ca hca ∧
      (∀ i : Fin r, Da.marking i.castSucc ≫ ca = Ga.marking i) := by
  let ca : pullback D.toBase a ⟶ pullback G.toBase a :=
    pullback.map D.toBase a G.toBase a c (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hc]) (by simp)
  have hca : ca ≫ pullback.snd G.toBase a = pullback.snd D.toBase a :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hcp : ca ≫ pullback.fst G.toBase a = pullback.fst D.toBase a ≫ c := pullback.lift_fst _ _ _
  have hlast : (D.marking (Fin.last r) ≫ c) ≫ G.toBase = 𝟙 B := by
    rw [Category.assoc, hc, D.marking_comp_toBase]
  have : IsIso (pullback.snd (𝟙 B) a) := pullback_snd_iso_of_left_iso (𝟙 B) a
  let DM : PrestableMap (𝟙 B) (r + 1) := ⟨D, D.toBase, Category.comp_id _⟩
  let GM : PrestableMap (𝟙 B) r := ⟨G, G.toBase, Category.comp_id _⟩
  let D₁ := (DM.pullback a).postcomp (r := 𝟙 T) (pullback.snd (𝟙 B) a) (Category.comp_id _)
  let G₁ := (GM.pullback a).postcomp (r := 𝟙 T) (pullback.snd (𝟙 B) a) (Category.comp_id _)
  have h₁ : IsForgottenMarkFiberContraction D₁ G₁ (Fin.last r) ca hca :=
    isForgottenMarkFiberContraction_pullback_postcomp (F := DM) (G := GM)
      (Fin.last r) (ρ := c) (hρ := hc) hfib a (r := 𝟙 T)
      (pullback.snd (𝟙 B) a) (Category.comp_id _) (hρg := hca)
  have hca' : (ca ≫ 𝟙 (pullback G.toBase a)) ≫ pullback.snd G.toBase a =
      pullback.snd D.toBase a := by
    rw [Category.comp_id]
    exact hca
  have h₄ : IsForgottenMarkFiberContraction
      (⟨D.pullback a, (D.pullback a).toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) (r + 1))
      (⟨G.pullback a, (G.pullback a).toBase, Category.comp_id _⟩ : PrestableMap (𝟙 T) r)
      (Fin.last r) ca hca :=
    isForgottenMarkFiberContraction_congr_map (C := D.pullback a) (C' := G.pullback a)
      (f := D₁.map) (g := G₁.map) (w := D₁.w) (v := G₁.w) (Fin.last r)
      ((pullback.lift_snd _ _ _).trans (D.pullback_toBase a).symm)
      ((pullback.lift_snd _ _ _).trans (G.pullback_toBase a).symm) h₁
  refine ⟨D.pullback a, G.pullback a, pullback.fst D.toBase a, pullback.fst G.toBase a, ca, hca,
    IsPullback.of_hasPullback D.toBase a, fun i => D.pullback_marking_fst a i,
    IsPullback.of_hasPullback G.toBase a, fun i => G.pullback_marking_fst a i, hcp,
    GenusZero.of_isPullback (IsPullback.of_hasPullback D.toBase a) hD,
    isStableMap_curve_pullback D hDs a,
    GenusZero.of_isPullback (IsPullback.of_hasPullback G.toBase a) hG, h₄, fun i => ?_⟩
  exact (pullbackMarking_comp_pullbackMap D G a hc hlast rfl hm).2 i

end HodgeAtoms.Stack
