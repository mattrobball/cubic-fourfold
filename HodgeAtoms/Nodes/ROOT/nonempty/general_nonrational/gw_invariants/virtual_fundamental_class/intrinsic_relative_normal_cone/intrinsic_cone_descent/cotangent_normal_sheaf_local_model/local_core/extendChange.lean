module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.glueMark
import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_diff
import StacksFrontier.CategoryTheory.Sites.Localization.RelocalizeRepresentable

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack.CotangentLocal

variable {U V : Scheme.{0}} (h : V ⟶ U)

theorem overMap_three_tests {E T : Over V} (p : E ⟶ T)
    (W : Over U) (i j k : W ⟶ (Over.map h).obj E)
    (a : i ≫ (Over.map h).map p = j ≫ (Over.map h).map p)
    (b : j ≫ (Over.map h).map p = k ≫ (Over.map h).map p) :
    ∃ (Z : Over V) (e : W = (Over.map h).obj Z) (i' j' k' : Z ⟶ E),
      i = eqToHom e ≫ (Over.map h).map i' ∧ j = eqToHom e ≫ (Over.map h).map j' ∧
      k = eqToHom e ≫ (Over.map h).map k' ∧ i' ≫ p = j' ≫ p ∧ j' ≫ p = k' ≫ p := by
  have aa : i.left ≫ p.left = j.left ≫ p.left := congrArg Over.Hom.left a
  have bb : j.left ≫ p.left = k.left ≫ p.left := congrArg Over.Hom.left b
  let Z : Over V := Over.mk (i.left ≫ E.hom)
  have w : W.hom = (i.left ≫ E.hom) ≫ h := by
    rw [Category.assoc]
    exact (Over.w i).symm
  have e : W = (Over.map h).obj Z := congrArg Over.mk w
  have he : (eqToHom e).left = 𝟙 W.left := by
    rw [Over.eqToHom_left, eqToHom_refl]
  let i' : Z ⟶ E := Over.homMk i.left rfl
  let j' : Z ⟶ E := Over.homMk j.left (by
    change j.left ≫ E.hom = i.left ≫ E.hom
    rw [← p.w, ← Category.assoc, ← aa, Category.assoc])
  let k' : Z ⟶ E := Over.homMk k.left (by
    change k.left ≫ E.hom = i.left ≫ E.hom
    rw [← p.w, ← Category.assoc, ← bb, ← aa, Category.assoc])
  refine ⟨Z, e, i', j', k', ?_, ?_, ?_, Over.OverMorphism.ext aa, Over.OverMorphism.ext bb⟩
  all_goals
    apply Over.OverMorphism.ext
    rw [Over.comp_left, he, Category.id_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_extend_change {A' C' T : Over V} {A C : Over U}
    [GrpObj A'] [ModObj A' C'] [GrpObj A] [ModObj A C]
    [Smooth A.hom] [IsAffineHom A.hom] [IsAffineHom A'.hom]
    (x : QuotientStackObj A' C' T)
    (a : (Over.map h).obj A' ⟶ A) (c : (Over.map h).obj C' ⟶ C)
    (hm : ∀ {W : Over V} (v w : W ⟶ A'),
      (Over.map h).map (v * w) ≫ a = ((Over.map h).map v ≫ a) * ((Over.map h).map w ≫ a))
    (he : ∀ {W : Over V} (v : W ⟶ A') (u : W ⟶ C'),
      (Over.map h).map (v • u) ≫ c = ((Over.map h).map v ≫ a) • ((Over.map h).map u ≫ c)) :
    ∃ (y : QuotientStackObj A C ((Over.map h).obj T)) (u : (Over.map h).obj x.E ⟶ y.E),
      u ≫ y.π = (Over.map h).map x.π ∧ u ≫ y.eps = (Over.map h).map x.eps ≫ c ∧
      ∀ {W : Over V} (v : W ⟶ A') (e : W ⟶ x.E),
        (Over.map h).map (v • e) ≫ u = ((Over.map h).map v ≫ a) • ((Over.map h).map e ≫ u) := by
  let F := Over.map h
  let p := F.map x.π
  let b := F.map x.eps ≫ c
  have : Flat p.left := x.isTorsor.isFlat
  have : Surjective p.left := x.isTorsor.isSurjective
  have : IsAffineHom p.left := fppfTorsor_isAffineHom (G := A') x.π
  let D := torsorDiff (G := A') x.π (pullback.snd x.π x.π) (pullback.fst x.π x.π) pullback.condition
  have P := (IsPullback.of_hasPullback x.π x.π).map F
  let r {W : Over U} (i j : W ⟶ F.obj x.E) (e : i ≫ p = j ≫ p) :=
    P.lift i j e ≫ F.map D ≫ a
  have rn {W W' : Over U} (k : W' ⟶ W) (i j : W ⟶ F.obj x.E) (e e') :
      r (k ≫ i) (k ≫ j) e' = k ≫ r i j e := by
    have l : P.lift (k ≫ i) (k ≫ j) e' = k ≫ P.lift i j e := by
      apply P.hom_ext <;> simp only [IsPullback.lift_fst, IsPullback.lift_snd, Category.assoc]
    dsimp only [r]
    rw [l, Category.assoc]
  have rs {W : Over V} (i j : W ⟶ x.E) (e : i ≫ x.π = j ≫ x.π) (e') :
      r (F.map i) (F.map j) e' = F.map (torsorDiff (G := A') x.π j i e) ≫ a := by
    have l : P.lift (F.map i) (F.map j) e' = F.map (pullback.lift i j e) := by
      apply P.hom_ext <;> simp only [IsPullback.lift_fst, IsPullback.lift_snd, ← F.map_comp,
        pullback.lift_fst, pullback.lift_snd]
    have hd : pullback.lift i j e ≫ D = torsorDiff (G := A') x.π j i e := by
      dsimp only [D]
      rw [comp_torsorDiff]
      simp only [pullback.lift_snd, pullback.lift_fst]
    dsimp only [r]
    rw [l, ← Category.assoc, ← F.map_comp, hd]
  have hr {W : Over U} (i j : W ⟶ F.obj x.E) (e : i ≫ p = j ≫ p) :
      i ≫ b = r i j e • (j ≫ b) := by
    obtain ⟨Z, rfl, i, j, _, rfl, rfl, -, hij, -⟩ := overMap_three_tests h x.π W i j j e rfl
    simp only [eqToHom_refl, Category.id_comp]
    rw [rs i j hij]
    dsimp only [b, F]
    rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      ← he, ← IsModHom.map_smul, torsorDiff_smul]
  have hc {W : Over U} (i j k : W ⟶ F.obj x.E) (e f g) :
      r i j e * r j k f = r i k g := by
    obtain ⟨Z, rfl, i, j, k, rfl, rfl, rfl, hij, hjk⟩ := overMap_three_tests h x.π W i j k e f
    simp only [eqToHom_refl, Category.id_comp]
    rw [rs i j hij, rs j k hjk, rs i k (hij.trans hjk)]
    exact (hm _ _).symm.trans (congrArg (fun w => F.map w ≫ a) (torsorDiff_mul (G := A') x.π k j i hjk hij))
  obtain ⟨y,u,hp,hu,hw⟩ := quotientSlice_glue_mark p b (@r) (@hr) (@rn) (@hc)
  refine ⟨y,u,hp,hu,?_⟩
  intro W v e
  have eq : (v • e) ≫ x.π = e ≫ x.π := by
    rw [Hom.smul_def, Category.assoc, x.isTorsor.actOver, lift_snd_assoc]
  have ep : F.map (v • e) ≫ p = F.map e ≫ p := by
    dsimp only [p]
    rw [← F.map_comp, ← F.map_comp, eq]
  exact (hw _ _ ep).trans (congrArg (· • (F.map e ≫ u)) ((rs _ _ eq ep).trans
    (congrArg (fun w => F.map w ≫ a) (eq_torsorDiff (G := A') x.π e _ eq v rfl).symm)))

end HodgeAtoms.Stack.CotangentLocal
