module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.output_fixed

import Mathlib.Analysis.Complex.Polynomial.Basic

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- One torsion label detects motion on every invariant integral branch
with the specified nonfixed image, already on a split first-order test
at any fixed point of that branch. -/
theorem bigJFixed_moving_tangent (Y : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
    {n : ℕ} (ξ : MarkedMapObject Y.hom (𝟙 S) n) (hs : ξ.of.obj.IsStableMap)
    (Q : Over S) [IsIntegral Q.left] [UniversallyOpen Q.hom]
    [LocallyOfFiniteType Q.hom] [IsSeparated Q.hom]
    (j : Q.left ⟶ ξ.of.obj.curve.total) [Mono j] (hj : j ≫ ξ.of.obj.curve.toBase = Q.hom)
    (f : Q ⟶ Y) (hf : j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left)
    (hm : f ∉ (fixedPointFunctor (T).X Y).obj (op Q)) :
    let A := TargetPresheafAction.ofModObj T Y
    ∃ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g ∧
    ∀ φ : ξ.of.obj.curve ≅ ξ.of.obj.curve,
      φ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom →
    ∀ e : Q.left ⟶ Q.left, e ≫ j = j ≫ φ.hom.hom →
    ∀ s : S ⟶ Q.left, s ≫ Q.hom = 𝟙 _ → s ≫ e = s →
    ∃ N : ModuleCat.{0} ℂ,
      letI : Module (MulOpposite ℂ) N := Module.compHom N (RingEquiv.toOpposite ℂ).symm.toRingHom
      letI : IsCentralScalar ℂ N := ⟨fun _ _ => rfl⟩
      ∃ v : Spec (.of (TrivSqZeroExt ℂ N)) ⟶ Q.left,
        v ≫ Q.hom = Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom ℂ N)) ∧
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ N).toRingHom) ≫ v = s ∧
        v ≫ e ≠ v := by
  intro A
  let π : Q ⟶ Over.mk (𝟙 S) := Over.homMk Q.hom (Category.comp_id _)
  have h : ¬ ∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g → (π ≫ g) • f = f :=
    fun h => hm (bigJFixed_torsion_test Q Y π f h)
  push Not at h
  obtain ⟨g,hg,move⟩ := h
  refine ⟨g,hg,?_⟩
  intro φ lift e he s hq se
  obtain ⟨m,hn,per⟩ := bigJFixed_torsion_lift ξ hs A g hg φ lift
  have pe : End.of e ^ m = 1 := by
    have aux (k : ℕ) : (End.of e ^ k).asHom ≫ j =
        j ≫ (End.of φ.hom.hom ^ k).asHom := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ,pow_succ]
        change (e ≫ (End.of e ^ k).asHom) ≫ j = j ≫ φ.hom.hom ≫ (End.of φ.hom.hom ^ k).asHom
        rw [Category.assoc,ih,← Category.assoc,he,Category.assoc]
    apply End.ext
    apply (cancel_mono j).mp
    rw [aux,per]
    exact (Category.comp_id j).trans (Category.id_comp j).symm
  let z := s (IsLocalRing.closedPoint ℂ)
  have : IsLocallyNoetherian Q.left := LocallyOfFiniteType.isLocallyNoetherian Q.hom
  obtain ⟨a,_⟩ := Spec.map_surjective (Q.left.fromSpecStalk z ≫ Q.hom)
  have unit : IsUnit (m : Q.left.presheaf.stalk z) := by
    simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (m : ℂ) ≠ 0)).map a.hom
  have hb : e ≫ Q.hom = Q.hom := by
    rw [← hj,← Category.assoc,he,Category.assoc,φ.hom.hom_comp_toBase]
  by_contra bad
  have fix : e = 𝟙 _ := by
    have a := bigJFixed_marked_component Q.hom s hq e hb se m pe unit
      (fun N v hv hz => Classical.byContradiction fun ne => bad ⟨N,v,hv,hz,ne⟩)
      (𝟙 Q.left) ⟨_,rfl⟩
    exact (Category.id_comp e).symm.trans a
  apply move
  apply bigJFixed_constant_action T Y _ _ g π f (j ≫ ξ.of.obj.map)
  · rw [Category.assoc]; exact hf
  · erw [Category.assoc,ξ.of.obj.w,hj]; rfl
  · rw [Category.assoc,← lift,← Category.assoc,← he,fix,Category.id_comp]

end HodgeAtoms
