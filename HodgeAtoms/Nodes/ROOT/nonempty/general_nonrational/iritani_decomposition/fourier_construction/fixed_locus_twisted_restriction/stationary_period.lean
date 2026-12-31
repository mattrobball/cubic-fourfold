module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_lift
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
/-- Choose a periodic lift of each torsion label that is the identity
on the specified stationary normalization in the chosen fibre. -/
theorem bigJFixed_stationary_period (Y U : Over S) [ModObj (T).X Y]
    {n : ℕ} (F : MarkedMapObject Y.hom U.hom n) (s : Over.mk (𝟙 S) ⟶ U) :
    let A := TargetPresheafAction.ofModObj T Y
    let ξ := (markedMapPull Y.hom n s).obj F
    let C := ξ.of.obj.curve
    let j := pullback.fst F.of.obj.curve.toBase s.left
    ξ.of.obj.IsStableMap →
    (∀ l : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder l →
      ∃ e : F.of.obj.curve ≅ F.of.obj.curve, IsOfFinOrder (End.of e.hom.hom) ∧
        e.hom.hom ≫ F.of.obj.map =
          F.of.obj.map ≫ (A.act U (SemiCartesianMonoidalCategory.toUnit U ≫ l)).hom) →
    ∀ {E : Set C.total} (hE : E ∈ irreducibleComponents C.total),
    let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
    (∀ l : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder l →
      ν ≫ ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) l).hom = ν ≫ ξ.of.obj.map) →
    ∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g →
    ∃ σ : F.of.obj.curve ≅ F.of.obj.curve, IsOfFinOrder (End.of σ.hom.hom) ∧
      σ.hom.hom ≫ F.of.obj.map =
        F.of.obj.map ≫ (A.act U (SemiCartesianMonoidalCategory.toUnit U ≫ g)).hom ∧
      ν ≫ j ≫ σ.hom.hom = ν ≫ j := by
  intro A ξ C j hs lift E hE ν fixed g hg
  obtain ⟨l,N,hl,_,root,control⟩ := bigJFixed_stationary_lift Y ξ hs hE g hg fixed
  obtain ⟨e,ht,he⟩ := lift l hl
  obtain ⟨d,hd,hm⟩ := bigJFixed_pull_lift A F s _ e he
  have eq : (yonedaGrp.obj T).map s.op
      (show (yonedaGrp.obj T).obj (op U) from SemiCartesianMonoidalCategory.toUnit U ≫ l) =
      (show (yonedaGrp.obj T).obj (op (Over.mk (𝟙 S))) from l) := by
    change s ≫ SemiCartesianMonoidalCategory.toUnit U ≫ l = l
    rw [← Category.assoc,SemiCartesianMonoidalCategory.comp_toUnit]
    exact Category.id_comp _
  rw [eq] at hm
  obtain ⟨_,hν,_⟩ := control d hm
  let Q : Aut F.of.obj.curve →* End F.of.obj.curve.total := {
    toFun := fun a => End.of a.asIso.hom.hom
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  refine ⟨(Aut.of e ^ N).asIso,?_,?_,?_⟩
  · change IsOfFinOrder (Q (Aut.of e ^ N))
    rw [map_pow]
    exact ht.pow
  · let r := (yonedaGrp.obj T).map (SemiCartesianMonoidalCategory.toUnit U).op
    have power (k : ℕ) : (Aut.of e ^ k).asIso.hom.hom ≫ F.of.obj.map =
        F.of.obj.map ≫ (A.act U (r (l ^ k))).hom := by
      induction k with
      | zero =>
        erw [pow_zero,pow_zero,map_one,A.act_one,Category.comp_id]
        exact Category.id_comp _
      | succ k ih =>
        rw [pow_succ' (Aut.of e),pow_succ' l,map_mul,A.act_mul]
        change ((Aut.of e ^ k).asIso.hom.hom ≫ e.hom.hom) ≫ _ = _
        rw [Category.assoc,he,← Category.assoc,ih,Category.assoc]
        rfl
    rw [← root]
    exact power _
  have pow (k : ℕ) : (Aut.of d ^ k).asIso.hom.hom ≫ j =
      j ≫ (Aut.of e ^ k).asIso.hom.hom := by
    induction k with
    | zero => change 𝟙 _ ≫ j = j ≫ 𝟙 _; simp
    | succ k ih =>
      rw [pow_succ,pow_succ]
      change (d.hom.hom ≫ (Aut.of d ^ k).asIso.hom.hom) ≫ j =
        j ≫ e.hom.hom ≫ (Aut.of e ^ k).asIso.hom.hom
      rw [Category.assoc,ih,← Category.assoc,hd,Category.assoc]
  rw [← pow N,← Category.assoc,hν]
end HodgeAtoms
