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
/-- A torsion label admits simultaneous symmetries of the family, of
the specified fibre and of the normalized components, acting trivially
on a chosen stationary normalization. -/
theorem bigJFixed_stationary_family (Y U : Over S) [ModObj (T).X Y]
    {n : ℕ} (F : MarkedMapObject Y.hom U.hom n) (s : Over.mk (𝟙 S) ⟶ U) :
    let A := TargetPresheafAction.ofModObj T Y
    let ξ := (markedMapPull Y.hom n s).obj F
    let C := ξ.of.obj.curve
    let j := pullback.fst F.of.obj.curve.toBase s.left
    ξ.of.obj.IsStableMap →
    (∀ l : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder l →
      ∃ e : F.of.obj.curve ≅ F.of.obj.curve,
        e.hom.hom ≫ F.of.obj.map =
          F.of.obj.map ≫ (A.act U (SemiCartesianMonoidalCategory.toUnit U ≫ l)).hom) →
    ∀ {E : Set C.total} (hE : E ∈ irreducibleComponents C.total),
    let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
    (∀ l : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder l →
      ν ≫ ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) l).hom = ν ≫ ξ.of.obj.map) →
    ∀ g : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder g →
    ∃ (σ : F.of.obj.curve ≅ F.of.obj.curve) (ψ : C ≅ C),
      ψ.hom.hom ≫ ξ.of.obj.map = ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) g).hom ∧
      ψ.hom.hom ≫ j = j ≫ σ.hom.hom ∧ ν ≫ ψ.hom.hom = ν ∧
      ∀ (D : Set C.total) (hD : D ∈ irreducibleComponents C.total),
        let f := C.total.fromSpecResidueField hD.1.genericPoint
        ∃ e : f.normalization ≅ f.normalization,
          e.hom ≫ f.fromNormalization = f.fromNormalization ≫ ψ.hom.hom := by
  intro A ξ C j hs lift E hE ν fixed g hg
  obtain ⟨l,N,hl,_,_,control⟩ := bigJFixed_stationary_lift Y ξ hs hE g hg fixed
  obtain ⟨e,he⟩ := lift l hl
  obtain ⟨d,hd,hm⟩ := bigJFixed_pull_lift A F s _ e he
  have eq : (yonedaGrp.obj T).map s.op
      (show (yonedaGrp.obj T).obj (op U) from SemiCartesianMonoidalCategory.toUnit U ≫ l) =
      (show (yonedaGrp.obj T).obj (op (Over.mk (𝟙 S))) from l) := by
    change s ≫ SemiCartesianMonoidalCategory.toUnit U ≫ l = l
    rw [← Category.assoc,SemiCartesianMonoidalCategory.comp_toUnit]
    exact Category.id_comp _
  rw [eq] at hm
  obtain ⟨hψ,hν,hD⟩ := control d hm
  refine ⟨(Aut.of e ^ N).asIso,(Aut.of d ^ N).asIso,hψ,?_,hν,hD⟩
  have pow (k : ℕ) : (Aut.of d ^ k).asIso.hom.hom ≫ j =
      j ≫ (Aut.of e ^ k).asIso.hom.hom := by
    induction k with
    | zero => change 𝟙 _ ≫ j = j ≫ 𝟙 _; simp
    | succ k ih =>
      rw [pow_succ,pow_succ]
      change (d.hom.hom ≫ (Aut.of d ^ k).asIso.hom.hom) ≫ j =
        j ≫ e.hom.hom ≫ (Aut.of e ^ k).asIso.hom.hom
      rw [Category.assoc,ih,← Category.assoc,hd,Category.assoc]
  exact pow N
end HodgeAtoms
