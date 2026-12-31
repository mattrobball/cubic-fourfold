module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option backward.isDefEq.respectTransparency false in
/-- Both maps to the contracted family respect isomorphisms of stable maps. -/
theorem forgettingInsertionProjectionsVertical
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let S := Spec (.of ℂ)
    let C := (universalPrestableCurve.{0} n).over S
    let M := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (i : C ⟶ prestableCurveStack (n+1) S)
      (p : M ⟶ prestableCurveStack (n+1) S)
      (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies (n+1) S ≅
        degreeForgetfulMorphism Y (n+1) β)
      (θ : d.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} d.1)
      (T : Over S),
      let A := M.obj ⟨op T⟩
      let y (η : A) := (d.2.2.1.app ⟨op T⟩).toFunctor.obj η
      let x (η : A) : C.obj ⟨op T⟩ := (y η).snd
      let I := (i.app ⟨op T⟩).toFunctor
      let P := (p.app ⟨op T⟩).toFunctor
      let Q := (d.1.app ⟨op T⟩).toFunctor
      let r := d.2.2.2 T
      let l (η : A) := ((θ.hom.as.app ⟨op T⟩).toNatTrans.app η).down.hom.iso.hom.hom.curve.hom
      let b (η : A) := ((mp.hom.as.app ⟨op T⟩).toNatTrans.app η).hom.iso.hom.1.left.hom
      ∀ (c : ∀ z : C.obj ⟨op T⟩, (familyOf (I.obj z)).space ⟶ (familyOf z.obj).space),
      (∀ z z' (a : z ⟶ z'), familyHom (I.map a) ≫ c z' = c z ≫ familyHom a.hom) →
      ∀ (η η' : A) (φ : η ⟶ η'),
      let ψ := (d.2.2.1.app ⟨op T⟩).toFunctor.map (ULift.up φ)
      let w := (Q.map φ).hom.iso.hom.hom.curve.hom
      let R (a : A) := b a ≫ yoneda.map (r a)
      let D (a : A) := (c (x a)).left.hom ≫ (y a).iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map (l a)
      r η ≫ w = φ.hom.iso.hom.hom.curve.hom ≫ r η' →
      (familyHom (P.map φ)).left.hom ≫ R η' = R η ≫ yoneda.map w ∧
      (familyHom (I.map ψ.snd.down)).left.hom ≫ D η' = D η ≫ yoneda.map w := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro S C M d i p mp θ T A y x I P Q r l b c hc η η' φ ψ w R D hr
  have hb : (familyHom (P.map φ)).left.hom ≫ b η' =
      b η ≫ yoneda.map φ.hom.iso.hom.hom.curve.hom := by
    have h := (mp.hom.as.app ⟨op T⟩).toNatTrans.naturality (ULift.up φ)
    exact congrArg (fun u => u.hom.iso.hom.1.left.hom) h
  have hl : ψ.fst.down.hom.iso.hom.hom.curve.hom ≫ l η' = l η ≫ w := by
    have h := (θ.hom.as.app ⟨op T⟩).toNatTrans.naturality (ULift.up φ)
    exact congrArg (fun u => u.down.hom.iso.hom.hom.curve.hom) h
  have hy : (familyHom ψ.snd.down.hom).left.hom ≫ (y η').iso.inv.hom.iso.hom.1.left.hom =
      (y η).iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map ψ.fst.down.hom.iso.hom.hom.curve.hom := by
    exact congrArg (fun u => u.hom.iso.hom.1.left.hom) ψ.w'
  have hi : (familyHom (I.map ψ.snd.down)).left.hom ≫ (c (x η')).left.hom =
      (c (x η)).left.hom ≫ (familyHom ψ.snd.down.hom).left.hom :=
    congrArg (fun u => u.left.hom) (hc _ _ ψ.snd.down)
  constructor
  · dsimp only [R]
    rw [← Category.assoc, hb, Category.assoc, Category.assoc, ← yoneda.map_comp,
      ← hr, yoneda.map_comp]
  · dsimp only [D]
    rw [← Category.assoc, hi, Category.assoc, ← Category.assoc (familyHom _).left.hom,
      hy, Category.assoc, ← yoneda.map_comp, hl, yoneda.map_comp, Category.assoc,
      Category.assoc]

end HodgeAtoms.Stack
