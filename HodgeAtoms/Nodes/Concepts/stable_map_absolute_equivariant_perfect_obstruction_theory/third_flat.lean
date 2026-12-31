module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_pushout

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_leg
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_poly
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.free.api
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import StacksFrontier.Cotangent.StandardResolutionIsResolution

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- Base changing the upper polynomial stages along the intermediate augmentation gives a sectionwise polynomial resolution. -/
@[blueprint "HodgeAtoms.Stack.towerThirdResolution"]
theorem towerThirdResolution {E : Type u} [SmallCategory E]
    {A P R : Eᵒᵖ ⥤ CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    let Y := towerStages a b
    ∀ (B : SimplicialObject (Over (Under.mk b)))
      (ι : ∀ n, (Y.obj n).left.right.right ⟶ (B.obj n).left.right),
      (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ι m = ι n ≫ (B.map θ).left.right) →
      (∀ n, ι n ≫ (B.obj n).hom.right = (Y.obj n).hom.right.right) →
      (∀ n, IsPushout (Y.obj n).left.hom.right (Y.obj n).hom.left.right (ι n) (B.obj n).left.hom) →
      SectionwisePolynomialResolution b B := by
  intro Y B ι hn he hpo
  apply (sectionwisePolynomialResolution_iff b B).mpr
  intro U F S W ε
  let V := (evaluation Eᵒᵖ CommRingCat.{u}).obj U
  let L := Y ⋙ Over.forget _ ⋙ Arrow.leftFunc ⋙ Under.forget _ ⋙ V
  let Q := Y ⋙ Over.forget _ ⋙ Arrow.rightFunc ⋙ Under.forget _ ⋙ V
  let D := B ⋙ Over.forget _ ⋙ Under.forget _ ⋙ V
  let C := (Functor.const SimplexCategoryᵒᵖ).obj (P.obj U)
  let T := (PresheafPolynomial.towerResolution A).obj (towerTarget a b)
  let p : L ⟶ Q := Functor.whiskerRight (Functor.whiskerLeft T.left Arrow.leftToRight)
    (Under.forget _ ⋙ V)
  let q : L ⟶ C := Functor.whiskerRight T.hom (Arrow.leftFunc ⋙ Under.forget _ ⋙ V)
  let r : Q ⟶ (Functor.const _).obj (R.obj U) :=
    Functor.whiskerRight T.hom (Arrow.rightFunc ⋙ Under.forget _ ⋙ V)
  let i : Q ⟶ D := {
    app n := (ι n).app U
    naturality := fun _ _ θ => congrArg (fun k => k.app U) (hn θ) }
  let j : C ⟶ D := {
    app n := (B.obj n).left.hom.app U
    naturality := by
      intro n m θ
      change 𝟙 _ ≫ _ = _
      rw [Category.id_comp]
      exact congrArg (fun k => k.app U) (Under.w (B.map θ).left).symm }
  have po : ∀ n, IsPushout (p.app n) (q.app n) (i.app n) (j.app n) :=
    fun n => (hpo n).map V
  have hp : ∀ n, letI := (p.app n).hom.toAlgebra
                 ∃ α : Type u, Nonempty (MvPolynomial α (L.obj n) ≃ₐ[L.obj n] Q.obj n) := by
    intro n
    rw [show n = Opposite.op (SimplexCategory.mk n.unop.len) by rw [SimplexCategory.mk_len]]
    generalize n.unop.len = d
    cases d with
    | zero =>
      letI : Algebra (L.obj (Opposite.op (SimplexCategory.mk 0))) (Q.obj (Opposite.op (SimplexCategory.mk 0))) := (p.app _).hom.toAlgebra
      exact ⟨R.obj U, ⟨AlgEquiv.ofCommutes (RingEquiv.refl _) (fun x => rfl)⟩⟩
    | succ d =>
      let n := Opposite.op (SimplexCategory.mk (d + 1))
      letI : Algebra (L.obj n) (Q.obj n) := (p.app n).hom.toAlgebra
      exact ⟨Q.obj (Opposite.op (SimplexCategory.mk d)),
        ⟨AlgEquiv.ofCommutes (RingEquiv.refl _) (fun x => rfl)⟩⟩
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨α, ⟨e⟩⟩ := hp n
    letI : Algebra (P.obj U) (D.obj n) := (j.app n).hom.toAlgebra
    exact ⟨α, towerPolynomialBaseChange (R := D.obj n) (T := P.obj U)
      (p.app n).hom (q.app n).hom (i.app n).hom (po n) e⟩
  let G := (Arrow.leftFunc ⋙ PresheafPolynomial.forgetFunctor A).prod'
    (Arrow.rightFunc ⋙ PresheafPolynomial.forgetFunctor A)
  have ed : Nonempty ((((SimplicialObject.Augmented.whiskering _ _).obj G).obj T).ExtraDegeneracy) := by
    obtain ⟨_, adj, ha⟩ := towerResolution_adjunction A
    unfold T
    rw [ha]
    exact ⟨adj.resolutionExtraDegeneracy _⟩
  obtain ⟨d⟩ := ed
  let dl := d.map (CategoryTheory.Prod.fst _ _ ⋙ (evaluation _ _).obj U)
  let dr := d.map (CategoryTheory.Prod.snd _ _ ⋙ (evaluation _ _).obj U)
  let H := forget₂ CommRingCat.{u} RingCat ⋙ forget₂ RingCat AddCommGrpCat
  let K := alternatingFaceMapComplex AddCommGrpCat.{u}
  have qiso : QuasiIso (K.map (Functor.whiskerRight q H)) := by
    apply Stacks.AlgebraicTopology.quasiIso_alternatingFaceMapComplex_map_of_homotopyEquivalences_forget
    refine ⟨dl.section_, .rel _ _ ⟨dl.homotopy⟩, ?_⟩
    exact dl.section_comp_hom.symm ▸ Relation.EqvGen.refl _
  have riso : QuasiIso (K.map (Functor.whiskerRight r H)) := by
    apply Stacks.AlgebraicTopology.quasiIso_alternatingFaceMapComplex_map_of_homotopyEquivalences_forget
    refine ⟨dr.section_, .rel _ _ ⟨dr.homotopy⟩, ?_⟩
    exact dr.section_comp_hom.symm ▸ Relation.EqvGen.refl _
  have flat : ∀ n, letI := (p.app n).hom.toAlgebra; Module.Flat (L.obj n) (Q.obj n) := by
    intro n
    letI := (p.app n).hom.toAlgebra
    obtain ⟨α, ⟨e⟩⟩ := hp n
    exact Module.Flat.of_linearEquiv (M := MvPolynomial α (L.obj n)) e.symm.toLinearEquiv
  have hi := towerPushout_quasiIso p q i j po flat qiso
  let z := Functor.whiskerRight ε (Stacks.CommAlgCat.forgetAlgToAddCommGrp (P.obj U))
  have hc : Functor.whiskerRight i H ≫ z = Functor.whiskerRight r H := by
    ext n x
    exact RingHom.congr_fun (congrArg (fun k => (k.app U).hom) (he n)) x
  have hz : QuasiIso (K.map z) := by
    refine quasiIso_of_comp_left (K.map (Functor.whiskerRight i H)) _ (hφ := hi) (hφφ' := ?_)
    rw [← K.map_comp, hc]
    exact riso
  refine Stacks.CategoryTheory.SimplicialObject.trivialKanFibrations_whiskerRight_forget_of_surjective_of_quasiIso z ?_
  intro n y
  let x := dr.section_.app n y
  refine ⟨(i.app n).hom x, ?_⟩
  exact (RingHom.congr_fun (congrArg (fun k => (k.app U).hom) (he n)) x).trans
    (ConcreteCategory.congr_hom (dr.section_app_comp_hom_app n) y)

end HodgeAtoms.Stack
