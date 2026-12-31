module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.evaluation_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.slice_dual

public section

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
/-- On a split chart the bundle realizing the dual identifies with
linear forms in any coordinates on the sections of the given module. -/
theorem regularSpecialization_chartDuality (c : RelativeConeEmbeddingChart p)
    (N : StackFiniteLocallyFreeModule X) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject c).object
    let D := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N)
    ∀ (Y : SheafOfModules.{1} (ringCatSheaf R)) (b : D ≅ Y.dual) {n : ℕ}
      (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
      (π : Fin n → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
      (_ : ∑ i, π i ≫ ι i = 𝟙 _)
      {A : Type} [AddCommGroup A] [Module Γ(c.U, ⊤) A]
      (k : R.obj.obj (op Z) ≃+* Γ(c.U, ⊤)) (a : Y.val.obj (op Z) ≃+ A)
      (e : D.val.obj (op Z) ≃+ N.carrier.val.obj (op c.point))
      (_ : ∀ (r : R.obj.obj (op Z)) x, a (r • x) = k r • a x)
      (_ : ∀ (r : R.obj.obj (op Z)) x, e (r • x) = k r • e x),
      ∃ l : N.carrier.val.obj (op c.point) ≃ₗ[Γ(c.U, ⊤)] Module.Dual Γ(c.U, ⊤) A,
        ∀ x y, l (e x) (a y) = k (evaluateSheafDualSection R Y Z y (b.hom.val.app (op Z) x)) := by
  intro R Z D Y b n ι π h A _ _ k a e ha he
  obtain ⟨j, hj⟩ := regularSpecialization_sliceDual ι π h
  let f : D.val.obj (op Z) ≃ₗ[R.obj.obj (op Z)] Y.dual.val.obj (op Z) :=
    { toFun := (b.hom.val.app (op Z)).hom
      invFun := (b.inv.val.app (op Z)).hom
      map_add' := map_add _
      map_smul' := (b.hom.val.app (op Z)).hom.map_smul
      left_inv := fun x => congrArg (fun g => g.val.app (op Z) x) b.hom_inv_id
      right_inv := fun x => congrArg (fun g => g.val.app (op Z) x) b.inv_hom_id }
  obtain ⟨l, hl⟩ := regularSpecialization_dualCoordinates k a e ha he (f.trans j)
  exact ⟨l, fun x y => (hl x y).trans (congrArg k (hj (f x) y))⟩

set_option backward.isDefEq.respectTransparency false in
/-- The pairings specified only on the generators of a conormal frame
suffice for the dual basis formula in chart coordinates. -/
theorem regularSpecialization_markedBasis
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    {R : Sheaf J CommRingCat.{1}} {Y : SheafOfModules.{1} (ringCatSheaf R)} {Z : C} {n : ℕ}
    (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
    (π : Fin n → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z)))
    (h : ∑ i, π i ≫ ι i = 𝟙 _)
    {T A : Type} [CommRing T] [AddCommGroup A] [Module T A]
    (k : R.obj.obj (op Z) ≃+* T) (a : Y.val.obj (op Z) ≃+ A)
    (ha : ∀ (r : R.obj.obj (op Z)) x, a (r • x) = k r • a x)
    (t : Fin n → Y.val.obj (op Z)) (l : Fin n → Module.Dual T A) :
    let V := op (Over.mk (𝟙 Z))
    (∀ i, (ι i).val.app V (1 : R.obj.obj (op Z)) = t i) →
    (∀ i j, l i (a (t j)) = k ((π i).val.app V (t j))) →
    ∀ x, ∑ i, l i x • a (t i) = x := by
  intro V ht hl x
  have hs (y : Y.val.obj (op Z)) :
      ∑ i, k ((π i).val.app V y) • a (t i) = a y := by
    refine Eq.trans ?_ (congrArg a (regularSpecialization_sliceBasis ι π h y))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ha, ht]
  obtain ⟨y, rfl⟩ := a.surjective x
  have hg (j : Fin n) : ∑ i, l i (a (t j)) • a (t i) = a (t j) := by
    simp only [hl, hs]
  rw [← hs y, Finset.sum_congr rfl (fun i _ =>
    show l i (∑ j, k ((π j).val.app V y) • a (t j)) • a (t i) =
      ∑ j, k ((π j).val.app V y) • (l i (a (t j)) • a (t i)) by
        rw [map_sum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_assoc])]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.smul_sum, hg]

end HodgeAtoms.Stack
