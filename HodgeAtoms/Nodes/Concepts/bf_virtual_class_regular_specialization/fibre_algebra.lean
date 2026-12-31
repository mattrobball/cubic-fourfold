module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fibre_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tensor_field_test

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Maps on residue fields of a Cartesian square induce the natural family
of evaluation maps on the base change of the product of the residue fields. -/
theorem regularSpecialization_fibreAlgebra
    {X Y X' Y' : Scheme.{0}} {p : X ⟶ Y} {p' : X' ⟶ Y'} {f : X' ⟶ X} {g : Y' ⟶ Y}
    (sq : IsPullback f p' p g) (y : Y') :
    let K := Y.residueField (g y)
    let M := Y'.residueField y
    letI := (g.residueFieldMap y).hom.toAlgebra
    let I := {x : X // p x = g y}
    let J := {x : X' // p' x = y}
    let L := fun i : I => X.residueField i.val
    let N := fun j : J => X'.residueField j.val
    let q := fun j : J => (⟨f j.val, show p (f j.val) = g y from
      (congrArg (fun r : X' ⟶ Y => r j.val) sq.w).trans (congrArg g j.property)⟩ : I)
    letI := fun i : I => ((Y.residueFieldCongr i.property).inv ≫ p.residueFieldMap i.val).hom.toAlgebra
    letI := fun j : J => ((Y'.residueFieldCongr j.property).inv ≫ p'.residueFieldMap j.val).hom.toAlgebra
    ∃ a : ∀ j, M ⊗[K] (∀ i, L i) →ₐ[M] N j, ∀ j (x : ∀ i, L i),
      a j ((1 : M) ⊗ₜ[K] x) = f.residueFieldMap j.val (x (q j)) := by
  intro K M I J L N q
  let km := (g.residueFieldMap y).hom.toAlgebra
  let kl := fun i : I => ((Y.residueFieldCongr i.property).inv ≫ p.residueFieldMap i.val).hom.toAlgebra
  let mn := fun j : J => ((Y'.residueFieldCongr j.property).inv ≫ p'.residueFieldMap j.val).hom.toAlgebra
  suffices hh : ∀ j : J, ∃ a : M ⊗[K] (∀ i, L i) →ₐ[M] N j, ∀ x : ∀ i, L i,
      a ((1 : M) ⊗ₜ[K] x) = f.residueFieldMap j.val (x (q j)) by
    choose a ha using hh
    exact ⟨a, ha⟩
  intro j
  let kn := ((algebraMap M (N j)).comp (algebraMap K M)).toAlgebra
  have tower : IsScalarTower K M (N j) := IsScalarTower.of_algebraMap_eq' rfl
  have comm : ((Y.residueFieldCongr (q j).property).inv ≫ p.residueFieldMap (q j).val) ≫
      f.residueFieldMap j.val = g.residueFieldMap y ≫
        (Y'.residueFieldCongr j.property).inv ≫ p'.residueFieldMap j.val := by
    apply Spec.map_injective
    apply (cancel_mono (Y.fromSpecResidueField (g y))).mp
    have aux {A B : Scheme.{0}} (h : A ⟶ B) (x : A) (z : B) (e : h x = z) :
        Spec.map ((B.residueFieldCongr e).inv ≫ h.residueFieldMap x) ≫ B.fromSpecResidueField z =
          A.fromSpecResidueField x ≫ h := by
      subst z
      simp
    rw [Spec.map_comp, Category.assoc, aux, Spec.map_comp (g.residueFieldMap y),
      Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc _ (Y'.fromSpecResidueField y), aux]
    change Spec.map (f.residueFieldMap j.val) ≫ X.fromSpecResidueField (f j.val) ≫ p = _
    rw [← Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Category.assoc, sq.w, Category.assoc]
  let v : L (q j) →ₐ[K] N j :=
    { (f.residueFieldMap j.val).hom with
      commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom comm) r }
  let a := Algebra.TensorProduct.lift (Algebra.ofId M (N j))
    (v.comp (Pi.evalAlgHom K (fun i => ↥(L i)) (q j))) (fun _ _ => Commute.all _ _)
  refine ⟨a, fun x => ?_⟩
  dsimp only [a]
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

end HodgeAtoms
