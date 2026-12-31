module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fibre_algebra

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Products of norms in finite fibres commute with Cartesian base change
when the scalar extension of the lower residue algebra is reduced. -/
theorem regularSpecialization_fibreNorm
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
    ∀ [Fintype I] [Fintype J] [∀ i : I, FiniteDimensional K (L i)]
      [∀ j : J, FiniteDimensional M (N j)] [IsReduced (M ⊗[K] (∀ i, L i))]
      (t : ∀ i, (L i)ˣ) (s : ∀ j, (N j)ˣ),
      (∀ j : J, f.residueFieldMap j.val (t (q j)).val = (s j).val) →
      Units.map (g.residueFieldMap y).hom.toMonoidHom
        (∏ i : I, Units.map (Algebra.norm K : L i →* K) (t i)) =
        ∏ j : J, Units.map (Algebra.norm M : N j →* M) (s j) := by
  intro K M I J L N q fI fJ lfin nfin red t s hs
  let km := (g.residueFieldMap y).hom.toAlgebra
  let kl := fun i : I => ((Y.residueFieldCongr i.property).inv ≫ p.residueFieldMap i.val).hom.toAlgebra
  let mn := fun j : J => ((Y'.residueFieldCongr j.property).inv ≫ p'.residueFieldMap j.val).hom.toAlgebra
  obtain ⟨a, ha⟩ := regularSpecialization_fibreAlgebra sq y
  refine regularSpecialization_branchNorm (K := ↥K) (M := ↥M) (fun i => ↥(L i))
    (fun j => ↥(N j)) a ?_ t s (fun j => (ha j (fun i => (t i).val)).trans (hs j))
  intro F _ alg
  apply regularSpecialization_tensorFieldTest (K := ↥K) (M := ↥M) (fun i => ↥(L i)) (fun j => ↥(N j)) a
  intro i u
  let kf := ((algebraMap M F).comp (algebraMap K M)).toAlgebra
  let b := Spec.map (CommRingCat.ofHom u.toRingHom) ≫ X.fromSpecResidueField i.val
  have hb : b ≫ p = (Spec.map (CommRingCat.ofHom (algebraMap M F)) ≫
      Y'.fromSpecResidueField y) ≫ g := by
    refine (regularSpecialization_fibreFieldOver p (g y) F i.val i.property u).trans ?_
    rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Spec.map_comp_assoc]
    rfl
  refine (existsUnique_congr (fun z => ?_)).mpr (regularSpecialization_branchFieldPoints sq y F b hb)
  have hh := regularSpecialization_fibreEvaluation (S := {x : X | p x = g y}) (F := F)
    (q z.1) i (f.residueFieldMap z.1.val ≫ CommRingCat.ofHom z.2.toRingHom)
    (CommRingCat.ofHom u.toRingHom)
  refine Iff.trans ?_ (hh.trans ?_)
  · refine forall_congr' fun x => ?_
    rw [ha z.1 x]
    rfl
  · change (Spec.map (f.residueFieldMap z.1.val ≫ _) ≫ X.fromSpecResidueField (f z.1.val) = b) ↔ _
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Category.assoc]

end HodgeAtoms
