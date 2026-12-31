module

import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.total_coefficient

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
namespace HodgeAtoms.Stack
open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open scoped Classical Pseudofunctor.StrongTrans

/-- Field-valued agreement of units on an open cover implies agreement
on the atlas after identifying corresponding residue fields. -/
theorem regularSpecialization_sigmaDescent {I : Type}
    (U : I → Scheme.{0}) (X : StackInGroupoids.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) X)
    {H : Scheme.{0}} (k : ∀ i, U i ⟶ H) [∀ i, IsOpenImmersion (k i)]
    (p : StackInGroupoids.Hom (schemeStack H) X)
    (hp : ∀ i, Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap (k i)).vcomp p) (t i)))
    (S : ∀ i, Finset (U i)) (s : ∀ i (z : S i), ((U i).residueField z.val)ˣ) :
    let obj := fun i {T : Scheme.{0}} (g : T ⟶ U i) => ((t i).app (.mk (op T))).toFunctor.obj
      (show ULift.{1} (Discrete (T ⟶ U i)) from ⟨⟨g⟩⟩)
    let w := fun i (x : S i) => (Scheme.ΓSpecIso ((U i).residueField x.val)).inv (s i x).val
    (∀ (L : Type) [Field L] i j (x : S i) (y : S j)
      (a : Spec (.of L) ⟶ Spec ((U i).residueField x.val))
      (b : Spec (.of L) ⟶ Spec ((U j).residueField y.val)),
      Nonempty (obj i (a ≫ (U i).fromSpecResidueField x.val) ≅
        obj j (b ≫ (U j).fromSpecResidueField y.val)) → a.appTop (w i x) = b.appTop (w j y)) →
    ∀ (A : Set H) (u : ∀ x : A, (H.residueField x.val)ˣ)
      (e : (Σ i, ↥(S i)) ≃ A)
      (he : ∀ i (z : S i), (e ⟨i,z⟩).val = k i z.val),
      (∀ i (z : S i), (k i).residueFieldMap z.val
        ((H.residueFieldCongr (he i z)).hom (u (e ⟨i,z⟩)).val) = (s i z).val) →
      let o := fun {T : Scheme.{0}} (g : T ⟶ H) => (p.app (.mk (op T))).toFunctor.obj
        (show ULift.{1} (Discrete (T ⟶ H)) from ⟨⟨g⟩⟩)
      let v := fun x : A => (Scheme.ΓSpecIso (H.residueField x.val)).inv (u x).val
      ∀ (L : Type) [Field L] (x y : A) (a : Spec (.of L) ⟶ Spec (H.residueField x.val))
        (b : Spec (.of L) ⟶ Spec (H.residueField y.val)),
        Nonempty (o (a ≫ H.fromSpecResidueField x.val) ≅ o (b ≫ H.fromSpecResidueField y.val)) →
        a.appTop (v x) = b.appTop (v y) := by

  intro obj w hs A u e he hu o v L hL x y a b hab
  have lift (z : A) (d : Spec (.of L) ⟶ Spec (H.residueField z.val)) :
      ∃ (i : I) (r : S i) (f : Spec (.of L) ⟶ Spec ((U i).residueField r.val)),
        Nonempty (o (d ≫ H.fromSpecResidueField z.val) ≅
          obj i (f ≫ (U i).fromSpecResidueField r.val)) ∧
        d.appTop (v z) = f.appTop (w i r) := by
    obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective z
    let φ := (H.residueFieldCongr (he i r)).hom ≫ (k i).residueFieldMap r.val
    have hφ : Spec.map φ ≫ H.fromSpecResidueField (e ⟨i,r⟩).val =
        (U i).fromSpecResidueField r.val ≫ k i := by
      unfold φ
      rw [Spec.map_comp, Category.assoc,
        Scheme.residueFieldCongr_fromSpecResidueField, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
    have hunit : (Spec.map φ).appTop (v (e ⟨i,r⟩)) = w i r := by
      have h : φ (u (e ⟨i,r⟩)).val = (s i r).val := hu i r
      exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) (u (e ⟨i,r⟩)).val).symm.trans
        (congrArg (fun x => (Scheme.ΓSpecIso ((U i).residueField r.val)).inv x) h)
    let f := d ≫ inv (Spec.map φ)
    have hf : f ≫ Spec.map φ = d := by simp [f]
    refine ⟨i, r, f, ?_, ?_⟩
    · rw [← hf, Category.assoc, hφ, ← Category.assoc]
      exact ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (hp i).some ⟨op (Spec (.of L))⟩)).app (show ULift.{1} (Discrete (Spec (.of L) ⟶ U i)) from ⟨⟨f ≫ (U i).fromSpecResidueField r.val⟩⟩)⟩
    · rw [← hf, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hunit]
  obtain ⟨i,r,f,⟨hf⟩,ha⟩ := lift x a
  obtain ⟨j,q,g,⟨hg⟩,hb⟩ := lift y b
  exact ha.trans ((hs L i j r q f g ⟨hf.symm ≪≫ hab.some ≪≫ hg⟩).trans hb.symm)

end HodgeAtoms.Stack
