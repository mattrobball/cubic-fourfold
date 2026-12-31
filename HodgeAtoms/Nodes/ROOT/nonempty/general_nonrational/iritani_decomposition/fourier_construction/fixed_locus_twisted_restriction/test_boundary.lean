module
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_boundary_leg
public section
namespace HodgeAtoms.Stack
open CategoryTheory Limits Pretriangulated
local notation "D[" X "]" => DerivedCategory X

/-- Restrict a product comparison along the diagonal with both squares preserved. -/
theorem bigJFixed_test_boundary {C D : Type*}
    [Category* C] [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F G : D[C] ⥤ D[D]) (H : D[D] ⥤ D[C])
    [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]
    [H.CommShift ℤ] [H.IsTriangulated] [H.Additive]
    (i : F ⋙ H ≅ 𝟭 _) (i' : G ⋙ H ≅ 𝟭 _)
    {A B X A' B' X' L Z R : D[C]} {M N S : D[D]}
    {a : A ⟶ B} {b : B ⟶ X} {d : X ⟶ A⟦(1 : ℤ)⟧}
    {a' : A' ⟶ B'} {b' : B' ⟶ X'} {d' : X' ⟶ A'⟦(1 : ℤ)⟧}
    (ht : Triangle.mk a b d ∈ distTriang _) (ht' : Triangle.mk a' b' d' ∈ distTriang _)
    (c : L ⟶ Z) (z : Z ⟶ R⟦(1 : ℤ)⟧)
    (m : M ⟶ N) (n : N ⟶ S⟦(1 : ℤ)⟧)
    (p : F.obj B ⟶ M) (p' : G.obj B' ⟶ M) (r : H.obj M ⟶ L) (u : B ⟶ L) (u' : B' ⟶ L)
    (q : F.obj A ⟶ S) (q' : G.obj A' ⟶ S) (s : H.obj S ⟶ R) (v : A ⟶ R) (v' : A' ⟶ R)
    (e : F.obj X ⊞ G.obj X' ≅ N) (f : H.obj N ≅ Z)
    (he : biprod.map (F.map b) (G.map b') ≫ e.hom = biprod.desc p p' ≫ m)
    (he' : e.hom ≫ n = biprod.desc
      ((F.map d ≫ (F.commShiftIso 1).hom.app _) ≫ q⟦(1 : ℤ)⟧')
      ((G.map d' ≫ (G.commShiftIso 1).hom.app _) ≫ q'⟦(1 : ℤ)⟧'))
    (hf : H.map m ≫ f.hom = r ≫ c)
    (hf' : f.hom ≫ z = (H.map n ≫ (H.commShiftIso 1).hom.app _) ≫ s⟦(1 : ℤ)⟧')
    (hp : H.map p ≫ r = i.hom.app B ≫ u) (hp' : H.map p' ≫ r = i'.hom.app B' ≫ u')
    (hq : H.map q ≫ s = i.hom.app A ≫ v) (hq' : H.map q' ≫ s = i'.hom.app A' ≫ v') :
    ∃ t : X ⊞ X' ≅ Z, biprod.map b b' ≫ t.hom = biprod.desc u u' ≫ c ∧
      t.hom ≫ z = biprod.desc (d ≫ v⟦(1 : ℤ)⟧') (d' ≫ v'⟦(1 : ℤ)⟧') := by
  have := preservesBinaryBiproducts_of_preservesBiproducts H
  have hl := congrArg (fun w => biprod.inl ≫ w) he
  have hr := congrArg (fun w => biprod.inr ≫ w) he
  simp only [biprod.inl_map_assoc,biprod.inr_map_assoc,biprod.inl_desc_assoc,
    biprod.inr_desc_assoc] at hl hr
  obtain ⟨l,al,bl⟩ := bigJFixed_test_boundary_leg F H i ht c z m n p r u q s v
    (biprod.inl ≫ e.hom) f hl (by rw [Category.assoc, he', biprod.inl_desc]) hf hf' hp hq
  obtain ⟨k,ar,br⟩ := bigJFixed_test_boundary_leg G H i' ht' c z m n p' r u' q' s v'
    (biprod.inr ≫ e.hom) f hr (by rw [Category.assoc, he', biprod.inr_desc]) hf hf' hp' hq'
  simp only [Functor.map_comp,Category.assoc] at al bl ar br
  refine ⟨biprod.mapIso l k ≪≫ (H.mapBiprod (F.obj X) (G.obj X')).symm ≪≫ H.mapIso e ≪≫ f, ?_, ?_⟩
  all_goals
    apply biprod.hom_ext' <;>
      simp only [Iso.trans_hom,biprod.mapIso_hom,Iso.symm_hom,Functor.mapBiprod_inv,
        Functor.mapIso_hom,Category.assoc,biprod.inl_map_assoc,biprod.inr_map_assoc,
        biprod.inl_desc_assoc,biprod.inr_desc_assoc,biprod.inl_desc,biprod.inr_desc,al,bl,ar,br]

end HodgeAtoms.Stack
