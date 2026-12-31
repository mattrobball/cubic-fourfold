module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public import TauCeti.Algebra.Homology.HomologicalComplex.Double

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false in
local notation "rel" => (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)

/-- Representatives of the restrictions to the two summands give a joint representative. -/
theorem RepresentsInDegree.double_sum
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B) [L.Additive]
    (α : Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {U V W X Y Z : A} {d : U ⟶ V} {e : W ⟶ X} {f : Y ⟶ Z}
    (i : U ⟶ Y) (j : W ⟶ Y) (k : V ⟶ Z) (l : X ⟶ Z)
    (hi : i ≫ f = d ≫ k) (hj : j ≫ f = e ≫ l)
    (hn : IsIso (biprod.desc i j)) (hz : IsIso (biprod.desc k l))
    {M : B} (t : L.obj (Q.obj (double f rel)) ⟶ (singleFunctor B (-1)).obj M)
    (a : F.obj U ⟶ M) (b : F.obj W ⟶ M)
    (ha : RepresentsInDegree F L α (-1) (double d rel) M
      (L.map (Q.map (doubleMap rel (by decide) i k hi)) ≫ t)
      (F.map (doubleXIso₀ d rel).hom ≫ a))
    (hb : RepresentsInDegree F L α (-1) (double e rel) M
      (L.map (Q.map (doubleMap rel (by decide) j l hj)) ≫ t)
      (F.map (doubleXIso₀ e rel).hom ≫ b)) :
    ∃ c : F.obj Y ⟶ M, F.map i ≫ c = a ∧ F.map j ≫ c = b ∧
      RepresentsInDegree F L α (-1) (double f rel) M t (F.map (doubleXIso₀ f rel).hom ≫ c) := by
  let r := inv (biprod.desc i j) ≫ biprod.fst
  let s := inv (biprod.desc i j) ≫ biprod.snd
  let u := inv (biprod.desc k l) ≫ biprod.fst
  let v := inv (biprod.desc k l) ≫ biprod.snd
  have hir : i ≫ r = 𝟙 U := by
    unfold r
    conv_lhs => lhs; rw [← biprod.inl_desc i j]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_fst]
  have his : i ≫ s = 0 := by
    unfold s
    conv_lhs => lhs; rw [← biprod.inl_desc i j]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_snd]
  have hjr : j ≫ r = 0 := by
    unfold r
    conv_lhs => lhs; rw [← biprod.inr_desc i j]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_fst]
  have hjs : j ≫ s = 𝟙 W := by
    unfold s
    conv_lhs => lhs; rw [← biprod.inr_desc i j]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_snd]
  have hku : k ≫ u = 𝟙 V := by
    unfold u
    conv_lhs => lhs; rw [← biprod.inl_desc k l]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_fst]
  have hkv : k ≫ v = 0 := by
    unfold v
    conv_lhs => lhs; rw [← biprod.inl_desc k l]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inl_snd]
  have hlu : l ≫ u = 0 := by
    unfold u
    conv_lhs => lhs; rw [← biprod.inr_desc k l]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_fst]
  have hlv : l ≫ v = 𝟙 X := by
    unfold v
    conv_lhs => lhs; rw [← biprod.inr_desc k l]
    rw [Category.assoc, IsIso.hom_inv_id_assoc, biprod.inr_snd]
  have hr : r ≫ d = f ≫ u := by
    apply (cancel_epi (biprod.desc i j)).mp
    ext <;> simp [reassoc_of% hi, reassoc_of% hj, reassoc_of% hir, reassoc_of% hjr, hku, hlu]
  have hs : s ≫ e = f ≫ v := by
    apply (cancel_epi (biprod.desc i j)).mp
    ext <;> simp [reassoc_of% hi, reassoc_of% hj, reassoc_of% his, reassoc_of% hjs, hkv, hlv]
  have h₁ : r ≫ i + s ≫ j = 𝟙 Y := by
    apply (cancel_epi (biprod.desc i j)).mp
    ext <;> simp [Preadditive.comp_add, reassoc_of% hir, reassoc_of% his, reassoc_of% hjr, reassoc_of% hjs]
  have h₂ : u ≫ k + v ≫ l = 𝟙 Z := by
    apply (cancel_epi (biprod.desc k l)).mp
    ext <;> simp [Preadditive.comp_add, reassoc_of% hku, reassoc_of% hkv, reassoc_of% hlu, reassoc_of% hlv]
  have hsum : doubleMap rel (by decide) r u hr ≫ doubleMap rel (by decide) i k hi +
      doubleMap rel (by decide) s v hs ≫ doubleMap rel (by decide) j l hj = 𝟙 _ := by
    ext
    · simpa [Preadditive.add_comp, Preadditive.comp_add] using!
        congrArg (fun x => (doubleXIso₀ f rel).hom ≫ x ≫ (doubleXIso₀ f rel).inv) h₁
    · simpa [Preadditive.add_comp, Preadditive.comp_add] using!
        congrArg (fun x => (doubleXIso₁ f rel (by decide)).hom ≫ x ≫ (doubleXIso₁ f rel (by decide)).inv) h₂
  refine ⟨F.map r ≫ a + F.map s ≫ b, ?_, ?_, ?_⟩
  · simp [Preadditive.comp_add, ← F.map_comp_assoc, hir, his]
  · simp [Preadditive.comp_add, ← F.map_comp_assoc, hjr, hjs]
  obtain ⟨G,hG,g⟩ := (representsInDegree_iff _ _ _ _ _ _ _ _).mp
    (ha.map_comp (doubleMap rel (by decide) r u hr))
  obtain ⟨H,hH,h⟩ := (representsInDegree_iff _ _ _ _ _ _ _ _).mp
    (hb.map_comp (doubleMap rel (by decide) s v hs))
  refine (representsInDegree_iff _ _ _ _ _ _ _ _).mpr ⟨G + H, ?_, ?_⟩
  · rw [Functor.map_add, Preadditive.add_comp, Preadditive.comp_add, ← hG, ← hH,
      ← Category.assoc, ← Category.assoc _ _ t, ← Preadditive.add_comp, ← L.map_comp,
      ← L.map_comp, ← L.map_add, ← Q.map_comp, ← Q.map_comp, ← Q.map_add, hsum]
    simp
  · rw [add_f_apply, Preadditive.add_comp, ← g, ← h]
    simp [Preadditive.comp_add]
end HodgeAtoms.Stack
