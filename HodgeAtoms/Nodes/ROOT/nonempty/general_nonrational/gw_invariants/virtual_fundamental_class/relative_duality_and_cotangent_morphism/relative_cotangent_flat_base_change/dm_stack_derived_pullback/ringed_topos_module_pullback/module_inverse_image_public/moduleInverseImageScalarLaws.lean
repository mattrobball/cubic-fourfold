module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Group.MinimalAxioms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image

/-!
# Inverse image of sheaves of modules

The data are the transported sectionwise operations. The coefficient ring is
exactly `ringedInverseImage`, with its existing underlying-set comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}





set_option linter.style.haveILetI false in
/-- The transported action satisfies the module axioms over the existing ring inverse image. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.scalar_laws"]
theorem moduleInverseImageScalarLaws (f : GeometricMorphism J K)
    (A : Sheaf J CommRingCat.{w}) (M : SheafOfModules.{w} (ringCatSheaf A)) (V : Dᵒᵖ) :
    let X := f.L.obj ((SheafOfModules.toSheaf (ringCatSheaf A) ⋙ sheafCompose J (forget AddCommGrpCat.{w})).obj M)
    let B := (ringedInverseImage f).obj A
    letI : AddCommGroup (X.obj.obj V) := moduleInverseImageAddCommGroup f A M V
    letI : SMul (B.obj.obj V) (X.obj.obj V) :=
      ⟨fun r m => (moduleInverseImageOperations f A M).2.2.2.hom.app V (r, m)⟩
    (∀ (m : X.obj.obj V), (1 : B.obj.obj V) • m = m) ∧
      (∀ (r s : B.obj.obj V) (m : X.obj.obj V), (r * s) • m = r • (s • m)) ∧
      (∀ (r : B.obj.obj V), r • (0 : X.obj.obj V) = 0) ∧
      (∀ (r : B.obj.obj V) (m m' : X.obj.obj V), r • (m + m') = r • m + r • m') ∧
      (∀ (r s : B.obj.obj V) (m : X.obj.obj V), (r + s) • m = r • m + s • m) ∧
      (∀ (m : X.obj.obj V), (0 : B.obj.obj V) • m = 0) := by
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let X0 := (SheafOfModules.toSheaf (ringCatSheaf A) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})).obj M
  let SR := (sheafCompose J (forget CommRingCat.{w})).obj A
  letI : AddGrpObj X0 := moduleSheafAdditiveObject A M
  letI : CommRingObj SR := ((sheafCommRingEquivCommRingObj J).functor.obj A).commRingObj
  let a : SR ⊗ X0 ⟶ X0 := moduleSheafScalarAction A M
  -- Internal module laws of `M`.
  have h1 : MonObj.one ▷ X0 ≫ a = (λ_ X0).hom := by
    ext U x
    have hl : ∀ m : M.val.obj U, (1 : (ringCatSheaf A).obj.obj U) • m = m := one_smul _
    exact hl x.2
  have h2 : MonObj.mul ▷ X0 ≫ a = (α_ SR SR X0).hom ≫ SR ◁ a ≫ a := by
    ext U x
    have hl : ∀ (r s : (ringCatSheaf A).obj.obj U) (m : M.val.obj U), (r * s) • m = r • s • m :=
      mul_smul
    exact hl x.1.1 x.1.2 x.2
  have h3 : SR ◁ AddMonObj.zero ≫ a = toUnit _ ≫ AddMonObj.zero := by
    ext U x
    have hl : ∀ r : (ringCatSheaf A).obj.obj U, r • (0 : M.val.obj U) = 0 := smul_zero
    exact hl x.1
  have h4 : SR ◁ AddMonObj.add ≫ a = lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ a)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ a) ≫ AddMonObj.add := by
    ext U x
    have hl : ∀ (r : (ringCatSheaf A).obj.obj U) (m n : M.val.obj U),
        r • (m + n) = r • m + r • n := smul_add
    exact hl x.1 x.2.1 x.2.2
  have h5 : AddMonObj.add ▷ X0 ≫ a = lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ a)
      (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ a) ≫ AddMonObj.add := by
    ext U x
    have hl : ∀ (r s : (ringCatSheaf A).obj.obj U) (m : M.val.obj U),
        (r + s) • m = r • m + s • m := add_smul
    exact hl x.1.1 x.1.2 x.2
  have h6 : AddMonObj.zero ▷ X0 ≫ a = toUnit _ ≫ AddMonObj.zero := by
    ext U x
    have hl : ∀ m : M.val.obj U, (0 : (ringCatSheaf A).obj.obj U) • m = 0 := zero_smul _
    exact hl x.2
  -- Applying a finite-product-preserving functor carries the six internal module laws.
  have transport : ∀ {𝒞 𝒟 : Type (w + 1)} [Category.{w} 𝒞] [CartesianMonoidalCategory 𝒞]
      [BraidedCategory 𝒞] [Category.{w} 𝒟] [CartesianMonoidalCategory 𝒟] [BraidedCategory 𝒟]
      (F : 𝒞 ⥤ 𝒟) [F.Braided] (R X : 𝒞) [MonObj R] [AddGrpObj R] [AddGrpObj X]
      (a : R ⊗ X ⟶ X),
      MonObj.one ▷ X ≫ a = (λ_ X).hom →
      MonObj.mul ▷ X ≫ a = (α_ R R X).hom ≫ R ◁ a ≫ a →
      R ◁ AddMonObj.zero ≫ a = toUnit _ ≫ AddMonObj.zero →
      R ◁ AddMonObj.add ≫ a = lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ a)
        (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ a) ≫ AddMonObj.add →
      AddMonObj.add ▷ X ≫ a = lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ a)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ a) ≫ AddMonObj.add →
      AddMonObj.zero ▷ X ≫ a = toUnit _ ≫ AddMonObj.zero →
      letI : MonObj (F.obj R) := F.monObjObj R
      letI : AddGrpObj (F.obj R) := F.addGrpObjObj
      letI : AddGrpObj (F.obj X) := F.addGrpObjObj
      (MonObj.one ▷ F.obj X ≫ (μ F R X ≫ F.map a) = (λ_ (F.obj X)).hom) ∧
      (MonObj.mul ▷ F.obj X ≫ (μ F R X ≫ F.map a) =
        (α_ _ _ _).hom ≫ F.obj R ◁ (μ F R X ≫ F.map a) ≫ (μ F R X ≫ F.map a)) ∧
      (F.obj R ◁ AddMonObj.zero ≫ (μ F R X ≫ F.map a) = toUnit _ ≫ AddMonObj.zero) ∧
      (F.obj R ◁ AddMonObj.add ≫ (μ F R X ≫ F.map a) =
        lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ (μ F R X ≫ F.map a))
          (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ (μ F R X ≫ F.map a)) ≫ AddMonObj.add) ∧
      (AddMonObj.add ▷ F.obj X ≫ (μ F R X ≫ F.map a) =
        lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ (μ F R X ≫ F.map a))
          (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ (μ F R X ≫ F.map a)) ≫ AddMonObj.add) ∧
      (AddMonObj.zero ▷ F.obj X ≫ (μ F R X ≫ F.map a) = toUnit _ ≫ AddMonObj.zero) := by
    intro 𝒞 𝒟 _ _ _ _ _ _ F _ R X _ _ _ a h1 h2 h3 h4 h5 h6
    dsimp [Functor.monObjObj, Functor.addGrpObjObj, Functor.addMonObjObj]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, h1,
        Functor.LaxMonoidal.left_unitality]
    · rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp, h2,
        F.map_comp, F.map_comp, Functor.LaxMonoidal.associativity_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]
    · rw [MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc, ← F.map_comp, h3,
        F.map_comp, ← toUnit_ε_assoc]
      simp only [← Category.assoc]
      congr 2
      exact toUnit_unique _ _
    · rw [← cancel_epi (Functor.OplaxMonoidal.δ F R (X ⊗ X) ≫ F.obj R ◁ Functor.OplaxMonoidal.δ F X X)]
      have L : Functor.OplaxMonoidal.δ F R (X ⊗ X) ≫ F.obj R ◁ Functor.OplaxMonoidal.δ F X X ≫
          F.obj R ◁ (μ F X X ≫ F.map AddMonObj.add) ≫ μ F R X ≫ F.map a =
            F.map (R ◁ AddMonObj.add ≫ a) := by
        simp only [MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.whiskerLeft_δ_μ_assoc]
        simp [← Functor.map_comp]
      rw [Category.assoc, L, h4]
      have hf : (Functor.OplaxMonoidal.δ F R (X ⊗ X) ≫ F.obj R ◁ Functor.OplaxMonoidal.δ F X X) ≫ fst _ _ =
          F.map (fst _ _) := by simp
      have hsf : (Functor.OplaxMonoidal.δ F R (X ⊗ X) ≫ F.obj R ◁ Functor.OplaxMonoidal.δ F X X) ≫
          snd _ _ ≫ fst _ _ = F.map (snd _ _ ≫ fst _ _) := by simp [← Functor.map_comp]
      have hss : (Functor.OplaxMonoidal.δ F R (X ⊗ X) ≫ F.obj R ◁ Functor.OplaxMonoidal.δ F X X) ≫
          snd _ _ ≫ snd _ _ = F.map (snd _ _ ≫ snd _ _) := by simp [← Functor.map_comp]
      simp only [← Category.assoc] at hsf hss
      simp only [← Category.assoc, comp_lift]
      simp only [hf, hsf, hss, lift_μ, ← Functor.map_comp]
    · rw [← cancel_epi (Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X)]
      have L : Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X ≫
          (μ F R R ≫ F.map AddMonObj.add) ▷ F.obj X ≫ μ F R X ≫ F.map a =
            F.map (AddMonObj.add ▷ X ≫ a) := by
        simp only [MonoidalCategory.comp_whiskerRight_assoc, Functor.Monoidal.whiskerRight_δ_μ_assoc]
        simp [← Functor.map_comp]
      rw [Category.assoc, L, h5]
      have hs : (Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X) ≫
          snd _ _ = F.map (snd _ _) := by simp
      have hff : (Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X) ≫
          fst _ _ ≫ fst _ _ = F.map (fst _ _ ≫ fst _ _) := by simp [← Functor.map_comp]
      have hfs : (Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X) ≫
          fst _ _ ≫ snd _ _ = F.map (fst _ _ ≫ snd _ _) := by simp [← Functor.map_comp]
      simp only [← Category.assoc] at hff hfs
      simp only [← Category.assoc, comp_lift]
      simp only [hs, hff, hfs, lift_μ, ← Functor.map_comp]
    · rw [MonoidalCategory.comp_whiskerRight_assoc, μ_natural_left_assoc, ← F.map_comp, h6,
        F.map_comp, ← toUnit_ε_assoc]
      simp only [← Category.assoc]
      congr 2
      exact toUnit_unique _ _
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := transport f.L SR X0 a h1 h2 h3 h4 h5 h6
  let ev {T T' : Sheaf K (Type w)} (g h : T ⟶ T') (eqg : g = h) (U : Dᵒᵖ) (x : T.obj.obj U) :
      g.hom.app U x = h.hom.app U x :=
    ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom eqg) U) x
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    exact ev _ _ t1 V (PUnit.unit, m)
  · intro r s m
    exact ev _ _ t2 V ((r, s), m)
  · intro r
    exact ev _ _ t3 V (r, PUnit.unit)
  · intro r m m'
    exact ev _ _ t4 V (r, (m, m'))
  · intro r s m
    exact ev _ _ t5 V ((r, s), m)
  · intro m
    exact ev _ _ t6 V (PUnit.unit, m)







end CategoryTheory.Sheaf
