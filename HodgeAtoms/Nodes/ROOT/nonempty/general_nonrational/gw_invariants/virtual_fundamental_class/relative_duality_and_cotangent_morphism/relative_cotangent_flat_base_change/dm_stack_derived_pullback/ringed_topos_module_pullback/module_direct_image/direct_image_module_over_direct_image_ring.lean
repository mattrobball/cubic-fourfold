module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves

/-!
# Direct image of a sheaf of modules over the direct-image ring sheaf

For a ringed-topos morphism `φ : RingedToposMorphism R S` with `f = φ.geometric`, the
direct image `f_* M` of a sheaf of `S`-modules `M` is a sheaf of modules over the
direct-image ring sheaf `f_* S = (ringedDirectImage f).obj S` (Stacks, Tag 03D1).
Its underlying sheaf of sets is `f.R` applied to the underlying sheaf of `M`. Addition,
zero, negation and the scalar action are obtained by applying the finite-product-preserving
right adjoint `f.R` to the internal operations of `M` (the existing
`moduleSheafAdditiveObject` and `moduleSheafScalarAction`) and composing with the
product comparison of `f.R`. The module laws are the images under `f.R` of the
internal module laws of `M`.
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

/-- The direct image of a sheaf of `S`-modules along a ringed-topos morphism
`φ : RingedToposMorphism R S`, as a sheaf of modules over the direct-image ring sheaf
`f_* S`, where `f = φ.geometric`: its underlying sheaf is `f_*` of the underlying sheaf of
`M`, with the additive and scalar-action maps transported along `f_*`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.direct_image_module_over_direct_image_ring"]
noncomputable def moduleDirectImageOverDirectImageRing
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf S)) :
    SheafOfModules.{w} (ringCatSheaf ((ringedDirectImage φ.geometric).obj S)) := by
  let f := φ.geometric
  letI : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteProducts f.R := inferInstance
  letI : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  -- The underlying sheaf of `M`, the underlying sheaf of `S`, and their internal operations.
  let X := (SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let SR := (sheafCompose K (forget CommRingCat.{w})).obj S
  letI : AddGrpObj X := moduleSheafAdditiveObject S M
  letI : CommRingObj SR := ((sheafCommRingEquivCommRingObj K).functor.obj S).commRingObj
  let a : SR ⊗ X ⟶ X := moduleSheafScalarAction S M
  -- Their images under `f.R`.
  letI : AddGrpObj (f.R.obj X) := f.R.addGrpObjObj
  letI : MonObj (f.R.obj SR) := f.R.monObjObj SR
  letI : AddGrpObj (f.R.obj SR) := f.R.addGrpObjObj
  let act : f.R.obj SR ⊗ f.R.obj X ⟶ f.R.obj X := μ f.R SR X ≫ f.R.map a
  let B := (ringedDirectImage f).obj S
  let Y := f.R.obj X
  -- Internal module laws of `M`.
  have h1 : MonObj.one ▷ X ≫ a = (λ_ X).hom := by
    ext V x
    have hl : ∀ m : M.val.obj V, (1 : (ringCatSheaf S).obj.obj V) • m = m := one_smul _
    exact hl x.2
  have h2 : MonObj.mul ▷ X ≫ a = (α_ SR SR X).hom ≫ SR ◁ a ≫ a := by
    ext V x
    have hl : ∀ (r s : (ringCatSheaf S).obj.obj V) (m : M.val.obj V), (r * s) • m = r • s • m := mul_smul
    exact hl x.1.1 x.1.2 x.2
  have h3 : SR ◁ AddMonObj.zero ≫ a = toUnit _ ≫ AddMonObj.zero := by
    ext V x
    have hl : ∀ r : (ringCatSheaf S).obj.obj V, r • (0 : M.val.obj V) = 0 := smul_zero
    exact hl x.1
  have h4 : SR ◁ AddMonObj.add ≫ a = lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ a)
      (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ a) ≫ AddMonObj.add := by
    ext V x
    have hl : ∀ (r : (ringCatSheaf S).obj.obj V) (m n : M.val.obj V), r • (m + n) = r • m + r • n := smul_add
    exact hl x.1 x.2.1 x.2.2
  have h5 : AddMonObj.add ▷ X ≫ a = lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ a)
      (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ a) ≫ AddMonObj.add := by
    ext V x
    have hl : ∀ (r s : (ringCatSheaf S).obj.obj V) (m : M.val.obj V), (r + s) • m = r • m + s • m := add_smul
    exact hl x.1.1 x.1.2 x.2
  have h6 : AddMonObj.zero ▷ X ≫ a = toUnit _ ≫ AddMonObj.zero := by
    ext V x
    have hl : ∀ m : M.val.obj V, (0 : (ringCatSheaf S).obj.obj V) • m = 0 := zero_smul _
    exact hl x.2
  -- Applying a finite-product-preserving functor to an internal module over an internal ring
  -- gives an internal module over the image ring: the six module laws are carried by `F`.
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
      have hf : (Functor.OplaxMonoidal.δ F R (X ⊗ X) ≫ F.obj R ◁ Functor.OplaxMonoidal.δ F X X) ≫ fst _ _ = F.map (fst _ _) := by simp
      have hsf : (Functor.OplaxMonoidal.δ F R (X ⊗ X) ≫ F.obj R ◁ Functor.OplaxMonoidal.δ F X X) ≫ snd _ _ ≫ fst _ _ =
          F.map (snd _ _ ≫ fst _ _) := by simp [← Functor.map_comp]
      have hss : (Functor.OplaxMonoidal.δ F R (X ⊗ X) ≫ F.obj R ◁ Functor.OplaxMonoidal.δ F X X) ≫ snd _ _ ≫ snd _ _ =
          F.map (snd _ _ ≫ snd _ _) := by simp [← Functor.map_comp]
      simp only [← Category.assoc] at hsf hss
      simp only [← Category.assoc, comp_lift]
      simp only [hf, hsf, hss, lift_μ, ← Functor.map_comp]
    · rw [← cancel_epi (Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X)]
      have L : Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X ≫
          (μ F R R ≫ F.map AddMonObj.add) ▷ F.obj X ≫ μ F R X ≫ F.map a =
            F.map (AddMonObj.add ▷ X ≫ a) := by
        simp only [MonoidalCategory.comp_whiskerRight_assoc,
          Functor.Monoidal.whiskerRight_δ_μ_assoc]
        simp [← Functor.map_comp]
      rw [Category.assoc, L, h5]
      have hs : (Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X) ≫ snd _ _ = F.map (snd _ _) := by simp
      have hff : (Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X) ≫ fst _ _ ≫ fst _ _ =
          F.map (fst _ _ ≫ fst _ _) := by simp [← Functor.map_comp]
      have hfs : (Functor.OplaxMonoidal.δ F (R ⊗ R) X ≫ Functor.OplaxMonoidal.δ F R R ▷ F.obj X) ≫ fst _ _ ≫ snd _ _ =
          F.map (fst _ _ ≫ snd _ _) := by simp [← Functor.map_comp]
      simp only [← Category.assoc] at hff hfs
      simp only [← Category.assoc, comp_lift]
      simp only [hs, hff, hfs, lift_μ, ← Functor.map_comp]
    · rw [MonoidalCategory.comp_whiskerRight_assoc, μ_natural_left_assoc, ← F.map_comp, h6,
        F.map_comp, ← toUnit_ε_assoc]
      simp only [← Category.assoc]
      congr 2
      exact toUnit_unique _ _
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := transport f.R SR X a h1 h2 h3 h4 h5 h6
  -- Sections of `f.R X` over `U` form an abelian group under the transported operations.
  have hcommX : AddMonObj.add (X := X) = (β_ X X).hom ≫ AddMonObj.add := by
    ext V x; exact add_comm (G := M.val.obj V) x.1 x.2
  have hcommY : AddMonObj.add (X := Y) = (β_ Y Y).hom ≫ AddMonObj.add := by
    let : IsCommAddMonObj X := ⟨hcommX.symm⟩
    let : IsCommAddMonObj Y := {
      add_comm := by
        show (β_ _ _).hom ≫ (μ f.R X X ≫ f.R.map (AddMonObj.add (X := X))) =
          μ f.R X X ≫ f.R.map (AddMonObj.add (X := X))
        rw [← Functor.LaxBraided.braided_assoc, ← Functor.map_comp,
          IsCommAddMonObj.add_comm] }
    exact (IsCommAddMonObj.add_comm Y).symm
  let ev {T T' : Sheaf J (Type w)} (g h : T ⟶ T') (e : g = h) (U : Cᵒᵖ) (x : T.obj.obj U) :
      g.hom.app U x = h.hom.app U x :=
    ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom e) U) x
  let grp (U : Cᵒᵖ) : AddCommGroup (Y.obj.obj U) :=
    letI : Add (Y.obj.obj U) := ⟨fun m n => (AddMonObj.add (X := Y)).hom.app U (m, n)⟩
    letI : Zero (Y.obj.obj U) := ⟨(AddMonObj.zero (X := Y)).hom.app U PUnit.unit⟩
    letI : Neg (Y.obj.obj U) := ⟨fun m => (AddGrpObj.neg (X := Y)).hom.app U m⟩
    { AddGroup.ofLeftAxioms
        (fun m n p => ev _ _ (AddMonObj.add_assoc Y) U ((m, n), p))
        (fun m => ev _ _ (AddMonObj.zero_add Y) U (PUnit.unit, m))
        (fun m => ev _ _ (AddGrpObj.left_neg Y) U m) with
      add_comm := fun m n => ev _ _ hcommY U (m, n) }
  -- The module structure over the sections of the direct-image ring sheaf.
  let modU (U : Cᵒᵖ) : letI := grp U; Module (B.obj.obj U) (Y.obj.obj U) :=
    letI := grp U
    { smul := fun r m => act.hom.app U (r, m)
      one_smul := fun m => ev _ _ t1 U (PUnit.unit, m)
      mul_smul := fun r s m => ev _ _ t2 U ((r, s), m)
      smul_zero := fun r => ev _ _ t3 U (r, PUnit.unit)
      smul_add := fun r m n => ev _ _ t4 U (r, (m, n))
      add_smul := fun r s m => ev _ _ t5 U ((r, s), m)
      zero_smul := fun m => ev _ _ t6 U (PUnit.unit, m) }
  -- The underlying abelian presheaf: sections and restrictions of `f.R X`.
  let P : Cᵒᵖ ⥤ AddCommGrpCat.{w} :=
    { obj U := letI := grp U; AddCommGrpCat.of (Y.obj.obj U)
      map {U V} g :=
        letI := grp U
        letI := grp V
        AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x => Y.obj.map g x)
          (fun m n => ConcreteCategory.congr_hom (CC := fun X => X)
            ((AddMonObj.add (X := Y)).hom.naturality g).symm (m, n)))
      map_id U := by
        apply ConcreteCategory.hom_ext
        intro x
        exact ConcreteCategory.congr_hom (CC := fun X => X) (Y.obj.map_id U) x
      map_comp g h := by
        apply ConcreteCategory.hom_ext
        intro x
        exact ConcreteCategory.congr_hom (CC := fun X => X) (Y.obj.map_comp g h) x }
  letI (U : Cᵒᵖ) : Module ((ringCatSheaf B).obj.obj U) (P.obj U) := modU U
  exact
    { val := PresheafOfModules.ofPresheaf P (fun {U V} g r m =>
        ConcreteCategory.congr_hom (CC := fun X => X) (act.hom.naturality g).symm (r, m))
      isSheaf := Presheaf.isSheaf_of_isSheaf_comp J P (forget AddCommGrpCat.{w}) Y.property }

end CategoryTheory.Sheaf
