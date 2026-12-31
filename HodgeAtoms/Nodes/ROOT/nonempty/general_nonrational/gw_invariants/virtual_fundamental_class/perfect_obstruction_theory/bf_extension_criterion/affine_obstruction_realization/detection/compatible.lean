module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import Mathlib.CategoryTheory.Functor.Derived.LeftDerivedTriangulated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.kflat_flat_terms_left_derivability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_preserves_quasi_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.subcategory_localization

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import StacksFrontier.Homology.PseudoCoherent.BaseChange
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]


/-- The triangulated structure can be chosen compatibly with the cochain comparison. -/
theorem ringedToposTotalLeftPullback_compatible
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))] :
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    let P := ringedToposTotalLeftPullback R S φ
    ∃ _ : P.CommShift ℤ, P.IsTriangulated ∧
      NatTrans.CommShift (ringedToposPullbackCochainComparison R S φ) ℤ := by
  let : (modulePullback R S φ).Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let : Functor.HasLeftDerivedFunctor
      ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) :=
    (Classical.choose_spec (modulePullback_preserves_kflat_and_quasi_iso R S φ)).2
  let F := modulePullback R S φ
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)
  let Fder := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf S))
  let QhR := DerivedCategory.Qh (C := SheafOfModules.{w} (ringCatSheaf R))
  let LF := Functor.totalLeftDerived Fder QhR W
  let α := Functor.totalLeftDerivedCounit Fder QhR W
  let P_prop : ObjectProperty
      (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    fun X => CochainComplex.IsKFlat X.as ∧ ∀ k, Flat R (X.as.X k)
  let Φ := LocalizerMorphism.ofEq (W₁ := W.inverseImage P_prop.ι) (W₂ := W) (F := P_prop.ι) rfl
  have : Φ.IsLeftDerivabilityStructure := kflatFlatTerms_isLeftDerivabilityStructure R
  have hDer : Φ.Derives Fder := by
    intro X Y f hf
    have hQ : QuasiIso f.hom.out :=
      (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1 <| by
        rw [HomotopyCategory.quotient_map_out]
        exact hf
    have hPull : QuasiIso ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom.out) :=
      modulePullback_preserves_quasiIso R S φ _ _ X.property.2 Y.property.2
        X.property.1 Y.property.1 _ hQ
    have hIso : IsIso (DerivedCategory.Qh.map
        ((HomotopyCategory.quotient _ _).map
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom.out))) :=
      Localization.inverts DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) _
        ((HomotopyCategory.quotient_map_mem_quasiIso_iff _).2 hPull)
    dsimp only [Φ, Fder]
    rw [LocalizerMorphism.ofEq_functor, Functor.comp_map, Functor.comp_map,
      ObjectProperty.ι_map, ← HomotopyCategory.quotient_map_out f.hom]
    exact hIso
  have hα_iso : ∀ (X : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)),
      P_prop X → IsIso (α.app X) := fun X hX =>
    hDer.isIso' α ⟨X, hX⟩
  let sh : LF.CommShift ℤ := Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift LF α W ℤ
  have hα : NatTrans.CommShift α ℤ :=
    Stacks.StacksDraft.PseudoCoherence.leftDerivedCommShift_compatibility LF α W ℤ
  refine ⟨sh, ?_, ?_⟩
  · have hLift : ∀ ⦃X Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))⦄ (f : X ⟶ Y),
        ∃ (T : Triangle
            (HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
          (_ : T ∈ distTriang _)
          (_ : IsIso (α.app T.obj₁)) (_ : IsIso (α.app T.obj₂)) (_ : IsIso (α.app T.obj₃)),
          Nonempty (Arrow.mk (QhR.map T.mor₁) ≅ Arrow.mk f) := by
      intro X Y f
      let X₀ := QhR.objPreimage X
      let eX : QhR.obj X₀ ≅ X := QhR.objObjPreimageIso X
      let Y₀ := QhR.objPreimage Y
      let eY : QhR.obj Y₀ ≅ Y := QhR.objObjPreimageIso Y
      obtain ⟨SY⟩ := (FlatKResolution.exists R).1 Y₀.as
      let QY : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
        (HomotopyCategory.quotient _ _).obj SY.P
      let qY : QY ⟶ Y₀ := (HomotopyCategory.quotient _ _).map SY.toK
      have hqY : W qY := (HomotopyCategory.quotient_map_mem_quasiIso_iff SY.toK).2 SY.quasi_iso
      have : IsIso (QhR.map qY) := Localization.inverts QhR W qY hqY
      let eY' : QhR.obj QY ≅ Y := asIso (QhR.map qY) ≪≫ eY
      let f' : QhR.obj X₀ ⟶ QhR.obj QY := eX.hom ≫ f ≫ eY'.inv
      have : W.HasRightCalculusOfFractions := by
        dsimp only [W]
        rw [HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
        infer_instance
      obtain ⟨rf, hrf⟩ := Localization.exists_rightFraction (L := QhR) (W := W) f'
      obtain ⟨SZ⟩ := (FlatKResolution.exists R).1 rf.X'.as
      let QZ : HomotopyCategory (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ) :=
        (HomotopyCategory.quotient _ _).obj SZ.P
      let qZ : QZ ⟶ rf.X' := (HomotopyCategory.quotient _ _).map SZ.toK
      have hqZ : W qZ := (HomotopyCategory.quotient_map_mem_quasiIso_iff SZ.toK).2 SZ.quasi_iso
      have : IsIso (QhR.map qZ) := Localization.inverts QhR W qZ hqZ
      let u : QZ ⟶ QY := qZ ≫ rf.f
      obtain ⟨u_ch, hu_ch⟩ := (HomotopyCategory.quotient _ _).map_surjective u
      let T := CochainComplex.mappingCone.triangleh u_ch
      have hT : T ∈ distTriang _ := HomotopyCategory.mappingCone_triangleh_distinguished u_ch
      have h1 : IsIso (α.app T.obj₁) := hα_iso _ ⟨SZ.kFlat, SZ.flat_terms⟩
      have h2 : IsIso (α.app T.obj₂) := hα_iso _ ⟨SY.kFlat, SY.flat_terms⟩
      have h3 : IsIso (α.app T.obj₃) :=
        hα_iso _ ((FlatKResolution.subcategory_localization.{w, w} R).2.1 u_ch
          SZ.kFlat SY.kFlat SZ.flat_terms SY.flat_terms)
      refine ⟨T, hT, h1, h2, h3, ⟨Arrow.isoMk
        (asIso (QhR.map qZ) ≪≫ asIso (QhR.map rf.s) ≪≫ eX) eY' ?_⟩⟩
      simp only [Iso.trans_hom, asIso_hom, Arrow.mk_hom, Category.assoc]
      have hrf' : QhR.map rf.s ≫ f' = QhR.map rf.f := by
        rw [hrf]
        dsimp only [MorphismProperty.RightFraction.map]
        simp
      have hrf'' : QhR.map rf.f ≫ eY'.hom = QhR.map rf.s ≫ eX.hom ≫ f := by
        rw [← hrf']
        simp [f', Category.assoc]
      have hmor : T.mor₁ = u := hu_ch
      rw [hmor, Functor.map_comp, Category.assoc, hrf'']
    exact Functor.isTriangulated_of_rightExtension LF α hLift
  · have transport {A B : Type (w+1)} [Category.{w} A] [Category.{w} B]
        [Abelian A] [Abelian B] [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
        (G : A ⥤ B) [G.Additive] (P : DerivedCategory A ⥤ DerivedCategory B)
        [P.CommShift ℤ]
        (β : DerivedCategory.Qh ⋙ P ⟶ G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          DerivedCategory.Qh) [NatTrans.CommShift β ℤ] :
        NatTrans.CommShift
          (Functor.whiskerRight (DerivedCategory.quotientCompQhIso A).inv P ≫
            (Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft (HomotopyCategory.quotient A (ComplexShape.up ℤ)) β ≫
            (Functor.associator _ _ _).inv ≫
            Functor.whiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom
              (DerivedCategory.Qh (C := B)) ≫
            (Functor.associator _ _ _).hom ≫
            Functor.whiskerLeft _ (DerivedCategory.quotientCompQhIso B).hom) ℤ := by
      infer_instance
    exact transport F LF α

end CategoryTheory.Sheaf
