module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- K-injective resolutions give the unbounded right derived module direct image. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived"]
theorem hasRightDerived_of_kInjectiveReplacement
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    (h : ∀ X : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ,
      ∃ (I : CochainComplex (SheafOfModules (ringCatSheaf S)) ℤ)
        (i : X ⟶ I), QuasiIso i ∧ CochainComplex.IsKInjective I) :
    ∃ hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive,
      letI := hAdd
      ((CategoryTheory.Sheaf.moduleDirectImage φ).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso (SheafOfModules (ringCatSheaf S))
          (ComplexShape.up ℤ)) := by
  have hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive := by
    let : MonoidalCategory (Sheaf J (Type w)) :=
      SemiCartesianMonoidalCategory.toMonoidalCategory
    let : MonoidalCategory (Sheaf K (Type w)) :=
      SemiCartesianMonoidalCategory.toMonoidalCategory
    let : BraidedCategory (Sheaf J (Type w)) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : BraidedCategory (Sheaf K (Type w)) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let fG := φ.geometric
    have : Limits.PreservesLimitsOfSize.{0, 0} fG.R := fG.adj.rightAdjoint_preservesLimits
    have : Limits.PreservesFiniteProducts fG.R := inferInstance
    let : fG.R.Braided := Functor.Braided.ofChosenFiniteProducts fG.R
    let under := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    refine ⟨fun {M N} {f g} => ?_⟩
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let XM := under.obj M
    let XN := under.obj N
    let : AddGrpObj XN := CategoryTheory.Sheaf.moduleSheafAdditiveObject S N
    let : AddGrpObj (fG.R.obj XN) := fG.R.addGrpObjObj
    have hUnder : under.map (f + g) =
        CartesianMonoidalCategory.lift (under.map f) (under.map g) ≫
          AddMonObj.add (X := XN) := by
      apply InducedCategory.hom_ext
      ext W y
      exact (by rfl : ((f + g).val.app W) y = (f.val.app W) y + (g.val.app W) y)
    have hLift : fG.R.map (CartesianMonoidalCategory.lift (under.map f) (under.map g)) ≫
        Functor.OplaxMonoidal.δ fG.R XN XN =
        CartesianMonoidalCategory.lift (fG.R.map (under.map f)) (fG.R.map (under.map g)) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, ← fG.R.map_comp,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst]
      · rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, ← fG.R.map_comp,
          CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
    have hPush : fG.R.map (under.map (f + g)) =
        CartesianMonoidalCategory.lift (fG.R.map (under.map f)) (fG.R.map (under.map g)) ≫
          AddMonObj.add (X := fG.R.obj XN) := by
      rw [hUnder, fG.R.map_comp, ← hLift, Category.assoc]
      dsimp [Functor.addMonObjObj]
      rw [Functor.Monoidal.δ_μ_assoc]
    have happ := ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hPush) V) x
    exact happ
  refine ⟨hAdd, ?_⟩
  have hGeneral : ∀ {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B]
      [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
      (F₀ : A ⥤ B) [F₀.Additive] [TauCeti.HasKInjectiveResolutions A],
      (F₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := B)).HasRightDerivedFunctor
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) := by
    intro A B _ _ _ _ _ _ F₀ _ _
    let F := F₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q (C := B)
    let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
    let Qs : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
    let qS := HomotopyCategory.quotient A (ComplexShape.up ℤ)
    let qR := HomotopyCategory.quotient B (ComplexShape.up ℤ)
    let QhS : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
    let QhR : HomotopyCategory B (ComplexShape.up ℤ) ⥤ DerivedCategory B := DerivedCategory.Qh
    let G : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory B :=
      F₀.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ QhR
    let RK := TauCeti.kInjectiveReplacement A
    let adj : QhS ⊣ RK := TauCeti.kInjectiveReplacementAdjunction A
    let RF : DerivedCategory A ⥤ DerivedCategory B := RK ⋙ G
    let αh : G ⟶ QhS ⋙ RF :=
      Functor.whiskerRight adj.unit G ≫ (Functor.associator _ _ _).hom
    have hKanH : RF.IsLeftKanExtension αh := by
      refine ⟨⟨Limits.IsInitial.ofUniqueHom (fun s => ?_) (fun s m => ?_)⟩⟩
      · refine StructuredArrow.homMk
          { app := fun Y => s.hom.app (RK.obj Y) ≫ s.right.map (adj.counit.app Y)
            naturality := fun Y₁ Y₂ u => by
              have hn := s.hom.naturality (RK.map u)
              have hc := adj.counit.naturality u
              dsimp [RF] at hn hc ⊢
              rw [reassoc_of% hn, ← CategoryTheory.Functor.map_comp, hc,
                CategoryTheory.Functor.map_comp, Category.assoc] } ?_
        ext X
        have hn := s.hom.naturality (adj.unit.app X)
        have hl := adj.left_triangle_components X
        dsimp [αh, RF] at hn hl ⊢
        rw [Category.comp_id, reassoc_of% hn, ← CategoryTheory.Functor.map_comp, hl,
          CategoryTheory.Functor.map_id, Category.comp_id]
      · ext Y
        have hm := NatTrans.congr_app m.w (RK.obj Y)
        have hnat := m.right.naturality (adj.counit.app Y)
        have hr := adj.right_triangle_components Y
        dsimp [αh, RF] at hm hnat hr ⊢
        rw [Category.comp_id] at hm
        rw [← hm, Category.assoc, ← hnat, ← CategoryTheory.Functor.map_comp_assoc, hr,
          CategoryTheory.Functor.map_id, Category.id_comp]
    let eF : F ≅ qS ⋙ G :=
      Functor.isoWhiskerLeft (F₀.mapHomologicalComplex (ComplexShape.up ℤ))
          (DerivedCategory.quotientCompQhIso B).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight
          (NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
            dsimp [qS, qR]
            rw [Category.comp_id, Category.id_comp]))
          QhR ≪≫
        Functor.associator _ _ _
    let eQ : qS ⋙ QhS ≅ Qs := DerivedCategory.quotientCompQhIso A
    let α : F ⟶ Qs ⋙ RF :=
      eF.hom ≫ Functor.whiskerLeft qS αh ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight eQ.hom RF
    let mkSh (s : Functor.LeftExtension Qs F) : G ⟶ QhS ⋙ s.right :=
      { app := fun X => eF.inv.app X.as ≫ s.hom.app X.as ≫ s.right.map (eQ.inv.app X.as)
        naturality := fun X Y f => by
          obtain ⟨g, rfl⟩ := qS.map_surjective f
          have h1 := eF.inv.naturality g
          have h2 := s.hom.naturality g
          have h3 := eQ.inv.naturality g
          dsimp [qS] at h1 h2 h3 ⊢
          rw [reassoc_of% h1, reassoc_of% h2, ← CategoryTheory.Functor.map_comp, h3,
            CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc] }
    have hKan : RF.IsLeftKanExtension α := by
      refine ⟨⟨Limits.IsInitial.ofUniqueHom (fun s => ?_) (fun s m => ?_)⟩⟩
      · let d : RF ⟶ s.right := RF.descOfIsLeftKanExtension αh s.right (mkSh s)
        refine StructuredArrow.homMk d ?_
        ext X
        have hd := RF.descOfIsLeftKanExtension_fac_app αh s.right (mkSh s) (qS.obj X)
        have hnat := d.naturality (eQ.hom.app X)
        dsimp [α, mkSh, qS] at hd hnat ⊢
        rw [Category.id_comp, Category.assoc, Category.assoc, hnat, reassoc_of% hd]
        change eF.hom.app X ≫ eF.inv.app X ≫ s.hom.app X ≫
          s.right.map (eQ.inv.app X) ≫ s.right.map (eQ.hom.app X) = s.hom.app X
        rw [Iso.hom_inv_id_app_assoc, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      · ext Y
        have hEq : m.right = RF.descOfIsLeftKanExtension αh s.right (mkSh s) := by
          apply RF.hom_ext_of_isLeftKanExtension αh
          rw [RF.descOfIsLeftKanExtension_fac]
          ext X
          have hm := NatTrans.congr_app m.w X.as
          have hnat := m.right.naturality (eQ.inv.app X.as)
          dsimp [α, mkSh, qS] at hm hnat ⊢
          rw [Category.id_comp, Category.assoc, Category.assoc] at hm
          rw [← hm, Category.assoc, Category.assoc, Category.assoc,
            Iso.inv_hom_id_app_assoc, ← hnat,
            ← CategoryTheory.Functor.map_comp_assoc, Iso.hom_inv_id_app]
          exact congrArg (αh.app X ≫ ·)
            ((congrArg (· ≫ _) (RF.map_id (QhS.obj X))).trans (Category.id_comp _)).symm
        exact congrArg (fun τ : RF ⟶ s.right => τ.app Y) hEq
    rw [Functor.hasRightDerivedFunctor_iff F Qs W]
    exact Functor.HasLeftKanExtension.mk RF α
  have : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive := hAdd
  have : TauCeti.HasKInjectiveResolutions (SheafOfModules (ringCatSheaf S)) := ⟨h⟩
  exact hGeneral (CategoryTheory.Sheaf.moduleDirectImage φ)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
