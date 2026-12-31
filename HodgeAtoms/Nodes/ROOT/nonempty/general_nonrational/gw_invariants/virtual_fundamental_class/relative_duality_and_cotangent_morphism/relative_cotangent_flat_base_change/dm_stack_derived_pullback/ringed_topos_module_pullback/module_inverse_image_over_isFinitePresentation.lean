module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_public.moduleInverseImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_over_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_over_free_iso
import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_geometric_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.morphism_pair
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.sheaf_module_over_right_adjoint

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [∀ X, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
  [∀ X, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- Slice transport of a presentation along a module inverse image: a presentation
of the restriction of `M` over `X` pulls back, over a target chart `Y` mapping to the
inverse image of `X`, to a presentation of the restriction of the module inverse
image, and if the original presentation is finite then so is the transported one. -/
theorem moduleInverseImage_over_presentation
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    (P : (M.over X).Presentation) :
    ∃ P' : (((moduleInverseImage f R).obj M).over Y).Presentation,
      P.IsFinite → P'.IsFinite := by
  obtain ⟨T, -, -, -, hTcoker⟩ := moduleInverseImage_over_mapTransport f R p
  have freeIsoY : ∀ (I : Type w), Nonempty ((((moduleInverseImage f R).obj
        (SheafOfModules.free (R := ringCatSheaf R) I)).over Y) ≅
      SheafOfModules.free
        (R := (ringCatSheaf ((ringedInverseImage f).obj R)).over Y) I) := by
    intro I
    let φ : RingedToposMorphism R ((ringedInverseImage f).obj R) :=
      { geometric := f, structureMap := 𝟙 _ }
    haveI : (moduleInverseImage f R).IsLeftAdjoint :=
      (moduleInverseImageDirectImageAdjunction φ).isLeftAdjoint
    haveI : (SheafOfModules.overFunctor
        (ringCatSheaf ((ringedInverseImage f).obj R)) Y).IsLeftAdjoint :=
      HodgeAtoms.Stack.sheafModuleOverRightAdjoint.{w, w, w} _ Y
    exact ⟨PreservesCoproduct.iso
      (moduleInverseImage f R ⋙
        SheafOfModules.overFunctor (ringCatSheaf ((ringedInverseImage f).obj R)) Y)
      (fun _ : I ↦ _root_.SheafOfModules.unit (ringCatSheaf R))⟩
  obtain ⟨eYI⟩ := freeIsoY P.generators.I
  have freeIsoX : ∀ (I : Type w), Nonempty
      (((SheafOfModules.free (R := ringCatSheaf R) I).over X) ≅
        SheafOfModules.free (R := (ringCatSheaf R).over X) I) := by
    intro I
    haveI : (SheafOfModules.overFunctor (ringCatSheaf R) X).IsLeftAdjoint :=
      HodgeAtoms.Stack.sheafModuleOverRightAdjoint.{w, w, w} _ X
    exact ⟨PreservesCoproduct.iso (SheafOfModules.overFunctor (ringCatSheaf R) X)
      (fun _ : I ↦ _root_.SheafOfModules.unit (ringCatSheaf R))⟩
  obtain ⟨eXI⟩ := freeIsoX P.generators.I
  obtain ⟨eYJ⟩ := freeIsoY P.relations.I
  obtain ⟨eXJ⟩ := freeIsoX P.relations.I
  letI : HasSheafify (J.over X) AddCommGrpCat.{w} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  letI : HasSheafify (K.over Y) AddCommGrpCat.{w} :=
    Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  set r := P.relations.π ≫ kernel.ι P.generators.π with hrdef
  have hrπ : r ≫ P.generators.π = 0 := by
    rw [hrdef, Category.assoc, kernel.condition, comp_zero]
  have hcolP : IsColimit (CokernelCofork.ofπ P.generators.π hrπ) := P.isColimit
  set απ := eXI.hom ≫ P.generators.π with hαπdef
  set αρ := eXJ.hom ≫ r ≫ eXI.inv with hαρdef
  have h0α : αρ ≫ απ = 0 := by
    simp [hαρdef, hαπdef, hrπ]
  have hcolα : IsColimit (CokernelCofork.ofπ απ h0α) := by
    refine (IsColimit.equivOfNatIsoOfIso
      (parallelPairIsoMk (F := parallelPair αρ 0) (G := parallelPair r 0)
        eXJ eXI (by simp [hαρdef])) _ _ ?_).symm hcolP
    exact Cocone.ext (Iso.refl _) (by
      rintro (_ | _)
      · simp [hαπdef, hαρdef]
        change eXJ.inv ≫ eXJ.hom ≫ r ≫ P.generators.π = r ≫ P.generators.π
        simp
      · simp [hαπdef]
        change eXI.inv ≫ eXI.hom ≫ P.generators.π = P.generators.π
        simp)
  obtain ⟨h0T, ⟨hcolT⟩⟩ := hTcoker αρ απ h0α hcolα
  set π' := eYI.inv ≫ T απ with hπ'def
  set r' := eYJ.inv ≫ T αρ ≫ eYI.hom with hr'def
  have h0' : r' ≫ π' = 0 := by
    simp [hr'def, hπ'def, h0T]
  have hcol' : IsColimit (CokernelCofork.ofπ π' h0') := by
    refine IsColimit.equivOfNatIsoOfIso
      (parallelPairIsoMk (F := parallelPair (T αρ) 0) (G := parallelPair r' 0)
        eYJ eYI (by simp [hr'def])) _ _ ?_ hcolT
    exact Cocone.ext (Iso.refl _) (by
      rintro (_ | _)
      · simp [hπ'def, hr'def]
        change eYJ.inv ≫ T αρ ≫ T απ = eYJ.inv ≫ T αρ ≫ T απ
        simp
      · simp [hr'def]
        change eYI.inv ≫ T απ = eYI.inv ≫ T απ
        simp)
  refine ⟨_root_.SheafOfModules.presentationOfIsCokernelFree r' π' h0' hcol', fun hfin => ?_⟩
  haveI : P.IsFinite := hfin
  exact ⟨⟨inferInstanceAs (Finite P.generators.I)⟩,
    ⟨inferInstanceAs (Finite P.relations.I)⟩⟩

/-- Slice transport of finite presentation along a module inverse image: a finite
presentation of the restriction of `M` over `X` pulls back, over a target chart `Y`
mapping to the inverse image of `X`, to a finite presentation of the restriction of
the module inverse image. -/
@[blueprint "module_inverse_image_over_isFinitePresentation"]
theorem moduleInverseImage_over_isFinitePresentation
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R))
    {X : C} {Y : D}
    (p : (f.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj X))).obj.obj (op Y))
    (P : (M.over X).Presentation) [P.IsFinite] :
    ∃ P' : (((moduleInverseImage f R).obj M).over Y).Presentation, P'.IsFinite := by
  obtain ⟨P', hP'⟩ := moduleInverseImage_over_presentation f R M p P
  exact ⟨P', hP' inferInstance⟩

end CategoryTheory.Sheaf
