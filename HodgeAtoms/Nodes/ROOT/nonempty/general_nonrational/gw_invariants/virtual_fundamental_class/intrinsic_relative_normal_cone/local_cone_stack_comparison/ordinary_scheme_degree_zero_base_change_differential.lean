module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections


public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
open TopologicalSpace Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "SmallRing" X:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
local notation "ε" X:arg => etaleZariskiRingedToposMorphism X

/-- A section identity on the étale side of `Q`, read on the Zariski site of `P` through
the direct image along `r`. -/
theorem ordinaryBaseChange_target_transport {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens)
    {Ω₂ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))}
    (d₂_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q) ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₂)
    (t : ((Sheaf.moduleDirectImage (ε Q)).obj Ω₂).val.obj
      (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U))))
    (z : ((ε Q).geometric.R.obj
      ((sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q))).obj.obj
        (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U))))
    (h : t = ((ε Q).geometric.R.map d₂_sh).hom.app
      (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U))) z) :
    t = ((zariskiLiftedRingedToposMorphism.{u, u + 1} r).geometric.R.map
        ((eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε Q))).inv.app Ω₂)).hom.app
        (op (AsSmall.equiv.functor.obj U))
      ((((zariskiLiftedRingedToposMorphism.{u, u + 1} r).comp (ε Q)).geometric.R.map d₂_sh).hom.app
        (op (AsSmall.equiv.functor.obj U)) z) :=
  h

/-- Apply a functor to a commuting square of sheaf maps and evaluate on a section. -/
theorem ordinaryBaseChange_sheafMap_square {C : Type*} {D : Type*} [Category C]
    [Category D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (G : Sheaf J (Type (u + 1)) ⥤ Sheaf K (Type (u + 1)))
    {A B₁ B₂ B₃ E : Sheaf J (Type (u + 1))} (f₁ : A ⟶ B₁) (f₂ : B₁ ⟶ B₂) (f₃ : B₂ ⟶ B₃)
    (g₁ : A ⟶ E) (g₂ : E ⟶ B₃) (h : f₁ ≫ f₂ ≫ f₃ = g₁ ≫ g₂) (U : Dᵒᵖ)
    (z : (G.obj A).obj.obj U) :
    (G.map f₃).hom.app U ((G.map f₂).hom.app U ((G.map f₁).hom.app U z)) =
      (G.map g₂).hom.app U ((G.map g₁).hom.app U z) := by
  have h' := congrArg (fun f => (G.map f).hom.app U z) h
  simpa only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] using h'

/-- The section-level differential identity on the étale side, read through the direct image
along a ringed-topos morphism `εP`. -/
theorem ordinaryBaseChange_differential_section
    {C₀ C₁ C₂ : Type (u + 1)} [SmallCategory C₀] [SmallCategory C₁] [SmallCategory C₂]
    {J₀ : GrothendieckTopology C₀} {J₁ : GrothendieckTopology C₁}
    {J₂ : GrothendieckTopology C₂}
    [J₀.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    {R₀ : Sheaf J₀ CommRingCat.{u + 1}} {R₁ : Sheaf J₁ CommRingCat.{u + 1}}
    {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    (εP : RingedToposMorphism R₀ R₁) (ηP : RingedToposMorphism R₁ R₂)
    {Ω₁ : SheafOfModules.{u + 1} (ringCatSheaf R₁)}
    {Ω₂ : SheafOfModules.{u + 1} (ringCatSheaf R₂)}
    (diffMap : Ω₁ ⟶ (Sheaf.moduleDirectImage ηP).obj Ω₂)
    (d₁_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj R₁ ⟶
      (SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₁)
    (d₂_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj R₂ ⟶
      (SheafOfModules.toSheaf (ringCatSheaf R₂) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₂)
    (hsheaf : d₁_sh ≫ (SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).map diffMap ≫
        (eqToIso (Sheaf.moduleDirectImage_comp_underlying ηP)).hom.app Ω₂ =
      ((sheafCompose _ (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _
          ηP.structureMap)) ≫
        ηP.geometric.R.map d₂_sh)
    (U : C₀ᵒᵖ) (w : ((Sheaf.moduleDirectImage εP).obj Ω₁).val.obj U)
    (t : (εP.geometric.R.obj ((sheafCompose _ (forget CommRingCat.{u + 1})).obj R₁)).obj.obj U)
    (hw : w = (εP.geometric.R.map d₁_sh).hom.app U t) :
    (εP.geometric.R.map ((eqToIso (Sheaf.moduleDirectImage_comp_underlying ηP)).hom.app Ω₂)).hom.app U
        ((εP.geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf R₁) ⋙
            sheafCompose _ (forget AddCommGrpCat.{u + 1})).map diffMap)).hom.app U
          (((eqToIso (Sheaf.moduleDirectImage_comp_underlying εP)).hom.app Ω₁).hom.app U w)) =
      ((εP.comp ηP).geometric.R.map d₂_sh).hom.app U ((εP.geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _
          ηP.structureMap))).hom.app U t) := by
  have hid : ((eqToIso (Sheaf.moduleDirectImage_comp_underlying εP)).hom.app Ω₁).hom.app U w = w :=
    rfl
  rw [hid, hw]
  exact ordinaryBaseChange_sheafMap_square εP.geometric.R d₁_sh _ _ _
    (ηP.geometric.R.map d₂_sh) hsheaf U t

/-- The differential identity in the form asked by the last step of the degree-zero base change
comparison, with the comparison isomorphisms of sheaves of types as variables. -/
theorem ordinaryBaseChange_finish_differential
    {P Q : Scheme.{u}} (U : P.Opens) (x : P.ringCatSheaf.obj.obj (op U))
    (ηP : RingedToposMorphism (SmallRing P) (SmallRing Q))
    (ηTypes : Sheaf.moduleDirectImage ηP ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ ηP.geometric.R)
    (εPTypes : Sheaf.moduleDirectImage (ε P) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε P).geometric.R)
    (hηTypes : ηTypes = eqToIso (Sheaf.moduleDirectImage_comp_underlying ηP))
    (hεPTypes : εPTypes = eqToIso (Sheaf.moduleDirectImage_comp_underlying (ε P)))
    {M₁' Ω₁ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))}
    {Ω₂ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))}
    (γ₁ : M₁' ⟶ Ω₁)
    (diffMap : Ω₁ ⟶ (Sheaf.moduleDirectImage ηP).obj Ω₂)
    (d₁_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing P) ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₁)
    (d₂_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q) ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₂)
    (x₀' : (schemeEtaleZariskiModulePresheaf P M₁').obj (op U))
    (ha :
      let U' := op (AsSmall.equiv.functor.obj U)
      let ringMapP :=
        (RingedToposMorphism.ringedInverseDirectAdjunction (ε P).geometric).homEquiv _ _
          (ε P).structureMap
      ((Sheaf.moduleDirectImage (ε P)).map γ₁).val.app U' x₀' =
        ((ε P).geometric.R.map d₁_sh).hom.app U' (ringMapP.hom.app U' (ULift.up x)))
    (hsheaf : d₁_sh ≫ (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).map diffMap ≫ ηTypes.hom.app Ω₂ =
      ((sheafCompose _ (forget CommRingCat.{u + 1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _
          ηP.structureMap)) ≫
        ηP.geometric.R.map d₂_sh) :
    (((ε P).geometric.R.map (ηTypes.hom.app Ω₂)).hom.app (op (AsSmall.equiv.functor.obj U))
        (((ε P).geometric.R.map ((SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
              sheafCompose _ (forget AddCommGrpCat.{u + 1})).map diffMap)).hom.app
            (op (AsSmall.equiv.functor.obj U))
          ((εPTypes.hom.app Ω₁).hom.app (op (AsSmall.equiv.functor.obj U))
            (((Sheaf.moduleDirectImage (ε P)).map γ₁).val.app (op (AsSmall.equiv.functor.obj U)) x₀'))) =
      (((ε P).comp ηP).geometric.R.map d₂_sh).hom.app (op (AsSmall.equiv.functor.obj U))
        (((ε P).geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map
              ((RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _
                ηP.structureMap))).hom.app (op (AsSmall.equiv.functor.obj U))
          (((RingedToposMorphism.ringedInverseDirectAdjunction (ε P).geometric).homEquiv _ _
              (ε P).structureMap).hom.app (op (AsSmall.equiv.functor.obj U)) (ULift.up x)))) := by
  subst hηTypes hεPTypes
  exact ordinaryBaseChange_differential_section (ε P) ηP diffMap d₁_sh d₂_sh hsheaf _ _ _ ha

/-- The étale differential identity of the ordinary degree-zero model, with the differential
written as the direct image of a map of sheaves `d`. -/
theorem ordinaryBaseChange_model_differential
    {R₁ : CommRingCat.{u}} {P Z : Scheme.{u}} (eZ : Z ≅ Spec R₁) (f₁ : P ⟶ Z)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    (U : P.Opens) (x : P.ringCatSheaf.obj.obj (op U)) :
    letI : P.Over (Spec R₁) := ⟨f₁ ≫ eZ.hom⟩
    let g₁ := inducedEtaleRingedToposMorphism (schemeStackMap f₁)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
    let a := (ordinarySchemeDegreeZeroModel eZ f₁).exists.choose
    let Ω₁ := (sheafDifferentialPair g₁.structureMap).1
    let aug₁ := (cotangentDegreeZeroAugmentation_existsUnique g₁.structureMap).choose
    let γ₁ := (H₀).map (DerivedCategory.Q.map aug₁) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app Ω₁
    let d₁_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing P) ⟶
        (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₁ :=
      ⟨{ app := fun T => TypeCat.ofHom (fun z => (sheafDifferentialPair g₁.structureMap).2.d z)
         naturality := fun _ _ f => by
           ext z
           exact (sheafDifferentialPair g₁.structureMap).2.d_map f z }⟩
    let U' := op ((AsSmall.equiv : P.Opens ≌ AsSmall.{u + 1} P.Opens).functor.obj U)
    let M := (H₀).obj (dmEtaleCotangentComplex (schemeStackMap f₁)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Z)))
    ∃ (γ : M ⟶ Ω₁) (w : (schemeEtaleZariskiModulePresheaf P M).obj (op U))
      (d : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing P) ⟶
        (SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
          sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₁),
      γ = γ₁ ∧ w = a.hom.app (op U) (ULift.up ((P.universalDerivation R₁).d x)) ∧ d = d₁_sh ∧
      (((Sheaf.moduleDirectImage (ε P)).map γ).val.app U') w =
        (((ε P).geometric.R.map d).hom.app U')
          ((((RingedToposMorphism.ringedInverseDirectAdjunction (ε P).geometric).homEquiv _ _
            (ε P).structureMap).hom.app U') (ULift.up x)) := by
  intro g₁ a Ω₁ aug₁ γ₁ d₁_sh U' M
  exact ⟨γ₁, _, d₁_sh, rfl, rfl, rfl, (ordinarySchemeDegreeZeroModel eZ f₁).exists.choose_spec U x⟩

end HodgeAtoms.Stack
