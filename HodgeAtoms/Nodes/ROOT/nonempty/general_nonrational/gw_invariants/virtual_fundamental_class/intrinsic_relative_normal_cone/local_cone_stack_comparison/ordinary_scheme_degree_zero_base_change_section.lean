module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_transpose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedComp_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.ringed_direct_image_precomposition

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

set_option backward.isDefEq.respectTransparency false in
/-- The étale-to-Zariski comparison of structure-ring maps commutes with pullback along a
morphism of schemes `r : Q ⟶ P`: the composite through the étale site of `r` sends a
function `x` on `U` to the function `r♯ x`. -/
theorem schemeEtaleZariski_ringMap_commute
    {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens) (x : P.ringCatSheaf.obj.obj (op U)) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hQ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Q)
    let η := inducedEtaleRingedToposMorphism (schemeStackMap r) hP hQ
    let εP := ε P
    let εQ := ε Q
    let commute := (schemeEtaleZariskiRingedSquare r).choose.toGeometricIso.beta
    let eP : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
    let eQ : Q.Opens ≌ AsSmall.{u + 1} Q.Opens := AsSmall.equiv
    let U' := op (eP.functor.obj U)
    let W' := op (eQ.functor.obj ((Opens.map r.base).obj U))
    let ringMapP :=
      (RingedToposMorphism.ringedInverseDirectAdjunction εP.geometric).homEquiv _ _ εP.structureMap
    let ringMapQ :=
      (RingedToposMorphism.ringedInverseDirectAdjunction εQ.geometric).homEquiv _ _ εQ.structureMap
    let rRingη :=
      (RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv _ _ η.structureMap
    let KQ := etaleTopology (schemeStack Q).toSchPseudofunctor
    let SQ := (sheafCompose KQ (forget CommRingCat.{u + 1})).obj (SmallRing Q)
    (commute.inv.app SQ).hom.app U'
        ((εP.geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη)).hom.app U'
          (ringMapP.hom.app U' (ULift.up x))) =
      ringMapQ.hom.app W' (ULift.up (r.app U x)) := by
  intro hP hQ η εP εQ commute eP eQ U' W' ringMapP ringMapQ rRingη KQ SQ
  let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
  let JP := eP.inverse.inducedTopology (Opens.grothendieckTopology P)
  let JQ := eQ.inverse.inducedTopology (Opens.grothendieckTopology Q)
  let KP := etaleTopology (schemeStack P).toSchPseudofunctor
  let : @BraidedCategory (Sheaf JP (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf JQ (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf KP (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf KQ (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let UJP := (sheafCommRingEquivCommRingObj.{u + 1, u + 1} JP).functor ⋙ CommRingObjCat.forget _
  let UJQ := (sheafCommRingEquivCommRingObj.{u + 1, u + 1} JQ).functor ⋙ CommRingObjCat.forget _
  let UKP := (sheafCommRingEquivCommRingObj.{u + 1, u + 1} KP).functor ⋙ CommRingObjCat.forget _
  let UKQ := (sheafCommRingEquivCommRingObj.{u + 1, u + 1} KQ).functor ⋙ CommRingObjCat.forget _
  let RP := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
  let RQ := (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1
  have htr := schemeEtaleZariskiTransposeEq r commute (schemeEtaleZariskiRingedSquare r).choose_spec
  have htr' := htr
  dsimp only at htr'
  have h1 := ringedComp_underlying_transpose εP η
  have h2 := ringedComp_underlying_transpose rZ εQ
  dsimp only [εP, εQ, η, rZ] at h1 h2
  rw [h1, h2] at htr'
  have hval := congrArg (fun f => f.hom.app U' (ULift.up x)) htr'
  have hagr :
      ∀ {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
        {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
        {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
        (g : RingedToposMorphism R₁ R₂) (V : C₁ᵒᵖ) (s : R₁.obj.obj V),
        letI : @BraidedCategory (Sheaf J₁ (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        letI : @BraidedCategory (Sheaf J₂ (Type (u + 1))) _
            CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
          BraidedCategory.ofCartesianMonoidalCategory
        let U₁ := (sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₁).functor ⋙
          CommRingObjCat.forget _
        let U₂ := (sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₂).functor ⋙
          CommRingObjCat.forget _
        (g.geometric.adj.homEquiv (U₁.obj R₁) (U₂.obj R₂)
          ((RingedToposMorphism.underlyingInverseImageIdentification g.geometric).hom.app R₁ ≫
            U₂.map g.structureMap)).hom.app V s =
        (((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv R₁ R₂
          g.structureMap).hom.app V s : (g.geometric.R.obj (U₂.obj R₂)).obj.obj V) := by
    intro C₁ C₂ _ _ J₁ J₂ R₁ R₂ g V s U₁ U₂
    have h1 := (RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement g.geometric R₁ R₂).1
      g.structureMap
    exact (congrArg (fun f => f.hom.app V s) h1).symm
  have hrZ_eval :
      ((rZ.geometric.adj.homEquiv (UJP.obj RP) (UJQ.obj RQ)
        ((RingedToposMorphism.underlyingInverseImageIdentification rZ.geometric).hom.app RP ≫
          UJQ.map rZ.structureMap)).hom.app U') (ULift.up x) =
      (ULift.up (r.app U x) : (UJQ.obj RQ).obj.obj W') := by
    have htranspose_precomp :
        ∀ {C₁ C₂ : Type (u + 1)} [SmallCategory C₁] [SmallCategory C₂]
          {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
          {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
          (F : C₁ ⥤ C₂) [F.IsContinuous J₁ J₂]
          (g : GeometricMorphism J₁ J₂)
          (hg : g.R = F.sheafPushforwardContinuous (Type (u + 1)) J₁ J₂)
          (h : R₁ ⟶ (F.sheafPushforwardContinuous CommRingCat.{u + 1} J₁ J₂).obj R₂),
          letI : @BraidedCategory (Sheaf J₁ (Type (u + 1))) _
              CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
            BraidedCategory.ofCartesianMonoidalCategory
          letI : @BraidedCategory (Sheaf J₂ (Type (u + 1))) _
              CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
            BraidedCategory.ofCartesianMonoidalCategory
          let U₁ := (sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₁).functor ⋙
            CommRingObjCat.forget _
          let U₂ := (sheafCommRingEquivCommRingObj.{u + 1, u + 1} J₂).functor ⋙
            CommRingObjCat.forget _
          let δ := Classical.choose (ringedDirectImage_precomposition F g hg)
          g.adj.homEquiv (U₁.obj R₁) (U₂.obj R₂)
            ((RingedToposMorphism.underlyingInverseImageIdentification g).hom.app R₁ ≫
              U₂.map (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv R₁ R₂).symm
                (h ≫ δ.hom.app R₂))) =
            U₁.map h ≫ eqToHom (congrArg (fun R => R.obj
              ((sheafCommRingEquivCommRingObj J₂).functor.obj R₂).X) hg.symm) := by
      intro C₁ C₂ _ _ J₁ J₂ R₁ R₂ F _ g hg h U₁ U₂ δ
      have hsymm : g.adj.homEquiv (U₁.obj R₁) (U₂.obj R₂)
          ((RingedToposMorphism.underlyingInverseImageIdentification g).hom.app R₁ ≫
            U₂.map (((RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv R₁ R₂).symm
              (h ≫ δ.hom.app R₂))) =
          U₁.map (h ≫ δ.hom.app R₂) ≫
            (RingedToposMorphism.underlyingDirectImageIdentification g).inv.app R₂ :=
        (congrArg (g.adj.homEquiv (U₁.obj R₁) (U₂.obj R₂))
          ((RingedToposMorphism.ringedHomEquivalenceUnderlyingAgreement g R₁ R₂).2 _)).trans
          (Equiv.apply_symm_apply _ _)
      rw [hsymm, Functor.map_comp, Category.assoc]
      have hδ := Classical.choose_spec (ringedDirectImage_precomposition F g hg) R₂
      dsimp only [U₁] at hδ ⊢
      rw [hδ, Category.assoc, Iso.hom_inv_id_app]
      erw [Category.comp_id]
    let : (Opens.map r.base ⋙ eQ.functor).IsContinuous (Opens.grothendieckTopology P) JQ :=
      Functor.isContinuous_comp _ _ (Opens.grothendieckTopology P) (Opens.grothendieckTopology Q) JQ
    let : (eP.inverse ⋙ Opens.map r.base ⋙ eQ.functor).IsContinuous JP JQ :=
      Functor.isContinuous_comp _ _ JP (Opens.grothendieckTopology P) JQ
    erw [htranspose_precomp (R₁ := RP) (R₂ := RQ)
      (eP.inverse ⋙ Opens.map r.base ⋙ eQ.functor) rZ.geometric rfl]
    rfl
  change (commute.inv.app (UKQ.obj (SmallRing Q))).hom.app U'
      (((εP.geometric.R.map (η.geometric.adj.homEquiv (UKP.obj (SmallRing P)) (UKQ.obj (SmallRing Q))
        ((RingedToposMorphism.underlyingInverseImageIdentification η.geometric).hom.app (SmallRing P) ≫
          UKQ.map η.structureMap))).hom.app U')
        (((εP.geometric.adj.homEquiv (UJP.obj RP) (UKP.obj (SmallRing P))
          ((RingedToposMorphism.underlyingInverseImageIdentification εP.geometric).hom.app RP ≫
            UKP.map εP.structureMap)).hom.app U') (ULift.up x))) =
    ((εQ.geometric.adj.homEquiv (UJQ.obj RQ) (UKQ.obj (SmallRing Q))
      ((RingedToposMorphism.underlyingInverseImageIdentification εQ.geometric).hom.app RQ ≫
        UKQ.map εQ.structureMap)).hom.app W')
      (((rZ.geometric.adj.homEquiv (UJP.obj RP) (UJQ.obj RQ)
        ((RingedToposMorphism.underlyingInverseImageIdentification rZ.geometric).hom.app RP ≫
          UJQ.map rZ.structureMap)).hom.app U') (ULift.up x)) at hval
  rw [hrZ_eval, hagr εQ W' (ULift.up (r.app U x)), hagr εP U' (ULift.up x)] at hval
  have hη_eq :
      (εP.geometric.R.map (η.geometric.adj.homEquiv (UKP.obj (SmallRing P)) (UKQ.obj (SmallRing Q))
        ((RingedToposMorphism.underlyingInverseImageIdentification η.geometric).hom.app (SmallRing P) ≫
          UKQ.map η.structureMap))).hom.app U'
        (ringMapP.hom.app U' (ULift.up x)) =
      (εP.geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη)).hom.app U'
        (ringMapP.hom.app U' (ULift.up x)) :=
    hagr η _ (ringMapP.hom.app U' (ULift.up x))
  rw [hη_eq] at hval
  exact hval

set_option backward.isDefEq.respectTransparency false in
private theorem rZ_map_mod_app {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens)
    {F G : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1)}
    (f : F ⟶ G)
    (z : F.val.obj (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U)))) :
    (f.val.app (op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U)))) z =
    ((zariskiLiftedRingedToposMorphism.{u, u + 1} r).geometric.R.map
      ((SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).map f)).hom.app
      (op (AsSmall.equiv.functor.obj U)) z := rfl

set_option cleanup.letToHave false in
private theorem ordinaryBaseChange_section_chase
    {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens) (x : P.ringCatSheaf.obj.obj (op U))
    (ηP : RingedToposMorphism (SmallRing P) (SmallRing Q))
    (commute : ((zariskiLiftedRingedToposMorphism.{u, u + 1} r).comp (ε Q)).geometric.R ≅
      ((ε P).comp ηP).geometric.R)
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
    (εQTypes : Sheaf.moduleDirectImage (ε Q) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε Q).geometric.R)
    {M₁ M₁' Ω₁ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))}
    {M₂ Ω₂ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))}
    (g : M₁' ⟶ M₁) (γ₁ : M₁' ⟶ Ω₁) (γ₂ : M₂ ⟶ Ω₂)
    {m : M₁ ⟶ (Sheaf.moduleDirectImage ηP).obj M₂}
    {m' : M₁' ⟶ (Sheaf.moduleDirectImage ηP).obj M₂}
    (diffMap : Ω₁ ⟶ (Sheaf.moduleDirectImage ηP).obj Ω₂)
    (d₂_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q) ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₂)
    (x₀ : ((Sheaf.moduleDirectImage (ε P)).obj M₁).val.obj (op (AsSmall.equiv.functor.obj U)))
    (x₀' : ((Sheaf.moduleDirectImage (ε P)).obj M₁').val.obj (op (AsSmall.equiv.functor.obj U)))
    (hx₀ : x₀ = ((Sheaf.moduleDirectImage (ε P)).map g).val.app (op (AsSmall.equiv.functor.obj U)) x₀')
    (hm' : m' = g ≫ m)
    (hm₀ : m' ≫ (Sheaf.moduleDirectImage ηP).map γ₂ = γ₁ ≫ diffMap)
    (hdiff_x :
      let U' := op (AsSmall.equiv.functor.obj U)
      let TP := SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})
      let ringMapP :=
        (RingedToposMorphism.ringedInverseDirectAdjunction (ε P).geometric).homEquiv _ _
          (ε P).structureMap
      let rRingη :=
        (RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _ ηP.structureMap
      ((ε P).geometric.R.map (ηTypes.hom.app Ω₂)).hom.app U'
          (((ε P).geometric.R.map (TP.map diffMap)).hom.app U'
            ((εPTypes.hom.app Ω₁).hom.app U'
              (((Sheaf.moduleDirectImage (ε P)).map γ₁).val.app U' x₀'))) =
        (((ε P).comp ηP).geometric.R.map d₂_sh).hom.app U'
          (((ε P).geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη)).hom.app U'
            (ringMapP.hom.app U' (ULift.up x))))
    (hring :
      let U' := op (AsSmall.equiv.functor.obj U)
      let W' := op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U))
      let ringMapP :=
        (RingedToposMorphism.ringedInverseDirectAdjunction (ε P).geometric).homEquiv _ _
          (ε P).structureMap
      let ringMapQ :=
        (RingedToposMorphism.ringedInverseDirectAdjunction (ε Q).geometric).homEquiv _ _
          (ε Q).structureMap
      let rRingη :=
        (RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _ ηP.structureMap
      let SQ := (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q)
      (commute.inv.app SQ).hom.app U'
          (((ε P).geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη)).hom.app U'
            (ringMapP.hom.app U' (ULift.up x))) =
        ringMapQ.hom.app W' (ULift.up (r.app U x))) :
    let U' := op (AsSmall.equiv.functor.obj U)
    let W' := op (AsSmall.equiv.functor.obj ((Opens.map r.base).obj U))
    let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
    let TP := SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let TQ := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let TQZ := SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let ringMapQ :=
      (RingedToposMorphism.ringedInverseDirectAdjunction (ε Q).geometric).homEquiv _ _
        (ε Q).structureMap
    let x₄ := (rZ.geometric.R.map (εQTypes.inv.app M₂)).hom.app U'
      ((commute.inv.app (TQ.obj M₂)).hom.app U'
        (((ε P).geometric.R.map (ηTypes.hom.app M₂)).hom.app U'
          (((ε P).geometric.R.map (TP.map m)).hom.app U'
            ((εPTypes.hom.app M₁).hom.app U' x₀))))
    (rZ.geometric.R.map (TQZ.map ((Sheaf.moduleDirectImage (ε Q)).map γ₂))).hom.app U' x₄ =
      (rZ.geometric.R.map (εQTypes.inv.app Ω₂)).hom.app U'
        (((rZ.comp (ε Q)).geometric.R.map d₂_sh).hom.app U'
          (ringMapQ.hom.app W' (ULift.up (r.app U x)))) := by
  intro U' W' rZ TP TQ TQZ ringMapQ x₄
  let ringMapP :=
    (RingedToposMorphism.ringedInverseDirectAdjunction (ε P).geometric).homEquiv _ _
      (ε P).structureMap
  let rRingη :=
    (RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _ ηP.structureMap
  let y₀ := (εPTypes.hom.app M₁').hom.app U' x₀'
  let y₁ := ((ε P).geometric.R.map (TP.map m')).hom.app U' y₀
  let y₂ := ((ε P).geometric.R.map (ηTypes.hom.app M₂)).hom.app U' y₁
  let y₃ := (commute.inv.app (TQ.obj M₂)).hom.app U' y₂
  let z₀ := ringMapP.hom.app U' (ULift.up x)
  let z₁ := ((ε P).geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη)).hom.app U' z₀
  have hcomp_src :
      (((ε P).geometric.R.map (TP.map m)).hom.app U' ((εPTypes.hom.app M₁).hom.app U' x₀)) = y₁ := by
    dsimp only [y₁, y₀]
    subst hm'
    rw [TP.map_comp, (ε P).geometric.R.map_comp]
    refine congrArg (((ε P).geometric.R.map (TP.map m)).hom.app U') ?_
    rw [hx₀]
    exact congrArg (fun f => f.hom.app U' x₀') (εPTypes.hom.naturality g)
  have hstep1 :
      (rZ.geometric.R.map (TQZ.map ((Sheaf.moduleDirectImage (ε Q)).map γ₂))).hom.app U' x₄ =
      (rZ.geometric.R.map (εQTypes.inv.app Ω₂)).hom.app U'
        ((rZ.geometric.R.map ((ε Q).geometric.R.map (TQ.map γ₂))).hom.app U' y₃) := by
    have hx₄ : x₄ = (rZ.geometric.R.map (εQTypes.inv.app M₂)).hom.app U' y₃ :=
      congrArg ((rZ.geometric.R.map (εQTypes.inv.app M₂)).hom.app U')
        (congrArg ((commute.inv.app (TQ.obj M₂)).hom.app U')
          (congrArg (((ε P).geometric.R.map (ηTypes.hom.app M₂)).hom.app U') hcomp_src))
    refine (congrArg ((rZ.geometric.R.map
      (TQZ.map ((Sheaf.moduleDirectImage (ε Q)).map γ₂))).hom.app U') hx₄).trans ?_
    have hnatQ := congrArg (rZ.geometric.R.map) (εQTypes.inv.naturality γ₂)
    rw [rZ.geometric.R.map_comp, rZ.geometric.R.map_comp] at hnatQ
    exact (congrArg (fun f => f.hom.app U' y₃) hnatQ).symm
  have hstep2 :
      (rZ.geometric.R.map ((ε Q).geometric.R.map (TQ.map γ₂))).hom.app U' y₃ =
      (commute.inv.app (TQ.obj Ω₂)).hom.app U'
        ((((ε P).comp ηP).geometric.R.map (TQ.map γ₂)).hom.app U' y₂) :=
    (congrArg (fun f => f.hom.app U' y₂) (commute.inv.naturality (TQ.map γ₂))).symm
  have hstep3 :
      (((ε P).comp ηP).geometric.R.map (TQ.map γ₂)).hom.app U' y₂ =
      (((ε P).comp ηP).geometric.R.map d₂_sh).hom.app U' z₁ := by
    have hη_nat := congrArg (fun f => ((ε P).geometric.R.map f).hom.app U' y₁)
      (ηTypes.hom.naturality γ₂)
    refine hη_nat.symm.trans ?_
    have hcomp_m :
        ((ε P).geometric.R.map (TP.map ((Sheaf.moduleDirectImage ηP).map γ₂))).hom.app U' y₁ =
        ((ε P).geometric.R.map (TP.map (γ₁ ≫ diffMap))).hom.app U' y₀ := by
      have h1 : TP.map m' ≫ TP.map ((Sheaf.moduleDirectImage ηP).map γ₂) =
          TP.map (γ₁ ≫ diffMap) := by
        rw [← TP.map_comp]
        exact congrArg TP.map hm₀
      exact congrArg (fun f => ((ε P).geometric.R.map f).hom.app U' y₀) h1
    refine (congrArg (((ε P).geometric.R.map (ηTypes.hom.app Ω₂)).hom.app U') hcomp_m).trans ?_
    rw [TP.map_comp, (ε P).geometric.R.map_comp]
    have hεP_nat := congrArg (fun f => f.hom.app U' x₀') (εPTypes.hom.naturality γ₁)
    refine (congrArg (fun z =>
      ((ε P).geometric.R.map (ηTypes.hom.app Ω₂)).hom.app U'
        (((ε P).geometric.R.map (TP.map diffMap)).hom.app U' z)) hεP_nat.symm).trans ?_
    exact hdiff_x
  have hstep4 :
      (commute.inv.app (TQ.obj Ω₂)).hom.app U'
        ((((ε P).comp ηP).geometric.R.map d₂_sh).hom.app U' z₁) =
      ((rZ.comp (ε Q)).geometric.R.map d₂_sh).hom.app U'
        ((commute.inv.app ((sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q))).hom.app U' z₁) :=
    congrArg (fun f => f.hom.app U' z₁) (commute.inv.naturality d₂_sh)
  exact hstep1.trans (congrArg ((rZ.geometric.R.map (εQTypes.inv.app Ω₂)).hom.app U')
    (hstep2.trans ((congrArg ((commute.inv.app (TQ.obj Ω₂)).hom.app U') hstep3).trans
      (hstep4.trans (congrArg (((rZ.comp (ε Q)).geometric.R.map d₂_sh).hom.app U') hring)))))

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Section chase finishing the degree-zero base change comparison: the adjoint of
`e : r* Ω ⟶ B` sends `y` to `dy` once the section-level compatibilities hold. -/
theorem ordinarySchemeDegreeZeroModel_baseChange_finish
    {P Q : Scheme.{u}} (r : Q ⟶ P) (U : P.Opens) (x : P.ringCatSheaf.obj.obj (op U))
    (ηP : RingedToposMorphism (SmallRing P) (SmallRing Q))
    (commute : ((zariskiLiftedRingedToposMorphism.{u, u + 1} r).comp (ε Q)).geometric.R ≅
      ((ε P).comp ηP).geometric.R)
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
    (εQTypes : Sheaf.moduleDirectImage (ε Q) ⋙
      (SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} Q).1) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ≅
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})) ⋙ (ε Q).geometric.R)
    {M₁ M₁' Ω₁ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P))}
    {M₂ Ω₂ : SheafOfModules.{u + 1} (ringCatSheaf (SmallRing Q))}
    {Ω : P.Modules} {B : Q.Modules}
    (model : uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf P M₁)
    (b : uliftModulePresheaf.{u + 1} Q.ringCatSheaf.obj B.val ≅
      schemeEtaleZariskiModulePresheaf Q M₂)
    (g : M₁' ⟶ M₁) (γ₁ : M₁' ⟶ Ω₁) (γ₂ : M₂ ⟶ Ω₂) [IsIso γ₂]
    {m₁ : M₁ ⟶ (Sheaf.moduleDirectImage ηP).obj M₂}
    {m₂ : M₁' ⟶ (Sheaf.moduleDirectImage ηP).obj M₂}
    (diffMap : Ω₁ ⟶ (Sheaf.moduleDirectImage ηP).obj Ω₂)
    (d₂_sh : (sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q) ⟶
      (SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
        sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj Ω₂)
    (e : (Scheme.Modules.pullback r).obj Ω ⟶ B)
    (y : Ω.val.obj (op U))
    (x₀' : (schemeEtaleZariskiModulePresheaf P M₁').obj (op U))
    (dy : B.val.obj (op ((Opens.map r.base).obj U))) :
    let rZ := zariskiLiftedRingedToposMorphism.{u, u + 1} r
    let TP := SheafOfModules.toSheaf (ringCatSheaf (SmallRing P)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let TQ := SheafOfModules.toSheaf (ringCatSheaf (SmallRing Q)) ⋙
      sheafCompose _ (forget AddCommGrpCat.{u + 1})
    let W := (Opens.map r.base).obj U
    let U' := op (AsSmall.equiv.functor.obj U)
    let W' := op (AsSmall.equiv.functor.obj W)
    let ringMapP :=
      (RingedToposMorphism.ringedInverseDirectAdjunction (ε P).geometric).homEquiv _ _
        (ε P).structureMap
    let ringMapQ :=
      (RingedToposMorphism.ringedInverseDirectAdjunction (ε Q).geometric).homEquiv _ _
        (ε Q).structureMap
    let rRingη :=
      (RingedToposMorphism.ringedInverseDirectAdjunction ηP.geometric).homEquiv _ _ ηP.structureMap
    (ULift.up (((Scheme.Modules.pullbackPushforwardAdjunction r).homEquiv _ _ e).app U y) =
      b.inv.app (op W)
        ((rZ.geometric.R.map (εQTypes.inv.app M₂)).hom.app U'
          ((commute.inv.app (TQ.obj M₂)).hom.app U'
            (((ε P).geometric.R.map (ηTypes.hom.app M₂)).hom.app U'
              (((ε P).geometric.R.map (TP.map m₁)).hom.app U'
                ((εPTypes.app M₁).hom.hom.app U' (model.hom.app (op U) (ULift.up y)))))))) →
    (model.hom.app (op U) (ULift.up y) =
      (schemeEtaleZariskiModulePresheafMap g).choose.app (op U) x₀') →
    (m₂ = g ≫ m₁) →
    (m₂ ≫ (Sheaf.moduleDirectImage ηP).map γ₂ = γ₁ ≫ diffMap) →
    (((ε P).geometric.R.map (ηTypes.hom.app Ω₂)).hom.app U'
        (((ε P).geometric.R.map (TP.map diffMap)).hom.app U'
          ((εPTypes.hom.app Ω₁).hom.app U'
            (((Sheaf.moduleDirectImage (ε P)).map γ₁).val.app U' x₀'))) =
      (((ε P).comp ηP).geometric.R.map d₂_sh).hom.app U'
        (((ε P).geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη)).hom.app U'
          (ringMapP.hom.app U' (ULift.up x)))) →
    ((commute.inv.app ((sheafCompose _ (forget CommRingCat.{u + 1})).obj (SmallRing Q))).hom.app U'
        (((ε P).geometric.R.map ((sheafCompose _ (forget CommRingCat.{u + 1})).map rRingη)).hom.app U'
          (ringMapP.hom.app U' (ULift.up x))) =
      ringMapQ.hom.app W' (ULift.up (r.app U x))) →
    ((((Sheaf.moduleDirectImage (ε Q)).map γ₂).val.app W') (b.hom.app (op W) (ULift.up dy)) =
      (rZ.geometric.R.map (εQTypes.inv.app Ω₂)).hom.app U'
        (((rZ.comp (ε Q)).geometric.R.map d₂_sh).hom.app U'
          (ringMapQ.hom.app W' (ULift.up (r.app U x))))) →
    e.app (r ⁻¹ᵁ U) (r.pullbackSections Ω U y) = dy := by
  intro rZ TP TQ W U' W' ringMapP ringMapQ rRingη
    he hy hm₂_eq hm₂_comm hdiff_x hring hbW
  let FQ := Sheaf.moduleDirectImage (ε Q)
  have : IsIso (FQ.map γ₂) := inferInstance
  rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply]
  apply ULift.up_inj.mp
  have hb_inj : Function.Injective (b.hom.app (op W)) := by
    intro u v huv
    have h := congrArg (b.inv.app (op W)) huv
    simpa only [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, b.hom_inv_id,
      PresheafOfModules.id_app, ConcreteCategory.id_apply] using h
  have hγ₂_inj : Function.Injective ((FQ.map γ₂).val.app W') := by
    intro u v huv
    have h := congrArg ((inv (FQ.map γ₂)).val.app W') huv
    have hcancel : (FQ.map γ₂ ≫ inv (FQ.map γ₂)).val.app W' = 𝟙 _ := by
      rw [IsIso.hom_inv_id]; rfl
    have hu : ((inv (FQ.map γ₂)).val.app W') (((FQ.map γ₂).val.app W') u) = u := by
      have := congrArg (fun f => f u) hcancel
      simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
    have hv : ((inv (FQ.map γ₂)).val.app W') (((FQ.map γ₂).val.app W') v) = v := by
      have := congrArg (fun f => f v) hcancel
      simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using this
    exact hu.symm.trans (h.trans hv)
  apply hb_inj
  apply hγ₂_inj
  have hbb : ∀ z, b.hom.app (op W) (b.inv.app (op W) z) = z := by
    intro z
    rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, b.inv_hom_id,
      PresheafOfModules.id_app, ConcreteCategory.id_apply]
  have hx₀ : (model.hom.app (op U) (ULift.up y) :
      ((Sheaf.moduleDirectImage (ε P)).obj M₁).val.obj U') =
      ((Sheaf.moduleDirectImage (ε P)).map g).val.app U' x₀' :=
    hy.trans ((schemeEtaleZariskiModulePresheafMap g).choose_spec U x₀')
  refine (congrArg (fun z => ((FQ.map γ₂).val.app W') (b.hom.app (op W) z)) he).trans ?_
  refine (congrArg ((FQ.map γ₂).val.app W') (hbb _)).trans ?_
  refine (rZ_map_mod_app r U (FQ.map γ₂) _).trans ?_
  refine (ordinaryBaseChange_section_chase r U x ηP commute ηTypes εPTypes εQTypes g γ₁ γ₂
    diffMap d₂_sh (model.hom.app (op U) (ULift.up y)) x₀' hx₀ hm₂_eq hm₂_comm hdiff_x hring).trans ?_
  exact hbW.symm

end HodgeAtoms.Stack
