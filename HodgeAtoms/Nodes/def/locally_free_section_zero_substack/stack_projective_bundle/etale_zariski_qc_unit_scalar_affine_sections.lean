module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.module_pullback_comp_unit_bijective_of_factors
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_comp_affine_terminal
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.open_immersion_etale_zariski_unit_bijective
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.module_pullback_direct_image_unit_bijective_of_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_geometric_affine_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_pullback_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.LocalComparisonPseudonaturalProofRightAdjoint

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u w

/-- In a commuting square of adjunctions `α : L_P ⋙ L_E ≅ L_Z ⋙ L_T` starting
from `SheafOfModules R`, bijectivity on sections over `X` of `adj_Z.unit`,
`R_Z.map adj_T.unit`, and `R_P.map adj_E.unit` implies bijectivity on sections
over `X` of `adj_P.unit`. -/
private theorem adjSquareFirstUnitBijectiveAux
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    {𝒟₂ 𝒟₃ 𝒟₄ : Type*} [Category.{w} 𝒟₂] [Category.{w} 𝒟₃] [Category.{w} 𝒟₄]
    {L_P : SheafOfModules.{w} R ⥤ 𝒟₂} {R_P : 𝒟₂ ⥤ SheafOfModules.{w} R}
    {L_E : 𝒟₂ ⥤ 𝒟₄} {R_E : 𝒟₄ ⥤ 𝒟₂}
    {L_Z : SheafOfModules.{w} R ⥤ 𝒟₃} {R_Z : 𝒟₃ ⥤ SheafOfModules.{w} R}
    {L_T : 𝒟₃ ⥤ 𝒟₄} {R_T : 𝒟₄ ⥤ 𝒟₃}
    (adj_P : L_P ⊣ R_P) (adj_E : L_E ⊣ R_E)
    (adj_Z : L_Z ⊣ R_Z) (adj_T : L_T ⊣ R_T)
    (α : L_P ⋙ L_E ≅ L_Z ⋙ L_T)
    (M : SheafOfModules.{w} R) (X : C)
    (hZ : Function.Bijective ((adj_Z.unit.app M).val.app (op X)))
    (hRT : Function.Bijective ((R_Z.map (adj_T.unit.app (L_Z.obj M))).val.app (op X)))
    (hRE : Function.Bijective ((R_P.map (adj_E.unit.app (L_P.obj M))).val.app (op X))) :
    Function.Bijective ((adj_P.unit.app M).val.app (op X)) := by
  have hZT : Function.Bijective (((adj_Z.comp adj_T).unit.app M).val.app (op X)) := by
    have hfn :
        (((adj_Z.comp adj_T).unit.app M).val.app (op X) : _ → _) =
        ((R_Z.map (adj_T.unit.app (L_Z.obj M))).val.app (op X) : _ → _) ∘
          ((adj_Z.unit.app M).val.app (op X) : _ → _) := by
      rw [Adjunction.comp_unit_app]
      funext x
      rfl
    rw [hfn]
    exact hRT.comp hZ
  have hPE : Function.Bijective (((adj_P.comp adj_E).unit.app M).val.app (op X)) := by
    have hcomm :=
      Stacks.Mates.unit_comp_conjugateIsoEquiv_inv_app (adj_Z.comp adj_T) (adj_P.comp adj_E) α M
    have hval := congrArg (fun g => (g.val.app (op X) : _ → _)) hcomm
    have hR : Function.Bijective (((R_T ⋙ R_Z).map (α.inv.app M)).val.app (op X)) :=
      (ConcreteCategory.isIso_iff_bijective _).mp
        ((SheafOfModules.evaluation R (op X)).map_isIso ((R_T ⋙ R_Z).map (α.inv.app M)))
    have hconj : Function.Bijective
        (((conjugateIsoEquiv (adj_Z.comp adj_T) (adj_P.comp adj_E) α).inv.app
          ((L_P ⋙ L_E).obj M)).val.app (op X)) :=
      (ConcreteCategory.isIso_iff_bijective _).mp
        ((SheafOfModules.evaluation R (op X)).map_isIso
          ((conjugateIsoEquiv (adj_Z.comp adj_T) (adj_P.comp adj_E) α).inv.app
            ((L_P ⋙ L_E).obj M)))
    have hcomp : Function.Bijective
        (((conjugateIsoEquiv (adj_Z.comp adj_T) (adj_P.comp adj_E) α).inv.app
            ((L_P ⋙ L_E).obj M)).val.app (op X) ∘
          (((adj_P.comp adj_E).unit.app M).val.app (op X) : _ → _)) := by
      change Function.Bijective
        ((((adj_P.comp adj_E).unit.app M ≫
          (conjugateIsoEquiv (adj_Z.comp adj_T) (adj_P.comp adj_E) α).inv.app
            ((L_P ⋙ L_E).obj M)).val.app (op X)) : _ → _)
      rw [hval]
      exact hR.comp hZT
    exact (Function.Bijective.of_comp_iff' hconj _).mp hcomp
  have hPE_fn :
      (((adj_P.comp adj_E).unit.app M).val.app (op X) : _ → _) =
      ((R_P.map (adj_E.unit.app (L_P.obj M))).val.app (op X) : _ → _) ∘
        ((adj_P.unit.app M).val.app (op X) : _ → _) := by
    rw [Adjunction.comp_unit_app]
    funext x
    rfl
  rw [hPE_fn] at hPE
  exact (Function.Bijective.of_comp_iff' hRE _).mp hPE

/-- Abstract converse to `modulePullbackDirectImageUnitBijectiveOfComp` and
`modulePullbackCompUnitBijectiveOfFactors`: if the module pullback–direct image
adjunction unit and the geometric inverse-image/direct-image adjunction unit of
a ringed-topos morphism `φ` are both bijective on sections over `X`, then the
direct image of the scalar-extension adjunction unit is bijective on sections
over `X`. -/
private theorem modulePullbackScalarUnitBijectiveOfDirectImageAux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) (M : SheafOfModules.{w} (ringCatSheaf R))
    {X : C}
    (hdir : Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction R S φ).unit.app M).val.app (op X)))
    (hgeo : Function.Bijective
      (((Sheaf.moduleInverseImageDirectImageAdjunction φ).unit.app M).val.app (op X))) :
    Function.Bijective
      (((Sheaf.moduleDirectImage
          { geometric := φ.geometric, structureMap := 𝟙 _ }).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{w}
          (Sheaf.modulePullbackRingMap φ)).unit.app
          ((Sheaf.moduleInverseImage φ.geometric R).obj M))).val.app (op X)) := by
  have hgen : ∀ {A B Cmod : SheafOfModules.{w} (ringCatSheaf R)}
      (f : A ⟶ B) (e : B = Cmod),
      Function.Bijective ((f ≫ eqToHom e).val.app (op X)) →
      Function.Bijective (f.val.app (op X)) := by
    intro A B Cmod f e hf
    subst e
    simpa only [eqToHom_refl, Category.comp_id] using hf
  have hdir' : Function.Bijective
      ((Sheaf.modulePullbackDirectImageUnitApp R S φ M).val.app (op X)) := hdir
  rw [Sheaf.modulePullbackDirectImageUnitApp_eq] at hdir'
  have hcomp : Function.Bijective
      (((Sheaf.modulePullbackCompAdjunction R S φ).unit.app M).val.app (op X)) :=
    hgen _ _ hdir'
  have hcomp' : Function.Bijective
      ((((Sheaf.moduleDirectImage
            { geometric := φ.geometric, structureMap := 𝟙 _ }).map
          ((SheafOfModules.pullbackPushforwardAdjunction.{w}
            (Sheaf.modulePullbackRingMap φ)).unit.app
            ((Sheaf.moduleInverseImage φ.geometric R).obj M))).val.app (op X) : _ → _) ∘
        (((Sheaf.moduleInverseImageDirectImageAdjunction φ).unit.app M).val.app (op X) : _ → _)) :=
    hcomp
  exact (Function.Bijective.of_comp_iff _ hgeo).mp hcomp'

/-- Pushing forward a map of modules along the lifted Zariski open immersion
`U.ι` evaluates on sections over `U` to the map on global sections over
`U.toScheme`. -/
private theorem zariskiLiftedDirectImageBijectiveAux (P : Scheme.{u}) (U : P.Opens)
    {A B : SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} U.toScheme).1)}
    (g : A ⟶ B)
    (hg : Function.Bijective
      (g.val.app (op (AsSmall.equiv.functor.obj (⊤ : U.toScheme.Opens))))) :
    Function.Bijective
      (((Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} U.ι)).map g).val.app
        (op (AsSmall.equiv.functor.obj U))) := by
  let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} U.ι
  have hpre : (TopologicalSpace.Opens.map U.ι.base).obj U = (⊤ : U.toScheme.Opens) := by
    ext x
    exact ⟨fun _ => trivial, fun _ => x.2⟩
  have heq : AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map U.ι.base).obj U) =
      AsSmall.equiv.functor.obj (⊤ : U.toScheme.Opens) :=
    congrArg AsSmall.equiv.functor.obj hpre
  have hg' : Function.Bijective
      (g.val.app (op (AsSmall.equiv.functor.obj ((TopologicalSpace.Opens.map U.ι.base).obj U)))) := by
    rw [heq]
    exact hg
  have hfn :
      ((((Sheaf.moduleDirectImage fZ).map g).val.app
        (op (AsSmall.equiv.functor.obj U))).hom : _ → _) =
      ((g.val.app (op (AsSmall.equiv.functor.obj
        ((TopologicalSpace.Opens.map U.ι.base).obj U)))).hom : _ → _) := by
    funext t
    exact Sheaf.moduleDirectImage_map_app fZ g (op (AsSmall.equiv.functor.obj U)) t
  exact hfn.symm ▸ hg'

/-- Evaluating the module direct image along `etaleZariskiRingedToposMorphism P`
at an open `U` agrees with evaluation at the étale chart `G.obj U`. -/
private theorem etaleZariskiDirectImageBijectiveOfChartAux (P : Scheme.{u}) (U : P.Opens)
    {A B : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))}
    (g : A ⟶ B)
    (hg : Function.Bijective (g.val.app
      (op ((zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
        (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object.v)
        (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj U)))) :
    Function.Bijective
      (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map g).val.app
        (op (AsSmall.equiv.functor.obj U))) := by
  let φ := etaleZariskiRingedToposMorphism P
  have hfn :
      ((((Sheaf.moduleDirectImage φ).map g).val.app
        (op (AsSmall.equiv.functor.obj U))).hom : _ → _) =
      ((g.val.app (op ((zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
        (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object.v)
        (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj U))).hom :
        _ → _) := by
    funext t
    exact Sheaf.moduleDirectImage_map_app φ g (op (AsSmall.equiv.functor.obj U)) t
  exact hfn.symm ▸ hg

section EtaleZariskiAffineScalarUnit

attribute [local irreducible] SheafOfModules.pullback SheafOfModules.pushforward
  Sheaf.moduleDirectImage Sheaf.moduleInverseImage

/-- Abstract ringed-topos square version of `adjSquareFirstUnitBijectiveAux`:
given a 2-isomorphism `a : fZ.comp εT ≅ φ.comp fE` of ringed-topos morphisms,
bijectivity on sections over `X` of the `fZ`-unit, `fZ_*` of the `εT`-unit,
and `φ_*` of the `fE`-unit implies bijectivity on sections over `X` of the
`φ`-unit. -/
private theorem ringedSquareFirstUnitBijectiveAux
    {C₁ C₂ C₃ C₄ : Type w}
    [Category.{w} C₁] [Category.{w} C₂] [Category.{w} C₃] [Category.{w} C₄]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {J₃ : GrothendieckTopology C₃} {J₄ : GrothendieckTopology C₄}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J₄.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J₂ AddCommGrpCat.{w}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₃ AddCommGrpCat.{w}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify J₄ AddCommGrpCat.{w}] [J₄.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R₁ : Sheaf J₁ CommRingCat.{w}} {R₂ : Sheaf J₂ CommRingCat.{w}}
    {R₃ : Sheaf J₃ CommRingCat.{w}} {R₄ : Sheaf J₄ CommRingCat.{w}}
    (φ : RingedToposMorphism R₁ R₂) (fE : RingedToposMorphism R₂ R₄)
    (fZ : RingedToposMorphism R₁ R₃) (εT : RingedToposMorphism R₃ R₄)
    (a : RingedToposMorphism.Iso (RingedToposMorphism.comp fZ εT)
      (RingedToposMorphism.comp φ fE))
    (M : SheafOfModules.{w} (ringCatSheaf R₁)) (X : C₁)
    (hZ : Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction R₁ R₃ fZ).unit.app M).val.app (op X)))
    (hRT : Function.Bijective
      (((Sheaf.moduleDirectImage fZ).map
        ((Sheaf.modulePullbackDirectImageAdjunction R₃ R₄ εT).unit.app
          ((Sheaf.modulePullback R₁ R₃ fZ).obj M))).val.app (op X)))
    (hRE : Function.Bijective
      (((Sheaf.moduleDirectImage φ).map
        ((Sheaf.modulePullbackDirectImageAdjunction R₂ R₄ fE).unit.app
          ((Sheaf.modulePullback R₁ R₂ φ).obj M))).val.app (op X))) :
    Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction R₁ R₂ φ).unit.app M).val.app (op X)) :=
  adjSquareFirstUnitBijectiveAux
    (Sheaf.modulePullbackDirectImageAdjunction R₁ R₂ φ)
    (Sheaf.modulePullbackDirectImageAdjunction R₂ R₄ fE)
    (Sheaf.modulePullbackDirectImageAdjunction R₁ R₃ fZ)
    (Sheaf.modulePullbackDirectImageAdjunction R₃ R₄ εT)
    ((Sheaf.modulePullbackCompIso.{w} φ fE).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{w} a).symm ≪≫
      Sheaf.modulePullbackCompIso.{w} fZ εT)
    M X hZ hRT hRE

/-- For an affine open `U` of `P` and a quasi-coherent module `M` on `P_Zar`,
the direct image along `U.ι` of the étale-to-Zariski module pullback–direct
image unit on `U` applied to `U.ι^* M` is bijective on sections over `U`. -/
private theorem etaleZariskiAffinePullbackTerminalDirUnitAux (P : Scheme.{u})
    (U : P.Opens) (hU : IsAffine U.toScheme)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M) :
    let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} U.ι
    let εT := etaleZariskiRingedToposMorphism U.toScheme
    Function.Bijective
      (((Sheaf.moduleDirectImage fZ).map
          ((Sheaf.modulePullbackDirectImageAdjunction
              (zariskiLiftedCommRingSheaf.{u, u + 1} U.toScheme).1
              (structureSheafCommRing (schemeStack U.toScheme).toSchPseudofunctor)
              εT).unit.app ((Sheaf.modulePullback.{u + 1} _ _ fZ).obj M))).val.app
        (op (AsSmall.equiv.functor.obj U))) := by
  let fZ := zariskiLiftedRingedToposMorphism.{u, u + 1} U.ι
  let εT := etaleZariskiRingedToposMorphism U.toScheme
  have hM' : SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} U.toScheme).1)
      ((Sheaf.modulePullback.{u + 1} _ _ fZ).obj M) :=
    zariskiLiftedPullback_isQuasicoherent U.ι hM
  have hT_comp := etaleZariskiQcUnitCompAffineTerminal U.toScheme hU
    ((Sheaf.modulePullback.{u + 1} _ _ fZ).obj M) hM'
  have hT_dir : Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction
          (zariskiLiftedCommRingSheaf.{u, u + 1} U.toScheme).1
          (structureSheafCommRing (schemeStack U.toScheme).toSchPseudofunctor)
          εT).unit.app ((Sheaf.modulePullback.{u + 1} _ _ fZ).obj M)).val.app
        (op (AsSmall.equiv.functor.obj (⊤ : U.toScheme.Opens)))) :=
    Sheaf.modulePullbackDirectImageUnitBijectiveOfComp _ _ εT _ hT_comp
  exact zariskiLiftedDirectImageBijectiveAux P U _ hT_dir

/-- Over an affine open `U` of a scheme `P`, the module pullback–direct image
adjunction unit of `etaleZariskiRingedToposMorphism P` at a quasi-coherent
module `M` is bijective on sections over `U`. -/
private theorem etaleZariskiAffineDirectUnitBijectiveAux (P : Scheme.{u})
    (U : P.Opens) (hU : IsAffine U.toScheme)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M) :
    Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction
          (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
          (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
          (etaleZariskiRingedToposMorphism P)).unit.app M).val.app
        (op (AsSmall.equiv.functor.obj U))) := by
  obtain ⟨a, _⟩ := schemeEtaleZariskiRingedSquare U.ι
  exact ringedSquareFirstUnitBijectiveAux _ _ _ _ a M (AsSmall.equiv.functor.obj U)
    ((openImmersionEtaleZariskiUnitBijective P U).1 M)
    (etaleZariskiAffinePullbackTerminalDirUnitAux P U hU M hM)
    (etaleZariskiDirectImageBijectiveOfChartAux P U _
      ((openImmersionEtaleZariskiUnitBijective P U).2 _))

/-- Over an affine open, the scalar-extension factor of the unit at a
quasi-coherent module for `etaleZariskiRingedToposMorphism` is bijective on
sections: extending scalars along the structure-sheaf comparison, which is an
isomorphism over the affine étale object corresponding to `U`, does not change
sections there for the inverse image of a quasi-coherent module. -/
@[blueprint "etale_zariski_qc_unit_scalar_affine_sections"]
theorem etaleZariskiQcUnitScalarAffineSections (P : Scheme.{u}) (U : P.Opens)
    (hU : IsAffine U.toScheme)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M) :
    Function.Bijective
      (((Sheaf.moduleDirectImage
          { geometric := (etaleZariskiRingedToposMorphism P).geometric,
            structureMap := 𝟙 _ }).map
        ((SheafOfModules.pullbackPushforwardAdjunction
          (Sheaf.modulePullbackRingMap (etaleZariskiRingedToposMorphism P))).unit.app
          (((Sheaf.moduleInverseImage (etaleZariskiRingedToposMorphism P).geometric _).obj
            M)))).val.app
        (Opposite.op (AsSmall.equiv.functor.obj U))) :=
  modulePullbackScalarUnitBijectiveOfDirectImageAux
    (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
    (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
    (etaleZariskiRingedToposMorphism P) M
    (etaleZariskiAffineDirectUnitBijectiveAux P U hU M hM)
    (etaleZariskiQcUnitGeometricAffineSections P U hU M hM)

end EtaleZariskiAffineScalarUnit

end HodgeAtoms.SchemeEtaleZariski
