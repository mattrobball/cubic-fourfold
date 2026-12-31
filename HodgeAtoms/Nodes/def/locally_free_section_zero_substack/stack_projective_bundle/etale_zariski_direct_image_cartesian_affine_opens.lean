module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.CartesianRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_affine_sections_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.module_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleQcqsPushforward
import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite
open HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u v1 r

/-- Auxiliary: the ring identifications `Γ(P, W) ≃ O(G(W))` are natural in the
open `W`. -/
private theorem etaleZariskiRingEquiv_naturality_aux (P : Scheme.{u}) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    ∀ {W V : P.Opens} (j : W ⟶ V) (a : Γ(P, V)),
      etaleZariskiRingEquiv P W ((P.presheaf.map j.op).hom a) =
        ((structureSheafCommRing Y).obj.map (G.map j).op).hom
          (etaleZariskiRingEquiv P V a) := by
  intro Y chart G W V j a
  let η := toSheafify (etaleTopology Y) (structurePresheaf Y)
  let j' : (P.restrictFunctor ⋙ Over.forget P).obj W ⟶
      (P.restrictFunctor ⋙ Over.forget P).obj V :=
    (P.restrictFunctor ⋙ Over.forget P).map j
  have stepΓ :
      P.restrictFunctorΓ.inv.app (op W) ((P.presheaf.map j.op).hom a) =
        j'.appTop.hom (P.restrictFunctorΓ.inv.app (op V) a) := by
    have hnat := congrArg (fun g => g.hom a) (P.restrictFunctorΓ.inv.naturality j.op)
    simp only [CommRingCat.comp_apply] at hnat
    exact hnat
  have hφ : (EtaleSiteHom.φ (G.map j).op.unop).hom = yoneda.map j' := by
    exact AlgSpace.ofScheme_map_hom j'
  have hsec : ∀ y : Γ((P.restrictFunctor ⋙ Over.forget P).obj V, ⊤),
      (representedGlobalSectionsEvaluation
          ((P.restrictFunctor ⋙ Over.forget P).obj W)).symm (j'.appTop.hom y) =
        ((structurePresheaf Y).map (G.map j).op).hom
          ((representedGlobalSectionsEvaluation
            ((P.restrictFunctor ⋙ Over.forget P).obj V)).symm y) := by
    intro y
    have htransport :
        globalFunctionsMap (yoneda.map j')
            ((representedGlobalSectionsEvaluation
              ((P.restrictFunctor ⋙ Over.forget P).obj V)).symm y) =
          (representedGlobalSectionsEvaluation
            ((P.restrictFunctor ⋙ Over.forget P).obj W)).symm (j'.appTop.hom y) := by
      apply Subtype.ext
      funext k
      rw [globalFunctionsMap_apply_val]
      change (k.val ≫ j').appTop y = k.val.appTop (j'.appTop y)
      rw [Scheme.Hom.comp_appTop]
      rfl
    exact htransport.symm.trans (by
      rw [structurePresheaf_map_hom, hφ]
      rfl)
  have hθ : ∀ (X : P.Opens) (x : Γ(P, X)),
      etaleZariskiRingEquiv P X x =
        η.app (op (G.obj X))
          ((representedGlobalSectionsEvaluation
            ((P.restrictFunctor ⋙ Over.forget P).obj X)).symm
            (P.restrictFunctorΓ.inv.app (op X) x)) :=
    fun X x => etaleZariskiRingEquiv_apply P X x
  let sV : ↑((structurePresheaf Y).obj (op (G.obj V))) :=
    (representedGlobalSectionsEvaluation
      ((P.restrictFunctor ⋙ Over.forget P).obj V)).symm
      (P.restrictFunctorΓ.inv.app (op V) a)
  have hnat :
      η.app (op (G.obj W)) (((structurePresheaf Y).map (G.map j).op).hom sV) =
        ((structureSheafCommRing Y).obj.map (G.map j).op).hom
          (η.app (op (G.obj V)) sV) := by
    have h := congrArg (fun g => g.hom sV) (η.naturality (G.map j).op)
    simp only [CommRingCat.comp_apply] at h
    exact h
  exact (hθ W _).trans <|
    (congrArg (fun t =>
        η.app (op (G.obj W))
          ((representedGlobalSectionsEvaluation
            ((P.restrictFunctor ⋙ Over.forget P).obj W)).symm t)) stepΓ).trans <|
    (congrArg (η.app (op (G.obj W))) (hsec _)).trans <|
    hnat.trans <|
    congrArg ((structureSheafCommRing Y).obj.map (G.map j).op).hom
      (hθ V a).symm

/-- Auxiliary: lifting a ring element along the identification `Γ(P, W) ≃ O(G(W))`
and acting in the direct image is the étale action of the identified element. -/
private theorem directImage_smul_aux (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (W : P.Opens) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    ∀ (r : ((structureSheafCommRing Y).obj.obj (op (G.obj W))))
      (m : E.val.obj (op (G.obj W))),
      @SMul.smul ((ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1).obj.obj
          (op (AsSmall.equiv.functor.obj W)))
          (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E).val.obj
            (op (AsSmall.equiv.functor.obj W))) _
          (ULift.up ((etaleZariskiRingEquiv P W).symm r)) m =
        @SMul.smul _ (E.val.obj (op (G.obj W))) _
          ((etaleZariskiRingEquiv P W) ((etaleZariskiRingEquiv P W).symm r)) m := by
  intro Y chart G r m
  rw [etaleZariskiRingEquiv_apply P W ((etaleZariskiRingEquiv P W).symm r)]
  exact etaleZariskiDirectImage_smul P E (op (AsSmall.equiv.functor.obj W))
    (ULift.up ((etaleZariskiRingEquiv P W).symm r)) m

/-- Auxiliary: sections of the direct image over an open are the étale sections
over the corresponding chart, additively by the identity. -/
private def directImage_addEquiv_aux (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (W : P.Opens) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    (E.val.obj (op (G.obj W))) ≃+
      ((((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E).val).obj
        (op (AsSmall.equiv.functor.obj W))) := by
  intro Y chart G
  refine ⟨⟨id, id, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro x y
  exact (etaleZariskiDirectImage_add P E (op (AsSmall.equiv.functor.obj W)) x y).symm

/-- Auxiliary: restriction in the direct image, as a linear map over the
larger affine open. -/
private def directImageRestrictionLinearMap_aux (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    {V V' : P.Opens} (hle : V' ≤ V) :
    let M := ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E).val
    let Rl := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
    let X := op (AsSmall.equiv.functor.obj V)
    let Yv := op (AsSmall.equiv.functor.obj V')
    let f := ((AsSmall.equiv.functor.map (homOfLE hle)).op)
    letI : Module (Rl.obj.obj X) (M.obj X) := inferInstance
    letI : Module (Rl.obj.obj X) (M.obj Yv) := Module.compHom _ ((Rl.obj.map f).hom)
    M.obj X →ₗ[Rl.obj.obj X] M.obj Yv := by
  intro M Rl X Yv f
  exact (M.map f).hom

/-- Auxiliary: the module instance of the direct image over the lifted
Zariski ring at an open, as a term. -/
@[instance_reducible]
private def directImageModule_aux (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (W : P.Opens) :
    let M := ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E).val
    let Rl := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
    let Xw := op (AsSmall.equiv.functor.obj W)
    Module (Rl.obj.obj Xw) (M.obj Xw) := by
  intro M Rl Xw
  exact (M.obj Xw).isModule

/-- Auxiliary: the module instance of an étale module over the commutative
ring structure sheaf at a chart, as a term. -/
@[instance_reducible]
private def etaleModule_aux (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (W : P.Opens) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    Module ((structureSheafCommRing Y).obj.obj (op (G.obj W))) (E.val.obj (op (G.obj W))) := by
  intro Y chart G
  exact (E.val.obj (op (G.obj W))).isModule

/-- Auxiliary: restriction of a quasi-coherent étale module between the
charts of two affine opens is a base change. -/
private theorem etaleIsBaseChange_aux
    (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (hE : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) E)
    {V V' : P.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    let i : V' ⟶ V := homOfLE hle
    letI : Algebra ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
        ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) :=
      (((structureSheafCommRing Y).obj.map (G.map i).op).hom).toAlgebra
    letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
        (E.val.obj (op (G.obj V))) := etaleModule_aux P E V
    letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V')))
        (E.val.obj (op (G.obj V'))) := etaleModule_aux P E V'
    letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
        (E.val.obj (op (G.obj V'))) :=
      Module.compHom _ (((structureSheafCommRing Y).obj.map (G.map i).op).hom)
    ∀ [IsScalarTower ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
        ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) (E.val.obj (op (G.obj V')))],
      IsBaseChange (↑((structureSheafCommRing Y).obj.obj (op (G.obj V'))))
        (show E.val.obj (op (G.obj V)) →ₗ[↑((structureSheafCommRing Y).obj.obj (op (G.obj V)))]
          E.val.obj (op (G.obj V')) from (E.val.map (G.map i).op).hom) := by
  intro Y chart G i
  have hH : E.IsQuasicoherent := hE
  have hAff : ∀ W : P.Opens, IsAffineOpen W → IsAffineEtaleObject (G.obj W) := by
    intro W hW
    refine ⟨(P.restrictFunctor ⋙ Over.forget P).obj W, ?_, ⟨Iso.refl _⟩⟩
    exact hW
  letI instAlgEt : Algebra ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) :=
    (((structureSheafCommRing Y).obj.map (G.map i).op).hom).toAlgebra
  letI instModEtV : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      (E.val.obj (op (G.obj V))) := etaleModule_aux P E V
  letI instModEtV' : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V')))
      (E.val.obj (op (G.obj V'))) := etaleModule_aux P E V'
  letI instModEtComp : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      (E.val.obj (op (G.obj V'))) :=
    Module.compHom _ (((structureSheafCommRing Y).obj.map (G.map i).op).hom)
  haveI instTowerEt : IsScalarTower ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) (E.val.obj (op (G.obj V'))) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  intro _instTower
  exact etaleAffineSectionsBaseChange (schemeStack_isDeligneMumford P) hH
    (hAff V hV) (hAff V' hV') (G.map i)

/-- Auxiliary: the ring identifications and section identifications between the
étale and lifted Zariski sides, with their compatibilities, packaged together. -/
private theorem directImagePackage_aux
    (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    {V V' : P.Opens} (hle : V' ≤ V) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    let i : V' ⟶ V := homOfLE hle
    let M := ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E).val
    let Rl := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
    let X := op (AsSmall.equiv.functor.obj V)
    let Yv := op (AsSmall.equiv.functor.obj V')
    let f := (AsSmall.equiv.functor.map i).op
    letI : Algebra (Rl.obj.obj X) (Rl.obj.obj Yv) := ((Rl.obj.map f).hom).toAlgebra
    letI : Module (Rl.obj.obj X) (M.obj X) := directImageModule_aux P E V
    letI : Module (Rl.obj.obj Yv) (M.obj Yv) := directImageModule_aux P E V'
    letI : Module (Rl.obj.obj X) (M.obj Yv) := Module.compHom _ ((Rl.obj.map f).hom)
    letI : Algebra ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
        ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) :=
      (((structureSheafCommRing Y).obj.map (G.map i).op).hom).toAlgebra
    letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
        (E.val.obj (op (G.obj V))) := etaleModule_aux P E V
    letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V')))
        (E.val.obj (op (G.obj V'))) := etaleModule_aux P E V'
    letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
        (E.val.obj (op (G.obj V'))) :=
      Module.compHom _ (((structureSheafCommRing Y).obj.map (G.map i).op).hom)
    ∃ (σV : (Rl.obj.obj X) ≃+* ((structureSheafCommRing Y).obj.obj (op (G.obj V))))
      (σV' : (Rl.obj.obj Yv) ≃+* ((structureSheafCommRing Y).obj.obj (op (G.obj V'))))
      (eM : (E.val.obj (op (G.obj V))) ≃+ (M.obj X))
      (eN : (E.val.obj (op (G.obj V'))) ≃+ (M.obj Yv)),
      (∀ r : (structureSheafCommRing Y).obj.obj (op (G.obj V)),
        algebraMap (Rl.obj.obj X) (Rl.obj.obj Yv) ((σV).symm r) =
          (σV').symm (algebraMap ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
            ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) r)) ∧
      (∀ (r : (structureSheafCommRing Y).obj.obj (op (G.obj V)))
        (m : E.val.obj (op (G.obj V))), eM (r • m) = (σV).symm r • eM m) ∧
      (∀ (s : (structureSheafCommRing Y).obj.obj (op (G.obj V')))
        (n : E.val.obj (op (G.obj V'))), eN (s • n) = (σV').symm s • eN n) ∧
      (∀ m : E.val.obj (op (G.obj V)),
        (directImageRestrictionLinearMap_aux P E hle) (eM m) =
          eN ((E.val.map (G.map i).op).hom m)) := by
  intro Y chart G i M Rl X Yv f
  letI : Algebra (Rl.obj.obj X) (Rl.obj.obj Yv) := ((Rl.obj.map f).hom).toAlgebra
  letI : Module (Rl.obj.obj X) (M.obj X) := directImageModule_aux P E V
  letI : Module (Rl.obj.obj Yv) (M.obj Yv) := directImageModule_aux P E V'
  letI : Module (Rl.obj.obj X) (M.obj Yv) := Module.compHom _ ((Rl.obj.map f).hom)
  letI : Algebra ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) :=
    (((structureSheafCommRing Y).obj.map (G.map i).op).hom).toAlgebra
  letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      (E.val.obj (op (G.obj V))) := etaleModule_aux P E V
  letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V')))
      (E.val.obj (op (G.obj V'))) := etaleModule_aux P E V'
  letI : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      (E.val.obj (op (G.obj V'))) :=
    Module.compHom _ (((structureSheafCommRing Y).obj.map (G.map i).op).hom)
  let σ : ∀ W : P.Opens, (Rl.obj.obj (op (AsSmall.equiv.functor.obj W))) ≃+*
      ((structureSheafCommRing Y).obj.obj (op (G.obj W))) :=
    fun W => ULift.ringEquiv.trans (etaleZariskiRingEquiv P W)
  have hθnat : ∀ {W V : P.Opens} (j : W ⟶ V) (a : Γ(P, V)),
      etaleZariskiRingEquiv P W ((P.presheaf.map j.op).hom a) =
        ((structureSheafCommRing Y).obj.map (G.map j).op).hom
          (etaleZariskiRingEquiv P V a) :=
    etaleZariskiRingEquiv_naturality_aux P
  refine ⟨σ V, σ V', directImage_addEquiv_aux P E V, directImage_addEquiv_aux P E V',
    ?_, ?_, ?_, ?_⟩
  · intro r
    apply (σ V').injective
    rw [RingEquiv.apply_symm_apply]
    change σ V' ((Rl.obj.map f).hom ((σ V).symm r)) =
      ((structureSheafCommRing Y).obj.map (G.map i).op).hom r
    have hstep : σ V' ((Rl.obj.map f).hom ((σ V).symm r)) =
        etaleZariskiRingEquiv P V' ((P.presheaf.map i.op).hom
          ((etaleZariskiRingEquiv P V).symm r)) := rfl
    rw [hstep, hθnat i, RingEquiv.apply_symm_apply]
  · intro r m
    have h := directImage_smul_aux P E V r m
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm
  · intro s n
    have h := directImage_smul_aux P E V' s n
    rw [RingEquiv.apply_symm_apply] at h
    exact h.symm
  · intro m
    exact etaleZariskiDirectImage_map P E f m

/-- The direct image of a quasi-coherent module on the small étale site is cartesian
over affine opens on the lifted Zariski site. -/
@[blueprint "etale_zariski_direct_image_cartesian_affine_opens"]
theorem etaleZariskiDirectImageCartesianAffineOpens (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (hE : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) E) :
    ∀ V V' : P.Opens, IsAffineOpen V → IsAffineOpen V' → ∀ hle : V' ≤ V,
      IsIso (Stacks.PresheafOfModules.restrictionBaseChange.{u + 1, u + 1, u + 1, 0}
        ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E).val
        ((AsSmall.equiv.functor.map (homOfLE hle)).op)) := by
  intro V V' hV hV' hle
  let M := ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E).val
  let Rl := (zariskiLiftedCommRingSheaf.{u, u + 1} P).1
  let X := op (AsSmall.equiv.functor.obj V)
  let Yv := op (AsSmall.equiv.functor.obj V')
  let f := ((AsSmall.equiv.functor.map (homOfLE hle)).op)
  letI instAlgZ : Algebra (Rl.obj.obj X) (Rl.obj.obj Yv) := ((Rl.obj.map f).hom).toAlgebra
  letI instModZX : Module (Rl.obj.obj X) (M.obj X) := directImageModule_aux P E V
  letI instModZYv : Module (Rl.obj.obj Yv) (M.obj Yv) := directImageModule_aux P E V'
  letI instModZComp : Module (Rl.obj.obj X) (M.obj Yv) := Module.compHom _ ((Rl.obj.map f).hom)
  haveI instTowerZ : IsScalarTower (Rl.obj.obj X) (Rl.obj.obj Yv) (M.obj Yv) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let g := directImageRestrictionLinearMap_aux P E hle
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
  let i : V' ⟶ V := homOfLE hle
  letI instAlgE : Algebra ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) :=
    (((structureSheafCommRing Y).obj.map (G.map i).op).hom).toAlgebra
  letI instModEV : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      (E.val.obj (op (G.obj V))) := etaleModule_aux P E V
  letI instModEV' : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V')))
      (E.val.obj (op (G.obj V'))) := etaleModule_aux P E V'
  letI instModEcomp : Module ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      (E.val.obj (op (G.obj V'))) :=
    Module.compHom _ (((structureSheafCommRing Y).obj.map (G.map i).op).hom)
  haveI instTowerE : IsScalarTower ((structureSheafCommRing Y).obj.obj (op (G.obj V)))
      ((structureSheafCommRing Y).obj.obj (op (G.obj V'))) (E.val.obj (op (G.obj V'))) :=
    ⟨fun x y z => mul_smul _ _ _⟩
  have hBCet := etaleIsBaseChange_aux P E hE hV hV' hle
  obtain ⟨σV, σV', eM, eN, hRS, heM, heN, hff⟩ := directImagePackage_aux P E hle
  have hBC : IsBaseChange (Rl.obj.obj Yv) g := by
    with_reducible_and_instances
      exact Stacks.AlgebraicGeometry.TwistBaseChange.isBaseChange_of_ringEquiv
        σV.symm σV'.symm hRS eM heM eN heN hff hBCet
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (Stacks.PresheafOfModules.bijective_restrictionBaseChange_of_isBaseChange
      M f g (fun x => rfl) hBC)
end HodgeAtoms.SchemeEtaleZariski
