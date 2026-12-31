module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.closedMateExt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.etale_zariski_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.smoothChartOnOpens
public noncomputable section

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "ER" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "η[" i "," X "," Y "]" => inducedEtaleRingedToposMorphism
  (schemeStackMap i) (SDM X) (SDM Y)
local notation "pb[" i "," X "," Y "]" => Sheaf.modulePullback _ _ η[i,X,Y]
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local instance 1100] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism etaleZariskiRingedToposMorphism

private theorem finiteChartMate_ext {U U' : Scheme.{u}} (r : U' ⟶ U)
    (G : SheafOfModules.{u+1} (ringCatSheaf (ER U))) (G' : SheafOfModules.{u+1} (ringCatSheaf (ER U'))) (N : U.Modules)
    (c : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf U G)
    (hg : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (ER U)) G)
    (a b : G ⟶ (moduleDirectImage η[r,U,U']).obj G')
    (he : ∀ (W : U.Opens) (x : Γ(N, W)),
      chartMateSection r a W (c.hom.app (op W) (ULift.up x)) =
      chartMateSection r b W (c.hom.app (op W) (ULift.up x))) : a = b := by
  obtain ⟨T, hT, ⟨j⟩⟩ := exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree U G hg
  have hfp : T.IsFinitePresentation := hT.2
  obtain ⟨d,_⟩ := exists_chartEtaleModel U T (by infer_instance) _ (Iso.refl _)
  apply (cancel_epi j.hom).mp
  refine chartZariski_sections_ext U T _ d _ _ ?_
  intro W x z
  let y := (j.hom.val.app _).hom z
  obtain ⟨y', hy⟩ := (cast_bijective (etaleZariskiDirectImage_obj_eq_top U G W)).surjective y
  let u := c.inv.app (op W) y'
  have hu : c.hom.app (op W) (ULift.up u.down) = y' :=
    congrArg (fun m => (m.app (op W)).hom y') c.inv_hom_id
  have hv := chartMateSection_ext_of_model r a b W _ (he W u.down)
  dsimp only at hv
  rw [hu, hy] at hv
  exact hv

attribute [local irreducible] modulePullbackDirectImageAdjunction Sheaf.modulePullback
private theorem smoothChart_mate_unique {P U U' : Scheme.{u}} (r : U' ⟶ U)
    (G : SheafOfModules.{u+1} (ringCatSheaf (ER U)))
    (G' : SheafOfModules.{u+1} (ringCatSheaf (ER U')))
    (F : P.Modules ⥤ U.Modules) (A : P.Modules) (N' : U'.Modules)
    (c : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj (F.obj A).val ≅ schemeEtaleZariskiModulePresheaf U G)
    (c' : uliftModulePresheaf.{u+1} U'.ringCatSheaf.obj N'.val ≅ schemeEtaleZariskiModulePresheaf U' G')
    (hg : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (ER U)) G)
    (k t : (pb[r,U,U']).obj G ⟶ G') (d : (Scheme.Modules.pullback r).obj (F.obj A) ⟶ N')
    (d' : (F ⋙ Scheme.Modules.pullback r).obj A ⟶ N')
    (hd : d = d')
    (hk : ∀ (W : U.Opens) (x : Γ(F.obj A, W)),
      c'.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (d.app _ (r.pullbackSections (F.obj A) W x))) =
        chartMateSection r ((modulePullbackDirectImageAdjunction _ _ η[r,U,U']).homEquiv _ _ k)
          W (c.hom.app (op W) (ULift.up x)))
    (ht : ∀ (W : U.Opens) (x : Γ(F.obj A, W)),
      c'.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (d'.app _ (r.pullbackSections (F.obj A) W x))) =
        chartMateSection r ((modulePullbackDirectImageAdjunction _ _ η[r,U,U']).homEquiv _ _ t)
          W (c.hom.app (op W) (ULift.up x))) : k = t := by
  subst d'
  apply ((modulePullbackDirectImageAdjunction _ _ η[r,U,U']).homEquiv _ _).injective
  exact finiteChartMate_ext r G G' (F.obj A) c hg _ _ (fun W x => (hk W x).symm.trans (ht W x))

local notation "ModF" X:arg => SheafOfModules.{1} (ringCatSheaf (ER X))
private theorem smoothChart_fromSections {P P' U U' : Scheme.{0}}
    (i : U ⟶ P) (i' : U' ⟶ P') (r : U' ⟶ U) (q : P' ⟶ P)
    (sq : i' ≫ q = r ≫ i)
    (G : ModF U) (G' : ModF U')
    (Ω : P.Modules) (Ω' : P'.Modules) (dΩ : (Scheme.Modules.pullback q).obj Ω ⟶ Ω')
    (c : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj Ω).val ≅
      schemeEtaleZariskiModulePresheaf U G)
    (c' : uliftModulePresheaf.{1} U'.ringCatSheaf.obj ((Scheme.Modules.pullback i').obj Ω').val ≅
      schemeEtaleZariskiModulePresheaf U' G')
    (M : ModF P) (p : (pb[i,P,U]).obj M ⟶ G) (hi : IsIso p)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (ER P)) M)
    (k : (pb[r,U,U']).obj G ⟶ G')
    (hk : ∀ (W : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj Ω, W)),
      c'.hom.app (op (r ⁻¹ᵁ W)) (ULift.up ((pullbackAmbientDifferential i i' r q sq Ω Ω' dΩ).app _
        (r.pullbackSections _ W x))) =
        chartMateSection r ((modulePullbackDirectImageAdjunction _ _ η[r,U,U']).homEquiv _ _ k)
          W (c.hom.app (op W) (ULift.up x)))
    : ∀ t : (pb[r,U,U']).obj G ⟶ G',
      (let d := (Scheme.Modules.pullbackComp r i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr sq.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i' q).inv.app Ω ≫ (Scheme.Modules.pullback i').map dΩ
      ∀ (W : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj Ω, W)),
        c'.hom.app (op (r ⁻¹ᵁ W)) (ULift.up (d.app _ (r.pullbackSections _ W x))) =
          chartMateSection r ((modulePullbackDirectImageAdjunction _ _ η[r,U,U']).homEquiv _ _ t)
            W (c.hom.app (op W) (ULift.up x))) → k = t := by
  intro t hx
  have hg := (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (ER U))).prop_of_iso (asIso p)
    (modulePullback_preserves_isFiniteLocallyFree _ _ η[i,P,U] M hM)
  refine smoothChart_mate_unique r G G' (Scheme.Modules.pullback i) Ω _ c c' hg k t _ _
    (pullbackAmbientDifferential_eq i i' r q sq Ω Ω' dΩ) hk ?_
  dsimp only at hx ⊢
  with_reducible exact hx

@[blueprint "HodgeAtoms.Stack.CotangentLocal.smoothChart_moduleSquare"]
theorem smoothChart_moduleSquare {P P' U U' : Scheme.{0}}
    (i : U ⟶ P) (i' : U' ⟶ P') (r : U' ⟶ U) (q : P' ⟶ P)
    (sq : i' ≫ q = r ≫ i)
    (e : (schemeStackMap r ≫ schemeStackMap i :
      (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) ≅
      schemeStackMap i' ≫ schemeStackMap q)
    (M : ModF P) (M' : ModF P') (G : ModF U) (G' : ModF U')
    (Ω : P.Modules) (Ω' : P'.Modules) (dΩ : (Scheme.Modules.pullback q).obj Ω ⟶ Ω')
    (a : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P M)
    (a' : uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅ schemeEtaleZariskiModulePresheaf P' M')
    (c : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj Ω).val ≅
      schemeEtaleZariskiModulePresheaf U G)
    (c' : uliftModulePresheaf.{1} U'.ringCatSheaf.obj ((Scheme.Modules.pullback i').obj Ω').val ≅
      schemeEtaleZariskiModulePresheaf U' G')
    (p : (pb[i,P,U]).obj M ⟶ G) (p' : (pb[i',P',U']).obj M' ⟶ G')
    (b : (pb[q,P,P']).obj M ⟶ M') (k : (pb[r,U,U']).obj G ⟶ G')
    (hp : isChartModulePullbackMap i Ω M G a c p)
    (hp' : isChartModulePullbackMap i' Ω' M' G' a' c' p')
    (hi : IsIso p)
    (hM : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (ER P)) M)
    (hb : ∀ (W : P.Opens) (x : Γ(Ω, W)),
      a'.hom.app (op (q ⁻¹ᵁ W)) (ULift.up (dΩ.app _ (q.pullbackSections Ω W x))) =
        chartMateSection q ((modulePullbackDirectImageAdjunction _ _ η[q,P,P']).homEquiv _ _ b)
          W (a.hom.app (op W) (ULift.up x)))
    (hk : ∀ (W : U.Opens) (x : Γ((Scheme.Modules.pullback i).obj Ω, W)),
      c'.hom.app (op (r ⁻¹ᵁ W)) (ULift.up ((pullbackAmbientDifferential i i' r q sq Ω Ω' dΩ).app _
        (r.pullbackSections _ W x))) =
        chartMateSection r ((modulePullbackDirectImageAdjunction _ _ η[r,U,U']).homEquiv _ _ k)
          W (c.hom.app (op W) (ULift.up x))) :
    let δ := (ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap i)
      (schemeStackMap r) (SDM P) (SDM U) (SDM U'))).trans
      ((etaleRingedToposTwoCellIso (SDM P) (SDM U') e).trans
        (etaleRingedToposCompositionIso (schemeStackMap q) (schemeStackMap i')
          (SDM P) (SDM P') (SDM U')))
    (modulePullbackCompIso η[q,P,P'] η[i',P',U']).inv.app M ≫
      (modulePullbackTwoIso δ).inv.app M ≫
      (modulePullbackCompIso η[i,P,U] η[r,U,U']).hom.app M ≫
      (pb[r,U,U']).map p ≫ k = (pb[i',P',U']).map b ≫ p' := by
  with_reducible
    exact smoothChart_fromModels i i' r q sq e M M' G G' Ω Ω' dΩ a a' c c' p p' b k hp hp' hb hi
      (smoothChart_fromSections i i' r q sq G G' Ω Ω' dΩ c c' M p hi hM k hk)

end HodgeAtoms.Stack.CotangentLocal
