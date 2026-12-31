module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import TauCeti.CategoryTheory.Sites.Continuous

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "StMap" p:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map p)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The differential of a map to a smooth scheme over a common scheme base, with
values in the full descended cotangent complex of a representable morphism and with
quasi-coherent cohomology at both endpoints. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential"]
def smoothTargetRelativeDifferential
    {Y B : Scheme.{u}} (p : Y ⟶ B) [Smooth p]
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    (b : SmoothAtlas (schemeStack B).toSchPseudofunctor)
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (h : StackInGroupoids.Hom S (schemeStack B)) (F : StackInGroupoids.Hom X (schemeStack Y))
    (e : F ≫ StMap p ≅ f ≫ h)
    [locY : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y))))]
    [locX : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))] :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (StMap p : StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY).structureMap).1
    (DerivedCategory.singleFunctor _ 0).obj
      ((Sheaf.modulePullback (EtaleRing (schemeStack Y)) (EtaleRing X)
        (inducedEtaleRingedToposMorphism F hY hX)).obj Ω) |> fun A =>
    let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
    let L := A'.cotangentObject hX hS
    let R := ringCatSheaf (EtaleRing X)
    let C := SheafOfModules.{u + 1} R
    let Q := @DerivedCategory.Q C _ _ locX
    let Qstd := @DerivedCategory.Q C _ _ (HasDerivedCategory.standard C)
    let toStandard := (Localization.uniq Q Qstd
      (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))).functor
    let eMod := (structureSheafDerivedModuleEquivalence X hX).choose_spec.choose_spec.choose
    let toProvider := toStandard ⋙ eMod.inverse
    { _d : A ⟶ L // qcDerivedSubcategory X.toSchPseudofunctor (toProvider.obj A) ∧
      qcDerivedSubcategory X.toSchPseudofunctor (toProvider.obj L) } := by
  let pStack : StackInGroupoids.Hom (schemeStack Y) (schemeStack B) := StMap p
  let φ := inducedEtaleRingedToposMorphism pStack hB hY
  let Ω := (sheafDifferentialPair φ.structureMap).1
  let β := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hX) 0 Ω
  let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := pStack) hY hB.isAlgebraicStack b
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := f) hX hS a
  let i := @dmCotangentPresentationIso (schemeStack Y) (schemeStack B) hY hB pStack A locY
  let smoothComparison := private_decl% (smoothEtaleCotangentComparison p hY hB)
  have hβ : IsIso β := (smoothComparison.2.2 hX F).1
  have hα : IsIso α := smoothComparison.1
  let c := @RelativeDmCotangentDescent (schemeStack Y) (schemeStack B) X S
    hY hX hB.isAlgebraicStack hS pStack f F h e A A' locY locX
  let R := ringCatSheaf (EtaleRing X)
  let C := SheafOfModules.{u + 1} R
  let W := HomologicalComplex.quasiIso C (ComplexShape.up ℤ)
  let Q := @DerivedCategory.Q C _ _ locX
  let Qstd := @DerivedCategory.Q C _ _ (HasDerivedCategory.standard C)
  let toStandard := (Localization.uniq Q Qstd W).functor
  let comparison := structureSheafDerivedModuleEquivalence X hX
  let eMod := comparison.choose_spec.choose_spec.choose
  have qcInProvider (K : DerivedCategory C)
      (hK : ∀ j : ℤ, SheafOfModules.isQuasicoherent R
        ((DerivedCategory.homologyFunctor C j).obj K)) :
      qcDerivedSubcategory X.toSchPseudofunctor (eMod.inverse.obj (toStandard.obj K)) := by
    apply (comparison.choose_spec.choose_spec.choose_spec.2 _).2
    intro j
    let H := @DerivedCategory.homologyFunctor C _ _ locX j
    let Hstd := @DerivedCategory.homologyFunctor C _ _ (HasDerivedCategory.standard C) j
    have homologyIso : toStandard ⋙ Hstd ≅ H :=
      Localization.liftNatIso Q W (Q ⋙ (toStandard ⋙ Hstd)) (Q ⋙ H)
        (toStandard ⋙ Hstd) H
        ((Functor.associator Q toStandard Hstd).symm ≪≫
          Functor.isoWhiskerRight (Localization.compUniqFunctor Q Qstd W) Hstd ≪≫
          @DerivedCategory.homologyFunctorFactors C _ _ (HasDerivedCategory.standard C) j ≪≫
          (@DerivedCategory.homologyFunctorFactors C _ _ locX j).symm)
    exact (SheafOfModules.isQuasicoherent R).prop_of_iso
      ((homologyIso.app K).symm ≪≫ Hstd.mapIso (eMod.counitIso.app (toStandard.obj K)).symm)
      (hK j)
  refine ⟨@inv _ _ _ _ β hβ ≫
    (dmStackDerivedPullback F hY hX).map (@inv _ _ _ _ α hα ≫ i.hom) ≫ c.val, ?_, ?_⟩
  · apply qcInProvider
    let M : C := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism F hY hX)).obj Ω
    let K := (DerivedCategory.singleFunctor C 0).obj M
    let P := SheafOfModules.isQuasicoherent R
    have qcOfIsZero (N : C) (hN : IsZero N) : P N := by
      have := etaleSite_hasBinaryProducts X hX
      let Z : C := SheafOfModules.free (R := R) PEmpty
      have hZ : IsZero Z := by
        apply (IsZero.iff_id_eq_zero Z).2
        apply Z.freeHomEquiv.injective
        funext i
        exact PEmpty.elim i
      exact P.prop_of_iso (hZ.iso hN) (show Z.IsQuasicoherent from inferInstance)
    intro j
    change P ((DerivedCategory.homologyFunctor C j).obj K)
    rcases lt_trichotomy j 0 with hj | rfl | hj
    · exact qcOfIsZero _ (DerivedCategory.isZero_of_isGE K 0 j hj)
    · obtain ⟨q, hq, _⟩ := (smoothComparison.2.2 hX F).2
      have : q.IsLocallyFreeData := hq
      exact P.prop_of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).symm.app M)
        q.quasiCoherentData.isQuasicoherent
    · exact qcOfIsZero _ (DerivedCategory.isZero_of_isLE K 0 j hj)
  · exact qcInProvider _ c.property.2.2.1

end HodgeAtoms.Stack
