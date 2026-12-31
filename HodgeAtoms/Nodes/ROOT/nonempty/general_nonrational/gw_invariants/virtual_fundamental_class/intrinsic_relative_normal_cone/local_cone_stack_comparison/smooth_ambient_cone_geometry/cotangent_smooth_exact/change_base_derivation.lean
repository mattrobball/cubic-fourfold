module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_descent_comp_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.composition.section_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_degree_zero_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.flat_map_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.flat_map_derivation

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TopologicalSpace TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)
set_option quotPrecheck false in
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)
set_option quotPrecheck false in
local notation "DM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

set_option cleanup.letToHave false in
/-- The descended comparison of the relative cotangent presentations of `W → T` and `W → Q` for a
factorisation `W → Q → T`, conjugated by the presentation isomorphisms, is a cotangent base change
map. -/
@[blueprint "cotangent_smooth_exact_change_base_map"]
theorem chartChangeDerivedMap_eq_baseChange {W Q T : Scheme.{u}} (w : W ⟶ Q) (s : Q ⟶ T)
    (t : W ⟶ T)
    (aT : SmoothAtlas (schemeStack T).toSchPseudofunctor)
    (aQ : SmoothAtlas (schemeStack Q).toSchPseudofunctor)
    (cell : (show SS W ⟶ SS W from schemeStackMap (𝟙 W)) ≫ (show SS W ⟶ SS T from schemeStackMap t) ≅
      (show SS W ⟶ SS Q from schemeStackMap w) ≫ (show SS Q ⟶ SS T from schemeStackMap s))
    [locW : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))] :
    let AT := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap t) (DM W) (DM T).isAlgebraicStack aT
    let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap w) (DM W) (DM Q).isAlgebraicStack aQ
    let presT := @dmCotangentPresentationIso (schemeStack W) (schemeStack T)
      (DM W) (DM T) (schemeStackMap t) AT locW
    let presQ := @dmCotangentPresentationIso (schemeStack W) (schemeStack Q)
      (DM W) (DM Q) (schemeStackMap w) AQ locW
    ∃ (ηZ : RingedToposMorphism (SmallRing T) (SmallRing Q))
      (δ : RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism (schemeStackMap t) (DM T) (DM W)).comp
          (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 W)) (DM W) (DM W)))
        (ηZ.comp (inducedEtaleRingedToposMorphism (schemeStackMap w) (DM Q) (DM W)))),
      (dmStackDerivedPullback (schemeStackMap (𝟙 W)) (DM W) (DM W)).map presT.hom ≫
          (@RelativeDmCotangentDescent (schemeStack W) (schemeStack T) (schemeStack W)
            (schemeStack Q) (DM W) (DM W) (DM T).isAlgebraicStack (DM Q).isAlgebraicStack
            (schemeStackMap t) (schemeStackMap w) (schemeStackMap (𝟙 W))
            (schemeStackMap s) cell AT AQ locW locW).val ≫ presQ.inv =
        ringedToposCotangentBaseChange
          (inducedEtaleRingedToposMorphism (schemeStackMap t) (DM T) (DM W))
          (inducedEtaleRingedToposMorphism (schemeStackMap w) (DM Q) (DM W))
          ηZ (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 W)) (DM W) (DM W)) δ := by
  intro AT AQ presT presQ
  let ecell : (𝟙 (SS W)) ≫ (schemeStackMap t) ≅ (schemeStackMap t) ≫ 𝟙 (SS T) :=
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap t)).trans
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap t)).symm
  have hbase := dmCotangentDescent_comp_baseChange (X := schemeStack W) (Z := schemeStack T)
    (S := schemeStack T) (Q := schemeStack W) (V := schemeStack Q) (DM W) (DM T)
    (DM T).isAlgebraicStack (DM W) (DM Q) (f := schemeStackMap t) (p := schemeStackMap t)
    (k := 𝟙 (SS T)) (r := schemeStackMap (𝟙 W)) (pQ := schemeStackMap w) (v := schemeStackMap s)
    ecell cell AT AT AQ
  have hid :=
    (relativeDmCotangent_pasting (X := schemeStack W) (S := schemeStack T)
      (X' := schemeStack W) (S' := schemeStack T) (X'' := schemeStack W)
      (S'' := schemeStack T) (DM W) (DM W) (DM W) (DM T).isAlgebraicStack (DM T).isAlgebraicStack
      (DM T).isAlgebraicStack (f := schemeStackMap t) (f' := schemeStackMap t)
      (f'' := schemeStackMap t) (𝟙 (SS W)) (𝟙 (SS T)) (𝟙 (SS W)) (𝟙 (SS T))
      ecell ecell AT AT AT).1
  rw [hid, Iso.inv_hom_id_app] at hbase
  erw [Category.comp_id] at hbase
  exact ⟨_, _, hbase⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a scheme `W` over two affine bases, a cotangent base change map along the identity of `W`
gives a map of relative differentials which satisfies the section equation of the degree-zero
comparison and takes the differential of a function to its differential. -/
@[blueprint "cotangent_smooth_exact_change_base_differential"]
theorem exists_differentialChange {R B : CommRingCat.{u}} {W T Q : Scheme.{u}}
    (eT : T ≅ Spec R) (eQ : Q ≅ Spec B) (t : W ⟶ T) (w : W ⟶ Q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))]
    {ηZ : RingedToposMorphism (SmallRing T) (SmallRing Q)}
    {δ : RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism (schemeStackMap t) (DM T) (DM W)).comp
        (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 W)) (DM W) (DM W)))
      (ηZ.comp (inducedEtaleRingedToposMorphism (schemeStackMap w) (DM Q) (DM W)))}
    (μ : (dmStackDerivedPullback (schemeStackMap (𝟙 W)) (DM W) (DM W)).obj
        (dmEtaleCotangentComplex (schemeStackMap t) (DM W) (DM T)) ⟶
      dmEtaleCotangentComplex (schemeStackMap w) (DM W) (DM Q))
    (hμ : μ = ringedToposCotangentBaseChange
      (inducedEtaleRingedToposMorphism (schemeStackMap t) (DM T) (DM W))
      (inducedEtaleRingedToposMorphism (schemeStackMap w) (DM Q) (DM W))
      ηZ (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 W)) (DM W) (DM W)) δ)
    [PreservesFiniteLimits (Sheaf.modulePullback (SmallRing W) (SmallRing W)
      (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 W)) (DM W) (DM W)))]
    [PreservesFiniteColimits (Sheaf.modulePullback (SmallRing W) (SmallRing W)
      (inducedEtaleRingedToposMorphism (schemeStackMap (𝟙 W)) (DM W) (DM W)))] :
    letI : W.Over (Spec R) := ⟨t ≫ eT.hom⟩
    letI : W.Over (Spec B) := ⟨w ≫ eQ.hom⟩
    ∃ θ : (Scheme.Modules.pullback (𝟙 W)).obj (W.relativeDifferentials R) ⟶
        W.relativeDifferentials B,
      (∀ (U : W.Opens) (x : (W.relativeDifferentials R).val.obj (op U)),
        ULift.up.{u + 1} (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 W)).homEquiv _ _ θ).app U x) =
          (ordinarySchemeDegreeZeroModel eQ w).exists.choose.inv.app
            (op ((Opens.map (𝟙 W : W ⟶ W).base).obj U))
            (mateSection (𝟙 W) (degreeZeroMate (𝟙 W)
              (dmEtaleCotangentComplex (schemeStackMap t) (DM W) (DM T))
              (dmEtaleCotangentComplex (schemeStackMap w) (DM W) (DM Q)) μ) U
              ((ordinarySchemeDegreeZeroModel eT t).exists.choose.hom.app (op U)
                (ULift.up x)))) ∧
      ∀ (U : W.Opens) (x : Γ(W, U)),
        θ.app ((Opens.map (𝟙 W : W ⟶ W).base).obj U)
            ((𝟙 W : W ⟶ W).pullbackSections (W.relativeDifferentials R) U
              ((W.universalDerivation R).d x)) =
          (W.universalDerivation B).d ((𝟙 W : W ⟶ W).app U x) := by
  let : W.Over (Spec R) := ⟨t ≫ eT.hom⟩
  let : W.Over (Spec B) := ⟨w ≫ eQ.hom⟩
  obtain ⟨θ, hθ, hsec⟩ := exists_isFlatDegreeZeroMap_sections (𝟙 W) inferInstance
    (dmEtaleCotangentComplex (schemeStackMap t) (DM W) (DM T))
    (dmEtaleCotangentComplex (schemeStackMap w) (DM W) (DM Q))
    (W.relativeDifferentials R) (W.relativeDifferentials B)
    (ordinarySchemeDegreeZeroModel eT t).exists.choose
    (ordinarySchemeDegreeZeroModel eQ w).exists.choose μ
  refine ⟨θ, hsec, fun U x => ?_⟩
  refine IsFlatDegreeZeroMap.app_derivation (ηZ := ηZ) (δ := δ) eT eQ t w (𝟙 W) inferInstance
    (dmEtaleCotangentComplex (schemeStackMap t) (DM W) (DM T)) (W.relativeDifferentials R)
    (ordinarySchemeDegreeZeroModel eT t).exists.choose μ θ hθ
    (𝟙 (dmEtaleCotangentComplex (schemeStackMap t) (DM W) (DM T))) ?_ U x
    ((W.universalDerivation R).d x) ?_
  · exact (congrArg (fun k => k ≫ μ) ((dmStackDerivedPullback (schemeStackMap (𝟙 W)) (DM W)
      (DM W)).map_id (dmEtaleCotangentComplex (schemeStackMap t) (DM W) (DM T)))).trans
      ((Category.id_comp μ).trans hμ)
  · simp only [CategoryTheory.Functor.map_id]
    exact ((schemeEtaleZariskiModulePresheafMap (𝟙 _)).choose_spec U _).symm

end HodgeAtoms.Stack
