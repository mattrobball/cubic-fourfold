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
/-- The descended comparison of the relative cotangent presentations of `W → T` and
`W' → T` along `f : W' → W`, conjugated by the presentation isomorphisms, is a
cotangent base change map. -/
theorem chartLiftDerivedMap_eq_baseChange {T W W' : Scheme.{u}} (s : W ⟶ T) (f : W' ⟶ W)
    (aV aV' : SmoothAtlas (schemeStack T).toSchPseudofunctor)
    [locW : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W)))]
    [locW' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing W')))] :
    let hT := DM T
    let hW := DM W
    let hW' := DM W'
    let AW := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap s) hW hT.isAlgebraicStack aV
    let AW' := RelativeDmCotangentPresentation.ofSmoothAtlas
      (f := schemeStackMap (f ≫ s)) hW' hT.isAlgebraicStack aV'
    let eF : (schemeStackMap f) ≫ (schemeStackMap s) ≅
        (schemeStackMap (f ≫ s)) ≫ 𝟙 (SS T) :=
      eqToIso (schemeStackMap_comp_eq f s).symm ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap (f ≫ s))).symm
    let presW := @dmCotangentPresentationIso (schemeStack W) (schemeStack T)
      hW hT (schemeStackMap s) AW locW
    let presW' := @dmCotangentPresentationIso (schemeStack W') (schemeStack T)
      hW' hT (schemeStackMap (f ≫ s)) AW' locW'
    ∃ (ηZ : RingedToposMorphism (SmallRing T) (SmallRing T))
      (δ : RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism (schemeStackMap s) hT hW).comp
          (inducedEtaleRingedToposMorphism (schemeStackMap f) hW hW'))
        (ηZ.comp (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ s)) hT hW'))),
      (dmStackDerivedPullback (schemeStackMap f) hW hW').map presW.hom ≫
          (@RelativeDmCotangentDescent (schemeStack W) (schemeStack T) (schemeStack W')
            (schemeStack T) hW hW' hT.isAlgebraicStack hT.isAlgebraicStack
            (schemeStackMap s) (schemeStackMap (f ≫ s)) (schemeStackMap f)
            (𝟙 (SS T)) eF AW AW' locW locW').val ≫ presW'.inv =
        ringedToposCotangentBaseChange
          (inducedEtaleRingedToposMorphism (schemeStackMap s) hT hW)
          (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ s)) hT hW')
          ηZ (inducedEtaleRingedToposMorphism (schemeStackMap f) hW hW') δ := by
  intro hT hW hW' AW AW' eF presW presW'
  let ecell : (𝟙 (SS W)) ≫ (schemeStackMap s) ≅ (schemeStackMap s) ≫ 𝟙 (SS T) :=
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap s)).trans
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap s)).symm
  have hbase := dmCotangentDescent_comp_baseChange (X := schemeStack W) (Z := schemeStack T)
    (S := schemeStack T) (Q := schemeStack W') (V := schemeStack T) hW hT hT.isAlgebraicStack
    hW' hT (f := schemeStackMap s) (p := schemeStackMap s) (k := 𝟙 (SS T))
    (r := schemeStackMap f) (pQ := schemeStackMap (f ≫ s)) (v := 𝟙 (SS T))
    ecell eF AW AW AW'
  have hid :=
    (relativeDmCotangent_pasting (X := schemeStack W) (S := schemeStack T)
      (X' := schemeStack W) (S' := schemeStack T) (X'' := schemeStack W)
      (S'' := schemeStack T) hW hW hW hT.isAlgebraicStack hT.isAlgebraicStack
      hT.isAlgebraicStack (f := schemeStackMap s) (f' := schemeStackMap s)
      (f'' := schemeStackMap s) (𝟙 (SS W)) (𝟙 (SS T)) (𝟙 (SS W)) (𝟙 (SS T))
      ecell ecell AW AW AW).1
  rw [hid, Iso.inv_hom_id_app] at hbase
  erw [Category.comp_id] at hbase
  exact ⟨_, _, hbase⟩

end HodgeAtoms.Stack
