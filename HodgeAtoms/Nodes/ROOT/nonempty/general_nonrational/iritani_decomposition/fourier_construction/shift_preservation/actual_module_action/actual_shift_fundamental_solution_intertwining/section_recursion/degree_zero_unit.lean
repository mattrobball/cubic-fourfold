module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.unit_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_zero_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_naturality.api
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "Z[" X "]" => normalChartEtaleModule X
local notation "P[" f "]" => Scheme.Modules.pullback f
local notation "C[" f "]" => bigJFixed_pullback_comparison f
local notation "U[" f "," X "," Y "]" => dmModulePullback (schemeStackMap f) D[Y] D[X]

open MonoidalCategory
attribute [local instance] smallEtaleHasDerivedCategory
local notation "S" => Spec (CommRingCat.of ℂ)

theorem seidelDegreeZeroUnit {V : Scheme.{0}} (t : V ⟶ S)
    (hi : Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor =
        schemeStackMap (𝟙 S)) :
    let N := Z[S].obj (𝟙_ (S).Modules)
    let B := dmDegreeZero N
    let T := dmStackDerivedPullback (schemeStackMap t) D[S] D[V]
    ∃ (e : T.obj B ≅ dmDegreeZero (Z[V].obj (𝟙_ V.Modules))) (r : B ≅ B),
      ∀ (z : S ⟶ V) (_ : 𝟙 S = z ≫ t)
        (hz : schemeStackMap (𝟙 S) = (schemeStackMap z).vcomp (schemeStackMap t)),
      let β : @Iso _ Pseudofunctor.StrongTrans.homCategory (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) ((schemeStackMap z).vcomp (schemeStackMap t)) := eqToIso hi ≪≫ eqToIso hz
      let b := (dmDerivedPullbackIdentityIso (schemeStack S) D[S]).symm ≪≫
        dmEtaleDerivedTwoMorphism D[S] D[S] β ≪≫
          dmDerivedPullbackCompIso (schemeStackMap t) (schemeStackMap z) D[S] D[V] D[S]
      b.hom.app B ≫ (dmStackDerivedPullback (schemeStackMap z) D[V] D[S]).map e.hom ≫
        dmDegreeZeroPullback (schemeStackMap z) D[V] D[S] (Z[V].obj (𝟙_ V.Modules)) ≫
        (DerivedCategory.singleFunctor _ 0).map (C[z].inv.app (𝟙_ V.Modules) ≫
          Z[S].map (Scheme.Modules.pullbackObjUnitIso z).hom) = r.hom := by
  intro N B T
  let m := fun {X Y : Scheme.{0}} (f : X ⟶ Y) =>
    (C[f].app (𝟙_ Y.Modules)).symm ≪≫ Z[X].mapIso (Scheme.Modules.pullbackObjUnitIso f)
  have ht := seidelUnitPullback D[V] (schemeStackMap t)
  have hi' := seidelUnitPullback D[S] (schemeStackMap (𝟙 S))
  let J := DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack S)) 0
  let I := DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack V)) 0
  let a := (dmDerivedPullbackIdentityIso (schemeStack S) D[S]).symm.app B
  let u := (dmEtaleDerivedTwoMorphism D[S] D[S] (eqToIso hi)).app B
  refine ⟨asIso (dmDegreeZeroPullback (schemeStackMap t) D[S] D[V] N) ≪≫ I.mapIso (m t),
    a ≪≫ u ≪≫ asIso (dmDegreeZeroPullback (schemeStackMap (𝟙 S)) D[S] D[S] N) ≪≫
      J.mapIso (m (𝟙 S)), ?_⟩
  intro z h hz β b
  let H := dmStackDerivedPullback (schemeStackMap z) D[V] D[S]
  have hh := seidelDegreeZeroComp D[S] D[V] D[S] (schemeStackMap t) (schemeStackMap z)
    (schemeStackMap (𝟙 S)) hz N (U[z,S,V].map (m t).hom ≫ (m z).hom)
  have hm := seidelRealizationUnit z t h hz
  dsimp only at hm
  dsimp only [m, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom] at hh
  rw [hm] at hh
  dsimp only [b, β, a, u, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
    NatTrans.comp_app, asIso_hom, Functor.mapIso_hom]
  rw [dmEtaleDerivedTwoMorphism_trans_app, H.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (H.map (I.map _)), dmDegreeZeroPullback_naturality, Category.assoc,
    ← J.map_comp]
  exact congrArg (fun s => a.hom ≫ u.hom ≫ s) hh
end HodgeAtoms
