module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.degree_zero_unit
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

theorem seidelCurveRestriction {Y V : Scheme.{0}} (t : V ⟶ S) (c : V ⟶ Y)
    (hi : Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor =
        schemeStackMap (𝟙 S))
    {L : DerivedCategory (DifferentialStackModules (schemeStack Y))}
    {A : DifferentialStackModules (schemeStack Y)} (q : L ⟶ dmDegreeZero A)
    (u : U[c,V,Y].obj A ⟶ Z[V].obj (𝟙_ V.Modules)) :
    let N := Z[S].obj (𝟙_ (S).Modules)
    let B := dmDegreeZero N
    let T := dmStackDerivedPullback (schemeStackMap t) D[S] D[V]
    let Cp := dmStackDerivedPullback (schemeStackMap c) D[Y] D[V]
    ∃ (w : Cp.obj L ⟶ T.obj B) (r : B ≅ B),
      ∀ (z : S ⟶ V) (_ : 𝟙 S = z ≫ t)
        (hz : schemeStackMap (𝟙 S) = (schemeStackMap z).vcomp (schemeStackMap t))
        (j : StackInGroupoids.Hom (schemeStack S) (schemeStack Y))
        (hj : j = (schemeStackMap z).vcomp (schemeStackMap c)),
      let β : @Iso _ Pseudofunctor.StrongTrans.homCategory (Pseudofunctor.StrongTrans.id
        (schemeStack S).toSchPseudofunctor) ((schemeStackMap z).vcomp (schemeStackMap t)) :=
          eqToIso hi ≪≫ eqToIso hz
      let b := (dmDerivedPullbackIdentityIso (schemeStack S) D[S]).symm ≪≫
        dmEtaleDerivedTwoMorphism D[S] D[S] β ≪≫
          dmDerivedPullbackCompIso (schemeStackMap t) (schemeStackMap z) D[S] D[V] D[S]
      let a := dmEtaleDerivedTwoMorphism D[Y] D[S] (eqToIso hj) ≪≫
        dmDerivedPullbackCompIso (schemeStackMap c) (schemeStackMap z) D[Y] D[V] D[S]
      let H := dmStackDerivedPullback (schemeStackMap z) D[V] D[S]
      let d := (dmModulePullbackCongr D[Y] D[S] hj).hom.app A ≫
        (dmModulePullbackComp (schemeStackMap z) (schemeStackMap c) D[S] D[V] D[Y]).inv.app A ≫
          U[z,S,V].map u ≫ C[z].inv.app (𝟙_ V.Modules) ≫
            Z[S].map (Scheme.Modules.pullbackObjUnitIso z).hom
      a.hom.app L ≫ H.map w ≫ b.inv.app B ≫ r.hom =
        (dmStackDerivedPullback j D[Y] D[S]).map q ≫ dmDegreeZeroPullback j D[Y] D[S] A ≫
          (DerivedCategory.singleFunctor _ 0).map d := by
  intro N B T Cp
  obtain ⟨e,r,he⟩ := seidelDegreeZeroUnit t hi
  let J := DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack V)) 0
  refine ⟨Cp.map q ≫ dmDegreeZeroPullback (schemeStackMap c) D[Y] D[V] A ≫ J.map u ≫ e.inv,r,?_⟩
  intro z h hz j hj β b a H d
  let I := DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack S)) 0
  let y := C[z].inv.app (𝟙_ V.Modules) ≫ Z[S].map (Scheme.Modules.pullbackObjUnitIso z).hom
  have hb : b.inv.app B ≫ r.hom = H.map e.hom ≫
      dmDegreeZeroPullback (schemeStackMap z) D[V] D[S] (Z[V].obj (𝟙_ V.Modules)) ≫ I.map y := by
    apply (b.app B).inv_comp_eq.mpr
    exact (he z h hz).symm
  have hn := a.hom.naturality q
  simp only [Functor.comp_map] at hn
  have hc := seidelDegreeZeroComp D[Y] D[V] D[S] (schemeStackMap c) (schemeStackMap z)
    j hj A (U[z,S,V].map u ≫ y)
  rw [hb, H.map_comp, H.map_comp, H.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc (H.map e.inv), ← H.map_comp, Iso.inv_hom_id, H.map_id,
    Category.id_comp, ← Category.assoc (H.map (J.map u)), dmDegreeZeroPullback_naturality,
    Category.assoc, ← I.map_comp, ← Category.assoc, ← hn, Category.assoc]
  dsimp only [a, Iso.trans_hom, NatTrans.comp_app]
  rw [Category.assoc, hc]
end HodgeAtoms
