module
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_differential.assembly.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_comparison.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_comparison.api
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "SmallRing" X:arg => structureSheafCommRing (schemeStack X).toSchPseudofunctor
local notation "ε" => etaleZariskiRingedToposMorphism
local notation "S" => Spec (CommRingCat.of ℂ)
open CategoryTheory.Sheaf TopologicalSpace
local notation "ηg" g:arg => inducedEtaleRingedToposMorphism (schemeStackMap g)
  (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj _))
local notation "Zg" g:arg => zariskiLiftedRingedToposMorphism.{0,1} g
local notation "under" R:arg => (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose _ (forget AddCommGrpCat.{1}))

local notation "ringOf" g:arg => (RingedToposMorphism.ringedInverseDirectAdjunction
  (g).geometric).homEquiv _ _ (g).structureMap

attribute [local instance high] instHasWeakSheafifyOfHasSheafify

unseal dmModulePullback in
/-- Transposing a map of stack modules gives the transpose in the underlying ringed topos. -/
theorem bigJFixed_dm_transpose {X : StackInGroupoids.{0}}
    (a : StackInGroupoids.Hom X X) (h : IsDeligneMumford X)
    (N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (D : (dmModulePullback a h h).obj N ⟶ N) :
    (dmModulePullbackAdj a h h).homEquiv _ _ D =
      (modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism a h h)).homEquiv N N D := by
  have aux {C B : Type 2} [Category.{1} C] [Category.{1} B] {L L' : C ⥤ B} {R : B ⥤ C}
      {u : L ⊣ R} {v : L' ⊣ R} (hl : L = L') (hv : HEq u v)
      {P : C} {Q : B} {f : L.obj P ⟶ Q} {f' : L'.obj P ⟶ Q} (hf : HEq f f') :
      u.homEquiv P Q f = v.homEquiv P Q f' := by
    subst L'
    cases hv
    cases hf
    rfl
  exact aux (u := dmModulePullbackAdj a h h) (v := modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism a h h)) (f := D) (f' := D) (dmModulePullback_def a h h) (dmModulePullbackAdj_heq a h h) HEq.rfl

unseal dmModulePullback in
/-- The section formula for the stack differential gives a commuting square
of underlying sheaves of types. -/
theorem bigJFixed_smooth_formula {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom X X) (p : StackInGroupoids.Hom X Y) :
    let φ := inducedEtaleRingedToposMorphism p hY hX
    let η := inducedEtaleRingedToposMorphism g hX hX
    let N := (sheafDifferentialPair φ.structureMap).1
    let W := under (structureSheafCommRing X.toSchPseudofunctor)
    let d : (sheafCompose _ (forget CommRingCat.{1})).obj (structureSheafCommRing X.toSchPseudofunctor) ⟶ W.obj N :=
      ⟨{ app := fun _ => TypeCat.ofHom (fun z => (sheafDifferentialPair φ.structureMap).2.d z)
         naturality := fun _ _ f => by
           ext z
           exact (sheafDifferentialPair φ.structureMap).2.d_map f z }⟩
    ∀ D : (modulePullback _ _ η).obj N ⟶ N,
      DmRelativeDifferentialOnSections hY hX hY hX p
        p g D →
      d ≫ W.map ((modulePullbackDirectImageAdjunction _ _ η).homEquiv _ _ D) ≫
        (eqToIso (moduleDirectImage_comp_underlying η)).hom.app N =
      (sheafCompose _ (forget CommRingCat.{1})).map
        ((RingedToposMorphism.ringedInverseDirectAdjunction η.geometric).homEquiv _ _
          η.structureMap) ≫ η.geometric.R.map d := by
  refine fun D hD => ?_
  have h := bigJFixed_etale_derivative hX hY g p D hD
  rw [bigJFixed_dm_transpose] at h
  exact h

/-- The canonical Zariski presheaf comparison evaluates to the derivative
after direct image of the etale derivation. -/
theorem bigJFixed_smooth_sections (X : Scheme.{0}) [X.Over S] :
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap (X ↘ S))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
  let d : (sheafCompose _ (forget CommRingCat.{1})).obj (SmallRing X) ⟶
      (under (SmallRing X)).obj (sheafDifferentialPair φ.structureMap).1 :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun z => (sheafDifferentialPair φ.structureMap).2.d z)
       naturality := fun _ _ f => by
         ext z
         exact (sheafDifferentialPair φ.structureMap).2.d_map f z }⟩
  ∃ b : uliftModulePresheaf.{1} X.ringCatSheaf.obj (X.relativeDifferentials ℂ).val ≅
      schemeEtaleZariskiModulePresheaf X (sheafDifferentialPair φ.structureMap).1,
    ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      let V := op (AsSmall.equiv.functor.obj U)
      b.hom.app (op U) (ULift.up ((X.universalDerivation ℂ).d x)) =
        ((ε X).geometric.R.map d).hom.app V ((ringOf (ε X)).hom.app V (ULift.up x)) := by
  have hc := ordinarySchemeEtaleDegreeZeroComparisonIsoExists (R := CommRingCat.of ℂ)
    (Iso.refl S) (X ↘ S)
  dsimp only at hc
  obtain ⟨b, hb⟩ := hc
  refine ⟨b, ?_⟩
  intro U x
  exact hb U x

unseal dmModulePullback in
/-- On a smooth scheme the sectionwise stack differential is identified
with the realized cotangent map. -/
theorem bigJFixed_smooth_differential {X : Scheme.{0}} [X.Over S] (g : X ⟶ X)
    [g.IsOver S] [Smooth (X ↘ S)] :
    let hX := schemeStack_isDeligneMumford X
    let hS := schemeStack_isDeligneMumford S
    let p := schemeStackMap (X ↘ S)
    let a := schemeStackMap g
    let N := (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hS hX).structureMap).1
    ∀ D : (dmModulePullback a hX hX).obj N ⟶ N,
      DmRelativeDifferentialOnSections hS hX hS hX p p a D →
      ∃ E : N ≅ (normalChartEtaleModule X).obj (X.relativeDifferentials ℂ),
        D ≫ E.hom = (dmModulePullback a hX hX).map E.hom ≫
          (bigJFixed_pullback_comparison g).inv.app (X.relativeDifferentials ℂ) ≫
          (normalChartEtaleModule X).map (cotangentMap ℂ g) := by
  refine fun D hD => ?_
  have hc := bigJFixed_smooth_sections X
  dsimp only at hc
  obtain ⟨b, hb⟩ := hc
  have hq := dmDifferentialPair_isQuasicoherent (schemeStackMap (X ↘ S)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S))
  have hd := bigJFixed_smooth_formula (X := schemeStack X) (Y := schemeStack S) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)) (schemeStackMap g) (schemeStackMap (X ↘ S)) D hD
  have h0 := @bigJFixed_scheme_realization X (inferInstance : X.Over S) g inferInstance inferInstance
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap (X ↘ S))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))).structureMap).1 b hq
  have h1 := h0 D
  let φ := inducedEtaleRingedToposMorphism (schemeStackMap (X ↘ S))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
  let d : (sheafCompose _ (forget CommRingCat.{1})).obj (SmallRing X) ⟶
      (under (SmallRing X)).obj (sheafDifferentialPair φ.structureMap).1 :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun z => (sheafDifferentialPair φ.structureMap).2.d z)
       naturality := fun _ _ f => by
         ext z
         exact (sheafDifferentialPair φ.structureMap).2.d_map f z }⟩
  have h2 := h1 d hd
  have h := h2 hb
  obtain ⟨E, he⟩ := h
  refine ⟨E, ?_⟩
  have hi : (bigJFixed_pullback_comparison g).inv.app (X.relativeDifferentials ℂ) =
      (normalChartEtaleModulePullbackComparison g).inv.app (X.relativeDifferentials ℂ) := by
    change 𝟙 _ ≫ (normalChartEtaleModulePullbackComparison g).inv.app _ = _
    rw [Category.id_comp]
  rw [hi]
  exact he

end HodgeAtoms
