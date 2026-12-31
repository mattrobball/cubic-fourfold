module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart

import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_base
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.Concepts.torsor_total_space_cartesian_square
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Two representatives with the same first coordinate and image under the orbit
cover have the same evaluation. The marking is over the ground scheme. -/
theorem contact_chart_evaluation {U X B D W : Over S} (π : U ⟶ B) (p : W ⟶ B)
    (cover : U ⊗ X ⟶ W) (h : IsPullback cover (fst U X) p π)
    (u : D ⟶ U) (f : D ⟶ X) (i : D.left ≅ (U ⊗ X).left)
    (hu : u.left = i.hom ≫ (fst U X).left)
    (hc : (lift u f ≫ cover).left = i.hom ≫ cover.left) :
    i.inv ≫ f.left = (snd U X).left := by
  have hi : i.hom ≫ (U ⊗ X).hom = D.hom := by
    rw [← Over.w (fst U X), ← Category.assoc, ← hu, Over.w]
  let j : D ⟶ U ⊗ X := Over.homMk i.hom hi
  have he : lift u f = j := by
    apply h.hom_ext
    · exact Over.OverMorphism.ext hc
    · rw [lift_fst]
      exact Over.OverMorphism.ext hu
  have hf : f = j ≫ snd U X := by rw [← he, lift_snd]
  rw [hf, Over.comp_left]
  exact i.inv_hom_id_assoc _

/-- On the universal orbit test, the mixed chart supplies a section mapping to
the first projection, with marked evaluation equal to the second projection. -/
theorem contact_chart_section {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (F : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)))) F.val)
    (X : Over S) (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (rep : F.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (yr : StackOver.Hom (a.mixed (stackActionQuotientForget _ F A))
      (Rep ((Over.map a.pair.quotient.hom).obj Y)))
    (hpb : IsPullback cover (fst a.pair.torsorObject.E X)
      (Over.homMk Y.hom rfl : (Over.map a.pair.quotient.hom).obj Y ⟶ a.pair.quotient)
      a.pair.torsorObject.π)
    (hChart : MixedAssociatedBundleQuotientChart a F A X _ rep cover yr) :
    let G := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let q := stackActionQuotientForget G F A
    let P := stackActionQuotientSlicePresentation G F A
    let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let χ := (actionQuotientUnderlyingTestMarking G F A).val
    let U := a.pair.torsorObject.E
    let V := (U ⊗ X).left
    ∀ y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩,
    ((yr.left.app ⟨op V⟩).toFunctor.obj y).down.as = cover.left →
    let z := (map (a.toQuotient q).left).obj ⟨V, y⟩
    let w := W.obj z
    let t : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck :=
      ⟨a.pair.quotient, a.pair.torsorObject⟩
    ∃ (ρ : map (a.toQuotient q).left ⋙ R ⟶ (Functor.const _).obj t) (s : w.base.base ⟶ ((torsorTotalSpace G).obj w.base).X),
      s ≫ (torsorTotalProjection G).app w.base = 𝟙 _ ∧
      (s ≫ ((torsorTotalSpace G).map (ρ.app ⟨V, y⟩)).hom).left = χ.hom.app z ≫ (fst U X).left ∧
      let b := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) w.base.base s w.fiber
      let h := congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}) =>
        K.obj ⟨op w.base.base⟩) rep
      χ.inv.app z ≫ (show w.base.base ⟶ X from ((eqToHom h).toFunctor.obj b).down.as).left =
        (snd U X).left := by
  intro G q P W R χ U V y hy z w t
  let π := a.pair.torsorObject.π
  let b := (StackOver.twoFibreProductSnd q a.classifying).left
  let u := (fst U X).left
  have hcomm : ((b.app ⟨op V⟩).toFunctor.obj y).down.as = u ≫ π.left := by
    have hcov : cover.left ≫ Y.hom = u ≫ π.left := congrArg CommaMorphism.left hpb.w
    have h := contact_chart_base a F A X Y cover rep yr hcov hChart V y
    rw [hy, hcov] at h
    exact h
  let eobj : (StackOver.ofAlgSpace
      (Over.mk (Spaces.AlgSpace.ofScheme.map a.pair.torsorObject.E.hom))).X.toSchPseudofunctor.obj
      ⟨op V⟩ := ⟨⟨u⟩⟩
  let e : ((b.app ⟨op V⟩).toFunctor.obj y) ≅
      ((overStackMap π).app ⟨op V⟩).toFunctor.obj eobj :=
    eqToIso (by
      change ULift.up (Discrete.mk ((b.app ⟨op V⟩).toFunctor.obj y).down.as) =
        ULift.up (Discrete.mk (u ≫ π.left))
      exact congrArg (fun g => ULift.up (Discrete.mk g)) hcomm)
  let x₀ : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck := ⟨V, ⟨y, eobj, e⟩⟩
  -- Unpack `hChart` at `x₀` and compose with `Y.hom`.
  obtain ⟨ρc, sectionMap, _, hs, hpt⟩ :=
    MixedAssociatedBundleQuotientChart.unfold a F A X _ rep cover yr hChart
  obtain ⟨hu_eq, hcov_eq⟩ := hpt x₀
  refine ⟨ρc, sectionMap.app x₀, NatTrans.congr_app hs x₀, hu_eq, ?_⟩
  exact contact_chart_evaluation π _ cover hpb _ _ (χ.app z) hu_eq
    (hcov_eq.trans (congrArg (χ.hom.app z ≫ ·) hy))

end HodgeAtoms
