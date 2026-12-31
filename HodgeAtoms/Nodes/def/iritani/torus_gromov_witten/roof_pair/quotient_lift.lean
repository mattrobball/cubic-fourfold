module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.stable_base
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.quotient_lift_general
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.twist_low
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_data.api
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_cover_product
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base.fibre_product_lift

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Along a change of group and a map of good pairs, natural families of stable maps to two
associated bundles are related over the principal covers by a map of the mixed spaces, and this map
lies over the change of group map of the action quotients. -/
theorem naturalMixedStableMap_changeGroup_lift
    (X : SmoothProjectiveComplexVariety) (G H : Grp (Over S))
    [ModObj G.X X.over] [ModObj H.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hG : IsSplitTorusOver G) (hH : IsSplitTorusOver H)
    {m r : ℕ} (σ : GT(m) ⟶ G) (ρ : GT(r) ⟶ H) (hr : r = 1 ∨ r = 2)
    {v d v' d' : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    (Y : Over a.pair.quotient.left) (Z : Over b.pair.quotient.left)
    (c : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (c' : b.pair.torsorObject.E ⊗ X.over ⟶ (Over.map b.pair.quotient.hom).obj Z)
    (φ : GT(m) ⟶ GT(r))
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E) (u : Y.left ⟶ Z.left)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hb₀ : b₀ ≫ b.pair.quotient.hom = a.pair.quotient.hom)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (hla : (φ.hom.hom ⊗ₘ (show ((torsorTotalSpace GT(m)).obj ⟨a.pair.quotient, a.pair.torsorObject⟩).X ⟶
        ((torsorTotalSpace GT(r)).obj ⟨b.pair.quotient, b.pair.torsorObject⟩).X from l)) ≫
          ((torsorTotalSpace GT(r)).obj ⟨b.pair.quotient, b.pair.torsorObject⟩).mod.smul =
      ((torsorTotalSpace GT(m)).obj ⟨a.pair.quotient, a.pair.torsorObject⟩).mod.smul ≫ l)
    (hc : c.left ≫ u = (l ▷ X.over).left ≫ c'.left) :
    let M := stableMapEquivariantChowStack X G hG n β σ
    let N := stableMapEquivariantChowStack X H hH n β ρ
    let p := stackActionQuotientForget GT(m) M.stack M.action
    let q := stackActionQuotientForget GT(r) N.stack N.action
    let A := (a.mixed p).X.toSchPseudofunctor
    let B := (b.mixed q).X.toSchPseudofunctor
    let D := sliceExtension (stableMapSlicePseudofunctor Y.hom n)
    let E := sliceExtension (stableMapSlicePseudofunctor Z.hom n)
    let zA := (a.principalProjection p).left
    let zB := (b.principalProjection q).left
    ∀ (Φ : A ⟶ D) (Ψ : B ⟶ E)
      (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅
        (StackOver.twoFibreProductSnd p a.classifying).left))
      (_ : Nonempty ((Ψ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅
        (StackOver.twoFibreProductSnd q b.classifying).left))
      (_ : IsNaturalMixedStableMap X G hG σ n β a Y c Φ)
      (_ : IsNaturalMixedStableMap X H hH ρ n β b Z c' Ψ)
      (α : D ⟶ E)
      (_ : (α ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅
        sliceToBase (stableMapSlicePseudofunctor Y.hom n) ≫ schemeStackMap b₀),
      let T := sliceExtensionTotalComparison (stableMapSlicePseudofunctor Y.hom n)
      let L := map α ⋙ sliceExtensionTotalComparison (stableMapSlicePseudofunctor Z.hom n)
      ∀ (hb : ∀ x, (L.obj x).base.left = (T.obj x).base.left)
        (e : ∀ x, (L.obj x).fiber.obj.of.obj.curve.total ≅ (T.obj x).fiber.obj.of.obj.curve.total),
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap (stableMapObjectProperty Z.hom n) (L.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty Y.hom n) (T.map f)) →
      (∀ x, (e x).hom ≫ (T.obj x).fiber.obj.of.obj.curve.toBase =
          (L.obj x).fiber.obj.of.obj.curve.toBase ≫ eqToHom (hb x) ∧
        (∀ a, (L.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          eqToHom (hb x) ≫ (T.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (L.obj x).fiber.obj.of.obj.map ≫ pullback.fst Z.hom (L.obj x).base.hom =
          (e x).hom ≫ (T.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (T.obj x).base.hom ≫ u) →
      ∀ (κ : N.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj GT(r))
          (stackActionQuotientSliceStack GT(r) N.stack N.action).val).action)
        (_ : IsTorsorQuotientCoconeEvaluationId GT(r) N.stack
          (stackActionQuotientSliceStack GT(r) N.stack N.action) N.action κ (𝟙 _))
        (_ : M.action = N.action.restrictGroup (yonedaGrp.map φ))
        (δ : StackOver.Hom (stackActionQuotient GT(m) M.stack M.action)
          (stackActionQuotient GT(r) N.stack N.action))
        (_ : HEq δ (stackActionQuotientChangeGroupMap GT(r) φ N.stack N.action κ)),
        ∃ (f : A ⟶ B) (Λ : (a.principalCover p).X.toSchPseudofunctor ⟶
            (b.principalCover q).X.toSchPseudofunctor),
          Nonempty ((f ≫ (b.toQuotient q).left :
            A ⟶ (stackActionQuotient GT(r) N.stack N.action).X.toSchPseudofunctor) ≅
              (a.toQuotient p).left ≫ δ.left) ∧
          f ≫ (StackOver.twoFibreProductSnd q b.classifying).left =
            (StackOver.twoFibreProductSnd p a.classifying).left ≫ schemeStackMap b₀ ∧
          Λ ≫ zB = zA ≫ f ∧ Nonempty (Λ ≫ zB ≫ Ψ ≅ zA ≫ Φ ≫ α) := by
  intro M N p q A B D E zA zB Φ Ψ ha hb₁ hΦ hΨ α hbase T L hb e hen he κ hκ hA δ hδ
  let := degreeStableMapProperty_isClosed X n β
  let PH := stackActionQuotientSlicePresentation GT(m) M.stack M.action
  let PG := stackActionQuotientSlicePresentation GT(r) N.stack N.action
  let WH := sliceExtensionTotalComparison PH.1 ⋙ PH.2.val.functor
  let WG := sliceExtensionTotalComparison PG.1 ⋙ PG.2.val.functor
  let χH := actionQuotientUnderlyingTestMarking GT(m) M.stack M.action
  let χG := actionQuotientUnderlyingTestMarking GT(r) N.stack N.action
  obtain ⟨pp, jj, sq⟩ := principalCover_stableMap_product_square_of_action X G n β hG σ a
  exact mixedFamily_changeGroup_lift X.over n (degreeStableMapProperty X n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} X n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} X n β) N.action M.action a b φ κ hκ hA δ hδ
    l b₀ hb₀ hl hla WH rfl WG rfl χH.val (fun x => ⟨_, χH.property x⟩) χG.val
    (fun x => ⟨_, χG.property x⟩) Y Z (stableMapObjectProperty Z.hom n)
    (stableMapObjectProperty Y.hom n) c'.left c.left u hc α hb e hen he hbase
    (mixedProjectionTwist_lowRank X H hH ρ hr n β b)
    (mixedPrincipalNatural X n β a.pair.torsorObject.E pp _ jj sq) Φ Ψ ha hb₁
    (IsNaturalMixedStableMap.exists_chart X G hG σ n β a Y c Φ hΦ)
    (IsNaturalMixedStableMap.exists_chart X H hH ρ n β b Z c' Ψ hΨ)

end HodgeAtoms
