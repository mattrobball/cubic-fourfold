module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.stable_base
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.principal_lift
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.mixed_descend
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.quotient_lift
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_cover
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_full_faithful
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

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
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A map between the bases of two families on the slice which commutes with the comparisons of the
bases with one test is the map given by an equality of schemes. -/
theorem totalComparison_left_eqToHom {B B' : Scheme.{0}} (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (F' : LocallyDiscrete (Over B')ᵒᵖ ⥤ᵖ Cat.{0, 1}) (α : sliceExtension F ⟶ sliceExtension F')
    (x : (sliceExtension F).CoGrothendieck)
    (f : ((sliceExtensionTotalComparison F').obj ((map α).obj x)).base.left ⟶
      ((sliceExtensionTotalComparison F).obj x).base.left)
    (h : f ≫ (sliceExtensionTotalComparisonProjection F).hom.app x =
      (sliceExtensionTotalComparisonProjection F').hom.app ((map α).obj x)) :
    ∃ hb, f = eqToHom hb := by
  refine ⟨((map α).obj x).fiber.property.trans x.fiber.property.symm, ?_⟩
  apply (cancel_mono (eqToHom (show ((sliceExtensionTotalComparison F).obj x).base.left = x.base
    from x.fiber.property))).mp
  rw [eqToHom_trans]
  exact h

attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison

/-- Two maps to a space with a fully faithful family agree over a cover when the pulled-back
family of the first is a transported family and that of the second is so over the cover. -/
theorem cover_iso_of_family {P P' A B D E : SchPseudofunctor.{0}} (zA : P ⟶ A) (zB : P' ⟶ B)
    (Λ : P ⟶ P') (Φ : A ⟶ D) (Ψ : B ⟶ E) (α : D ⟶ E) (f g : A ⟶ B)
    (hff : ∀ V : Scheme.{0}, (Ψ.app ⟨op V⟩).toFunctor.Full ∧ (Ψ.app ⟨op V⟩).toFunctor.Faithful)
    (i : f ≫ Ψ ≅ Φ ≫ α) (hΛ : Λ ≫ zB = zA ≫ g) (c : Λ ≫ zB ≫ Ψ ≅ zA ≫ Φ ≫ α) :
    Nonempty (zA ≫ f ≅ zA ≫ g) := by
  obtain ⟨j⟩ := family_cover_iso zA zB Λ Φ Ψ α f g i hΛ c
  refine cancel_fullyFaithful_iso _ _ Ψ (fun V => ?_) j
  have h₁ := (hff V.as.unop).1
  have h₂ := (hff V.as.unop).2
  exact @Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ h₁ h₂

/-- The transport of natural mixed families between two good pairs commutes with the change of
group on the action quotients. -/
theorem naturalMixedStableMap_quotientCell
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
    (hsq : IsPullback c'.left (fst b.pair.torsorObject.E X.over).left Z.hom b.pair.torsorObject.π.left)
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
    ∀ (_ : IsSeparatedDMFiniteType (b.mixed q))
      (Φ : A ⟶ D) (Ψ : B ⟶ E)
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
      ∀ R : L ⋙ CoGrothendieck.forget (stableMapSlicePseudofunctor Z.hom n) ≅
        T ⋙ CoGrothendieck.forget (stableMapSlicePseudofunctor Y.hom n) ⋙ Over.map b₀,
      (∀ x, (R.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection (stableMapSlicePseudofunctor Y.hom n)).hom.app x =
        (sliceExtensionTotalComparisonProjection (stableMapSlicePseudofunctor Z.hom n)).hom.app ((map α).obj x)) →
      ∀ e : ∀ x, (L.obj x).fiber.obj.of.obj.curve.total ≅ (T.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap (stableMapObjectProperty Z.hom n) (L.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap (stableMapObjectProperty Y.hom n) (T.map f)) →
      (∀ x, (e x).hom ≫ (T.obj x).fiber.obj.of.obj.curve.toBase =
          (L.obj x).fiber.obj.of.obj.curve.toBase ≫ (R.hom.app x).left ∧
        (∀ a, (L.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (R.hom.app x).left ≫ (T.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (L.obj x).fiber.obj.of.obj.map ≫ pullback.fst Z.hom (L.obj x).base.hom =
          (e x).hom ≫ (T.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (T.obj x).base.hom ≫ u) →
      ∀ (κ : N.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj GT(r))
          (stackActionQuotientSliceStack GT(r) N.stack N.action).val).action)
        (_ : IsTorsorQuotientCoconeEvaluationId GT(r) N.stack
          (stackActionQuotientSliceStack GT(r) N.stack N.action) N.action κ (𝟙 _))
        (_ : M.action = N.action.restrictGroup (yonedaGrp.map φ))
        (δ : StackOver.Hom (stackActionQuotient GT(m) M.stack M.action)
          (stackActionQuotient GT(r) N.stack N.action))
        (_ : HEq δ (stackActionQuotientChangeGroupMap GT(r) φ N.stack N.action κ))
        (f : A ⟶ B), Nonempty (f ≫ Ψ ≅ Φ ≫ α) →
        Nonempty ((f ≫ (StackOver.twoFibreProductSnd q b.classifying).left :
            A ⟶ (schemeStack b.pair.quotient.left).toSchPseudofunctor) ≅
          (StackOver.twoFibreProductSnd p a.classifying).left ≫ schemeStackMap b₀) →
        Nonempty ((f ≫ (b.toQuotient q).left :
            A ⟶ (stackActionQuotient GT(r) N.stack N.action).X.toSchPseudofunctor) ≅
          (a.toQuotient p).left ≫ δ.left) := by
  intro M N p q A B D E hB Φ Ψ ha hb hΦ hΨ α hbase T L R hR e hen hk κ hκ hA δ hδ f hf hfb
  -- transport of curves over the identification of tests
  choose hbl hRl using fun x => totalComparison_left_eqToHom (stableMapSlicePseudofunctor Y.hom n)
    (stableMapSlicePseudofunctor Z.hom n) α x (R.hom.app x).left (hR x)
  simp only [hRl] at hk
  let zA : (a.principalCover p).X.toSchPseudofunctor ⟶ A := (a.principalProjection p).left
  obtain ⟨g, Λ, ⟨ig⟩, hgb, hΛ, ⟨cmp⟩⟩ := naturalMixedStableMap_changeGroup_lift X G H n β hG hH σ ρ hr
    a b Y Z c c' φ l u b₀ hb₀ hl hla hc Φ Ψ ha hb hΦ hΨ α hbase hbl e hen hk κ hκ hA δ hδ
  obtain ⟨i⟩ := hf
  -- cancel the second family, then descend from the principal cover
  have cov : Nonempty (zA ≫ f ≅ zA ≫ g) :=
    cover_iso_of_family _ _ Λ Φ Ψ α f g (fun V =>
      naturalMixedStableMap_fullFaithful X H n β hH ρ hr b Z c' hsq hB Ψ hb hΨ V) i hΛ cmp
  have : GeometricallyConnected a.pair.torsorObject.π.left := torusPair_principal_geometricallyConnected a
  have : Flat a.pair.torsorObject.π.left := a.pair.torsorObject.isTorsor.isFlat
  have : LocallyOfFinitePresentation a.pair.torsorObject.π.left :=
    a.pair.torsorObject.isTorsor.locallyOfFinitePresentation
  obtain ⟨jf⟩ := hfb
  obtain ⟨w⟩ := mixedIso_of_connected_cover b q hB (StackOver.twoFibreProductSnd p a.classifying).left
    a.pair.torsorObject.π.left f g ⟨jf ≪≫ eqToIso hgb.symm⟩ cov
  exact ⟨Bicategory.whiskerRightIso w (b.toQuotient q).left ≪≫ ig⟩

end HodgeAtoms
