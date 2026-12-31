module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.preimage
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.stable_base
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.factor
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_full_faithful
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms stableMapObjectProperty_isClosed
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- On each fibre the curve isomorphism of the base-change functor lies
over the canonical identification of test schemes. -/
theorem Stack.stableMapStrongBaseChange_pointwise {S B Y Z₀ : Scheme.{0}}
    (p : Y ⟶ B) (b : B ⟶ S) (q : Z₀ ⟶ S) (u : Y ⟶ Z₀) (n : ℕ) :
    let A := stableMapSlicePseudofunctor p n
    let D := stableMapSlicePseudofunctor q n
    ∀ (α : sliceExtension A ⟶ sliceExtension D),
      let X := sliceExtensionTotalComparison A
      let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
      ∀ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) →
      ∀ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (X.obj x).base.hom ≫ u) →
      ∀ V : Scheme.{0}, ∀ x : (sliceExtension A).obj ⟨op V⟩,
        let z := (α.app ⟨op V⟩).toFunctor.obj x
        let ξ := x.val.fiber.obj.of.obj
        let ζ := z.val.fiber.obj.of.obj
        let h : z.val.base.left = x.val.base.left := z.property.trans x.property.symm
        ∃ k : ζ.curve.total ≅ ξ.curve.total,
          k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom h ∧
          (∀ a, ζ.curve.marking a ≫ k.hom = eqToHom h ≫ ξ.curve.marking a) ∧
          ζ.map ≫ pullback.fst q z.val.base.hom =
            k.hom ≫ ξ.map ≫ pullback.fst p x.val.base.hom ≫ u := by
  intro A D α X Z r hr e he V x z ξ ζ h
  let w : (sliceExtension A).CoGrothendieck := ⟨V,x⟩
  have hb : (r.hom.app w).left = eqToHom h := by
    apply (cancel_mono (eqToHom (show x.val.base.left = V from x.property))).mp
    rw [eqToHom_trans]
    exact hr w
  obtain ⟨hk,hm,hj⟩ := he w
  rw [hb] at hk hm
  exact ⟨e w,hk,hm,hj⟩

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- Transport between natural mixed families over an associated bundle
map with a compatible map of principal coordinates. -/
theorem naturalMixedStableMap_transport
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
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E) (u : Y.left ⟶ Z.left)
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
      (_ : Nonempty ((Ψ ≫ sliceToBase (stableMapSlicePseudofunctor Z.hom n)) ≅
        (StackOver.twoFibreProductSnd q b.classifying).left))
      (_ : IsNaturalMixedStableMap X G hG σ n β a Y c Φ)
      (_ : IsNaturalMixedStableMap X H hH ρ n β b Z c' Ψ)
      (α : D ⟶ E),
      (∀ V : Scheme.{0}, ∀ x : D.obj ⟨op V⟩,
        let z := (α.app ⟨op V⟩).toFunctor.obj x
        let ξ := x.val.fiber.obj.of.obj
        let ζ := z.val.fiber.obj.of.obj
        let h : z.val.base.left = x.val.base.left := z.property.trans x.property.symm
        ∃ k : ζ.curve.total ≅ ξ.curve.total,
          k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom h ∧
          (∀ i, ζ.curve.marking i ≫ k.hom = eqToHom h ≫ ξ.curve.marking i) ∧
          ζ.map ≫ pullback.fst Z.hom z.val.base.hom =
            k.hom ≫ ξ.map ≫ pullback.fst Y.hom x.val.base.hom ≫ u) →
      ∃ f : A ⟶ B, Nonempty (f ≫ Ψ ≅ Φ ≫ α) := by
  intro M N p q A B D E hB Φ Ψ hb hΦ hΨ α hα
  have := a.pair.torsorObject.isTorsor.isFlat
  have := a.pair.torsorObject.isTorsor.isSurjective
  have := a.pair.torsorObject.isTorsor.locallyOfFinitePresentation
  have : B.IsStack Scheme.fppfTopology := (b.mixed q).X.isStack
  have : E.IsPrestack Scheme.fppfTopology := (stableMapSliceExtension_groupoid_prestack Z n).2
  refine factor_of_principalCover a.pair.torsorObject.π.left
    (StackOver.twoFibreProductSnd p a.classifying).left (Φ ≫ α) Ψ
    (naturalMixedStableMap_fullFaithful X H n β hH ρ hr b Z c' hsq hB Ψ hb hΨ) ?_
  intro V y w hw
  let x := (Φ.app ⟨op V⟩).toFunctor.obj y
  let z := (α.app ⟨op V⟩).toFunctor.obj x
  obtain ⟨t,ht,hd,k,hk,hm,j,ju,jx,jy⟩ :=
    naturalMixedStableMap_chart X G n β hG σ a Y c Φ hΦ V y w hw
  obtain ⟨e,he,hem,hey⟩ := hα V x
  have hf : (l ▷ X.over).left ≫ (fst b.pair.torsorObject.E X.over).left =
      (fst a.pair.torsorObject.E X.over).left ≫ l.left :=
    congrArg Over.Hom.left (whiskerRight_fst l X.over)
  have hs : (l ▷ X.over).left ≫ (snd b.pair.torsorObject.E X.over).left =
      (snd a.pair.torsorObject.E X.over).left :=
    congrArg Over.Hom.left (whiskerRight_snd l X.over)
  suffices ∃ y' : B.obj ⟨op V⟩, y'.snd.down.as = (w ≫ l.left) ≫ b.pair.torsorObject.π.left ∧
      Nonempty ((Ψ.app ⟨op V⟩).toFunctor.obj y' ≅ z) by
    obtain ⟨y',_,i⟩ := this
    exact ⟨y',i⟩
  refine naturalMixedStableMap_chart_preimage X H n β hH ρ hr b Z c' hsq hB Ψ hΨ
    V (w ≫ l.left) z t ht hd (e ≪≫ k) ?_ ?_ (j ≫ (l ▷ X.over).left) ?_ ?_ ?_
  · rw [Iso.trans_hom, Category.assoc, hk, ← Category.assoc, he, Category.assoc, eqToHom_trans]
  · intro i
    rw [Iso.trans_hom, ← Category.assoc, hem, Category.assoc, hm, ← Category.assoc, eqToHom_trans]
  · rw [Category.assoc, hf, ← Category.assoc, ju]
    simp only [Category.assoc]
  · rw [Category.assoc, hs, jx]
  · rw [hey, ← Category.assoc _ _ u, jy, Iso.trans_hom]
    simp only [Category.assoc, hc]

end HodgeAtoms
