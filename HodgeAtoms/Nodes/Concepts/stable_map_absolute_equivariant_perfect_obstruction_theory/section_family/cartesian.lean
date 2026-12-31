module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.slice
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.chart
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.specialize.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.pointed.marked
public import HodgeAtoms.Nodes.Concepts.good_pair_universal_torsor_section
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.curve
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.section_family.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.principal_atlas

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

attribute [local irreducible] stackActionQuotientForget actionQuotientUnderlyingTestMarking
/-- An isomorphism over an identification of the test followed by a second identification is an
isomorphism over an identification of the test. -/
theorem total_iso_of_factor {B : Scheme.{0}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {y a : F.CoGrothendieck} {T : Scheme.{0}} {c : y.base.left ⟶ T} (hc : ∃ h, c = eqToHom h)
    {h' : T = a.base.left} (h : ∃ e : y ≅ a, e.hom.base.left = c ≫ eqToHom h') :
    ∃ e : y ≅ a, ∃ h, e.hom.base.left = eqToHom h := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  rw [he]
  exact eqToHom_comp_of hc ⟨_, rfl⟩

/-- Two objects of a total category isomorphic to a third one over identifications of the test are
isomorphic over an identification of the test. -/
theorem total_iso_of_common {B : Scheme.{0}} {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {y a b : F.CoGrothendieck} (h₁ : ∃ e : y ≅ a, ∃ h, e.hom.base.left = eqToHom h)
    (h₂ : ∃ e : y ≅ b, ∃ h, e.hom.base.left = eqToHom h) :
    ∃ e : a ≅ b, ∃ h, e.hom.base.left = eqToHom h := by
  obtain ⟨e₁, h₁⟩ := h₁
  obtain ⟨e₂, h₂⟩ := h₂
  have h : e₁.hom.base.left ≫ e₁.inv.base.left = 𝟙 _ :=
    congrArg (fun f : y ⟶ y => f.base.left) e₁.hom_inv_id
  exact ⟨e₁.symm ≪≫ e₂, eqToHom_comp_of (eqToHom_of_comp_left h₁ ⟨rfl, h⟩) h₂⟩

/-- Apply a test for maps on the principal cover to the map given by the values at the section of
the marked chart. If maps with a 2-Cartesian square are determined by their values, the square of
this map over the total space of the torsor is 2-Cartesian. -/
theorem goodPairMarkedSection_cartesian_of_test {r : ℕ}
    (a : EdidinGrahamStablePair (K := ℂ) r 1 0)
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj GTor(r)) X.val) :
    let q := stackActionQuotientForget GTor(r) X A
    let P := stackActionQuotientSlicePresentation GTor(r) X A
    let H := quotientSlice (GTor(r)).X (Over.mk (𝟙 S))
    let c := map (a.toQuotient q).left
    let z := map (a.principalProjection q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let R := W ⋙ Pseudofunctor.CoGrothendieck.forget _
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let E := torsorTotalSpace GTor(r) ⋙ Mod.forget (D := Over S) (GTor(r)).X
    let χ := Functor.isoWhiskerLeft (z ⋙ c) (actionQuotientUnderlyingTestMarking GTor(r) X A).val
    let N := StackOver.ofSlice X.val X.property.1 X.property.2
    let U := a.pair.torsorObject.E
    let w : (a.principalCover q).X.toSchPseudofunctor ⟶ (schemeStack U.left).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{1, 0} (StackOver.twoFibreProductSnd q a.classifying).left
        (schemeStackMap a.pair.torsorObject.π.left)
    ∀ R₀ : ((a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val) → Prop,
    goodPairSectionTest a X A R₀ →
    (∀ p₀ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val,
      IsTwoCartesian (A := (a.principalCover q).X) (B := N.X) (C := schemeStack U.left)
        (D := schemeStack S) p₀ w N.toBase (schemeStackMap U.hom) →
      (∀ x, ∃ e : (sliceExtensionTotalComparison X.val).obj ((map p₀).obj x) ≅
          (sliceExtensionTotalComparison X.val).obj ((map p).obj x),
        ∃ h, e.hom.base.left = eqToHom h) → Nonempty (p₀ ≅ p)) →
    ∀ L : Prop,
    (∀ (ρs : R ⟶ (Functor.const _).obj t)
      (sectionMap : (z ⋙ R) ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ (z ⋙ R) ⋙ E),
      (∀ x, (totalProj H).IsHomLift (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ρs.app x)) →
      sectionMap ≫ Functor.whiskerLeft (z ⋙ R) (torsorTotalProjection GTor(r)) = 𝟙 _ →
      (∀ x, (sectionMap.app x ≫ E.map (ρs.app (z.obj x))).left =
        χ.hom.app x ≫ x.fiber.snd.down.as) →
      ∀ p : (a.principalCover q).X.toSchPseudofunctor ⟶ sliceExtension X.val,
      R₀ p →
      IsTwoCartesian (A := (a.principalCover q).X) (B := N.X) (C := schemeStack U.left)
        (D := schemeStack S) p w N.toBase (schemeStackMap U.hom) →
      Nonempty (((a.principalProjection q).left ≫ (a.toQuotient q).left :
          (a.principalCover q).X.toSchPseudofunctor ⟶
            (stackActionQuotient GTor(r) X A).X.toSchPseudofunctor) ≅
        (p ≫ (stackActionQuotientAtlasMap GTor(r) X A).left)) →
      (∀ x,
        let w := W.obj (z.obj x)
        let V := w.base.base
        let y := coherentEquivariantMap_at GTor(r) A ((torsorTotalSpace GTor(r)).obj w.base) V
          (sectionMap.app x) w.fiber
        ∃ e : (⟨V, y⟩ : Pseudofunctor.CoGrothendieck X.val) ≅
          (sliceExtensionTotalComparison X.val).obj ((map p).obj x),
          e.hom.base.left = χ.hom.app x ≫ eqToHom ((map p).obj x).fiber.2.symm) → L) → L := by
  intro q P H c z W R t E χ N U w R₀ ht huniq L step
  obtain ⟨ρs, hρ, s, hs, hu, p₀, hsq, hval⟩ := goodPairMarkedChart_slice a X A
  refine goodPairMarkedSection_of_section a X A L ρs s hρ hs hu (fun p j hj ha he => ?_)
  have hχ (x) : ∃ h, χ.hom.app x = eqToHom h :=
    ⟨_, (actionQuotientUnderlyingTestMarking GTor(r) X A).property ((z ⋙ c).obj x)⟩
  have hi := huniq p₀ p hsq fun x => total_iso_of_common (hval x) (total_iso_of_factor (hχ x) (he x))
  exact step ρs s hρ hs hu p (goodPairSectionTest_apply a X A R₀ ht ρs s hρ hs hu p j hj)
    (isTwoCartesian_of_iso_top_bot hi.some (Iso.refl _) hsq) ha he

end HodgeAtoms
