module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.torsor_lift
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.torsor_lift_witness
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- The projection of a mixed space to its base followed by a map of bases over the ground field, as
a map over the ground field, and its value at each test. -/
theorem exists_mixedBase_comp {m : ℕ} {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    {Q : StackOver S} (p : StackOver.Hom Q (quotientStackOver (Grp.X GT(m)) (Over.mk (𝟙 S))))
    (B : Over S) (b₀ : a.pair.quotient.left ⟶ B.left) (hb₀ : b₀ ≫ B.hom = a.pair.quotient.hom) :
    ∃ y : StackOver.Hom (a.mixed p) (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))),
      y.left = (StackOver.twoFibreProductSnd p a.classifying).left ≫ schemeStackMap b₀ ∧
      ∀ x, (show x.base ⟶ B.left from ((map y.left).obj x).fiber.down.as) =
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) ≫ b₀ := by
  obtain ⟨y, hy⟩ : ∃ y : StackOver.Hom (a.mixed p)
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))),
      y.left = (StackOver.twoFibreProductSnd p a.classifying).left.vcomp (schemeStackMap b₀) := by
    refine ⟨StackOver.Hom.mk' ((StackOver.twoFibreProductSnd p a.classifying).left.vcomp
      (schemeStackMap b₀)) (fun V x => ?_), rfl⟩
    refine Eq.trans ?_ ((StackOver.twoFibreProductSnd p a.classifying).str_app V x)
    change ((show V ⟶ a.pair.quotient.left from x.snd.down.as) ≫ b₀) ≫ B.hom =
      (show V ⟶ a.pair.quotient.left from x.snd.down.as) ≫ a.pair.quotient.hom
    rw [Category.assoc, hb₀]
  refine ⟨y, hy, fun x => ?_⟩
  rw [hy]
  rfl

/-- A map from a mixed space to the quotient of a second stack, with the torsors it classifies mapped
to the torsor of a second good pair over a map of the bases, lifts to the second mixed space over
that map of bases, compatibly with the chosen torsor maps. -/
theorem exists_mixedLift_over {m r : ℕ} {v d v' d' : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) m v d) (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    {Q : StackOver S} (p : StackOver.Hom Q (quotientStackOver (Grp.X GT(m)) (Over.mk (𝟙 S))))
    (F : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj GT(r)) F.val)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hb₀ : b₀ ≫ b.pair.quotient.hom = a.pair.quotient.hom)
    (WG : (stackActionQuotient GT(r) F A).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal GT(r) A)
    (hWG : WG = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation GT(r) F A).1 ⋙
      (stackActionQuotientSlicePresentation GT(r) F A).2.val.functor)
    (h : StackOver.Hom (a.mixed p) (stackActionQuotient GT(r) F A)) :
    let q := stackActionQuotientForget GT(r) F A
    let MA := (a.mixed p).X.toSchPseudofunctor
    let MB := (b.mixed q).X.toSchPseudofunctor
    let tG : (quotientSlice (GT(r)).X (Over.mk (𝟙 S))).CoGrothendieck :=
      ⟨b.pair.quotient, b.pair.torsorObject⟩
    let bmA := (StackOver.twoFibreProductSnd p a.classifying).left
    let bmB := (StackOver.twoFibreProductSnd q b.classifying).left
    let cB := (b.toQuotient q).left
    (∀ L : StackOver.Hom (b.mixed q) (b.mixed q),
      L.left.vcomp (StackOver.twoFibreProductFst q b.classifying).left =
        (StackOver.twoFibreProductFst q b.classifying).left →
      L.left.vcomp bmB = bmB → L.left.IsFiberwiseEquiv) →
    ∀ ρ : (map cB ⋙ WG) ⋙ CoGrothendieck.forget _ ⟶ (Functor.const _).obj tG,
      (∀ x, (totalProj (quotientSlice (GT(r)).X (Over.mk (𝟙 S)))).IsHomLift
        (show x.base ⟶ b.pair.quotient.left from x.fiber.snd.down.as) (ρ.app x)) →
    ∀ τ : (map h.left ⋙ WG) ⋙ CoGrothendieck.forget _ ⟶ (Functor.const _).obj tG,
      (∀ x, (totalProj (quotientSlice (GT(r)).X (Over.mk (𝟙 S)))).IsHomLift
        ((show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) ≫ b₀) (τ.app x)) →
      ∃ f : MA ⟶ MB, Nonempty (f ≫ cB ≅ h.left) ∧ f ≫ bmB = bmA ≫ schemeStackMap b₀ ∧
        ∀ x, ∃ i : (map cB).obj ((map f).obj x) ≅ (map h.left).obj x,
          i.hom.base = 𝟙 x.base ∧ (WG.map i.hom).base ≫ τ.app x = ρ.app ((map f).obj x) := by
  intro q MA MB tG bmA bmB cB twist ρ hρ τ hτ
  obtain ⟨y, hy, hyx⟩ := exists_mixedBase_comp a p b.pair.quotient b₀ hb₀
  subst hWG
  obtain ⟨g, ig, hgb, hgt⟩ := mixedLiftOfTorsorMap_witness b F A twist ρ hρ h y τ
    (fun x => by
      rw [hyx x]
      exact hτ x)
  exact ⟨g.left, ig, hgb.trans hy, hgt⟩

end HodgeAtoms
