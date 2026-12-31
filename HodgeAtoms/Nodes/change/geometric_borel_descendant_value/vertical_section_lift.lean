module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_principal_arrow
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_marked_lift
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open TauCeti.Stack.twoFiberProduct (fst snd lift iso)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtensionTotalComparison sliceExtension stackActionQuotientForget
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- On the principal cover at a fixed coordinate evaluation at the section
has unique lifting of arrows compatible with the chosen torsor map. -/
theorem principalStableMapSectionLift
    (Y : SmoothProjectiveComplexVariety) (H₀ : Grp (Over S)) [ModObj H₀.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver H₀) {r₀ : ℕ} (ρ₀ : GT(r₀) ⟶ H₀)
    (hr₀ : r₀ = 1 ∨ r₀ = 2) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r₀ v d) :
    let M := stableMapEquivariantChowStack Y H₀ hT n β ρ₀
    let q := stackActionQuotientForget GT(r₀) M.stack M.action
    let H := quotientSlice (GT(r₀)).X (Over.mk (𝟙 S))
    let P := stackActionQuotientSlicePresentation GT(r₀) M.stack M.action
    let c := map (a.toQuotient q).left
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let z := map (a.principalProjection q).left
    let χ := Functor.isoWhiskerLeft c (actionQuotientUnderlyingTestMarking GT(r₀) M.stack M.action).val
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
      (ψ : W ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ψ.app x)) →
      let D := (a.principalCover q).X.toSchPseudofunctor
      let J := z ⋙ W
      ∀ (s : PointedTorsorFamily (G := GT(r₀)) (J ⋙ Pseudofunctor.CoGrothendieck.forget _)),
        (∀ x : D.CoGrothendieck,
          (s.sec x ≫ ((torsorTotalSpace GT(r₀)).map (ψ.app (z.obj x))).hom).left =
            χ.hom.app (z.obj x) ≫ x.fiber.snd.down.as) →
        let X (x : D.CoGrothendieck) : M.stack.val.CoGrothendieck :=
          ⟨(J.obj x).base.base, coherentEquivariantMap_at GT(r₀) M.action
            ((torsorTotalSpace GT(r₀)).obj (J.obj x).base) _ (s.sec x) (J.obj x).fiber⟩
        ∃ (L : D.CoGrothendieck ⥤ M.stack.val.CoGrothendieck) (h : ∀ x, L.obj x = X x),
          (∀ {x y} (f : x ⟶ y),
            (eqToHom (h x).symm ≫ L.map f ≫ eqToHom (h y)).base = (J.map f).base.base) ∧
          ∀ (V : Scheme.{0}) (x y : D.obj ⟨op V⟩), x.snd.down.as = y.snd.down.as →
            ∀ (g : X ⟨V,x⟩ ⟶ X ⟨V,y⟩),
              g.base.left ≫ χ.hom.app (z.obj ⟨V,y⟩) = χ.hom.app (z.obj ⟨V,x⟩) →
              ∃! k : x ⟶ y, eqToHom (h ⟨V,x⟩).symm ≫
                L.map ((Pseudofunctor.CoGrothendieck.ι D V).map k) ≫ eqToHom (h ⟨V,y⟩) = g := by
  intro M q H P c W t z χ hM ψ hψ D J s hs X
  obtain ⟨L,h,hb,hl⟩ := markedTorsorSectionLift GT(r₀) M.action M.stack.property.1 J s
    (t := t) (Functor.whiskerLeft z ψ)
  refine ⟨L,h,hb,?_⟩
  intro V x y hu g hg
  refine hl (fun k : x ⟶ y => (Pseudofunctor.CoGrothendieck.ι D V).map k) g ?_ ?_
  · apply Over.OverMorphism.ext
    exact (hs ⟨V,x⟩).trans (by
      change χ.hom.app (z.obj ⟨V,x⟩) ≫ x.snd.down.as =
        g.base.left ≫ (s.sec ⟨V,y⟩ ≫ ((torsorTotalSpace GT(r₀)).map (ψ.app (z.obj ⟨V,y⟩))).hom).left
      rw [hs, ← Category.assoc, hg, hu])
  · intro m hm hr
    refine principalStableMapArrowLift Y H₀ n β hT ρ₀ hr₀ a hM ψ hψ V x y hu m ?_ hr
    exact (congrArg (fun b => b.left ≫ χ.hom.app (z.obj ⟨V,y⟩)) hm).trans hg

end HodgeAtoms
