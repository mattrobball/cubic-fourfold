module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_preimage
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_section_realization
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.principal_pointwise
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_principal
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor_public.homOfEq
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
attribute [local irreducible] stableMapEquivariantChowStack actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation sliceExtensionTotalComparison sliceExtension stackActionQuotientForget
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- On the principal cover at a fixed coordinate the marked family
realizes each stable map up to an isomorphism over the test. -/
theorem principalStableMapFamilyPreimage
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
      let R := J ⋙ Pseudofunctor.CoGrothendieck.forget _
      let E := torsorTotalSpace GT(r₀) ⋙ Mod.forget (D := Over S) (GT(r₀)).X
      ∀ (s : R ⋙ Pseudofunctor.CoGrothendieck.forget H ⟶ R ⋙ E),
        s ≫ Functor.whiskerLeft R (torsorTotalProjection GT(r₀)) = 𝟙 _ →
        ∀ (p : D ⟶ sliceExtension M.stack.val),
        let GX := map p ⋙ sliceExtensionTotalComparison M.stack.val
        ∀ (hX : ∀ x, (GX.obj x).base.left = x.base),
        (∀ x : D.CoGrothendieck,
          (s.app x ≫ E.map (ψ.app (z.obj x))).left =
            χ.hom.app (z.obj x) ≫ x.fiber.snd.down.as ∧
          ∃ e : (⟨(J.obj x).base.base, coherentEquivariantMap_at GT(r₀) M.action
            ((torsorTotalSpace GT(r₀)).obj (J.obj x).base) _ (s.app x) (J.obj x).fiber⟩ :
              M.stack.val.CoGrothendieck) ≅ GX.obj x,
            e.hom.base.left = χ.hom.app (z.obj x) ≫ eqToHom (hX x).symm) →
        ∀ (V : Over S) (u : V ⟶ t.fiber.E) (v : M.stack.val.obj ⟨op V⟩),
          ∃ x : D.obj ⟨op V.left⟩, x.snd.down.as = u.left ∧
            ∃ e : GX.obj ⟨V.left,x⟩ ≅ ⟨V,v⟩, e.hom.base.left = eqToHom (hX ⟨V.left,x⟩) := by
  intro M q H P
  rw [EdidinGrahamStablePair.toQuotient_def]
  intro c W t z χ hM ψ hψ D J R E s hs p GX hX hp V u v
  obtain ⟨l,m,r,hm,hr,hu,e,he⟩ := quotientSectionRealization GT(r₀) M.stack M.action t V u v
  obtain ⟨y,hy,j,hj,hj'⟩ := mixedStableMapWitnessPreimage Y H₀ n β hT ρ₀ hr₀ a hM ψ hψ V.left l
    (u.left ≫ t.fiber.π.left) m hm
  let x : D.obj ⟨op V.left⟩ := ⟨y,⟨⟨u.left⟩⟩,schemeStack_iso_mk hy⟩
  let w : D.CoGrothendieck := ⟨V.left,x⟩
  refine ⟨x,rfl,?_⟩
  refine mixedPrincipalPointwise GT(r₀) M.action (fun B => M.stack.property.1 (op B)) j (ψ.app (z.obj w)) m hj'
    (s.app w) r (NatTrans.congr_app hs w) hr (χ.hom.app (z.obj w))
    ((actionQuotientUnderlyingTestMarking GT(r₀) M.stack M.action).val.hom.app ⟨V.left,l⟩)
    u.left hj (hp w).1 hu (X := GX.obj w) (Y := ⟨V,v⟩) (hX w) rfl (hp w).2 ?_
  exact ⟨e,he.trans (Category.comp_id _).symm⟩

end HodgeAtoms
