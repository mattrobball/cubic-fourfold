module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_section_lift
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_principal_iso
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_marked_transport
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
has unique lifting of arrows compatible with the chosen torsor map. -/
theorem principalStableMapFamilyLift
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
        ∀ (V : Scheme.{0}) (x y : D.obj ⟨op V⟩), x.snd.down.as = y.snd.down.as →
          ∀ (g : GX.obj ⟨V,x⟩ ⟶ GX.obj ⟨V,y⟩),
            g.base.left ≫ eqToHom (hX ⟨V,y⟩) = eqToHom (hX ⟨V,x⟩) →
            ∃! k : x ⟶ y, GX.map ((Pseudofunctor.CoGrothendieck.ι D V).map k) = g := by
  intro M q H P c W t z χ hM ψ hψ D J R E s hs p GX hX hp
  let u : PointedTorsorFamily (G := GT(r₀)) R :=
    { sec := s.app
      sec_π := fun x => NatTrans.congr_app hs x
      sec_map := fun f => (s.naturality f).symm }
  obtain ⟨L,h,hb,hl⟩ := principalStableMapSectionLift Y H₀ n β hT ρ₀ hr₀ a hM ψ hψ u (fun x => (hp x).1)
  intro V x y hu g hg
  refine markedDiagramLiftTransport (Pseudofunctor.CoGrothendieck.forget D)
    (totalProj M.stack.val) L GX _ h (fun x => χ.app (z.obj x)) ?_ hX
    (fun x => (hp x).2) (fun i => principalSectionTotalIso Y H₀ n β hT ρ₀ a L i p hX)
    (fun k : x ⟶ y => (Pseudofunctor.CoGrothendieck.ι D V).map k) (𝟙 V) ?_ g
    (hg.trans (Category.comp_id (eqToHom (hX ⟨V,x⟩))).symm)
  · intro x y f
    refine (congrArg (fun b => b.left ≫ χ.hom.app (z.obj y)) (hb f)).trans ?_
    exact χ.hom.naturality (z.map f)
  · intro l hbase
    refine hl V x y hu l ?_
    exact hbase.trans (Category.comp_id (χ.hom.app (z.obj ⟨V,x⟩)))

end HodgeAtoms
