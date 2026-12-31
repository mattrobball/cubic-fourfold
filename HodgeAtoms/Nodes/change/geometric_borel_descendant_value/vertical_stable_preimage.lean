module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.twist_low
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.canonical_witness
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.mixedProjectionTwist_isEquivalence
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_pair_gluing
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_witness_preimage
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
attribute [local irreducible] stableMapEquivariantChowStack stackActionQuotientSlicePresentation sliceExtensionTotalComparison sliceExtension stackActionQuotientForget
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A prescribed torsor map on a quotient object is realized up to isomorphism
in the mixed stable-map stack over the given base point. -/
theorem mixedStableMapWitnessPreimage
    (Y : SmoothProjectiveComplexVariety) (H₀ : Grp (Over S)) [ModObj H₀.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver H₀) {r₀ : ℕ} (ρ₀ : GT(r₀) ⟶ H₀)
    (hr₀ : r₀ = 1 ∨ r₀ = 2) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r₀ v d) :
    let M := stableMapEquivariantChowStack Y H₀ hT n β ρ₀
    let q := stackActionQuotientForget GT(r₀) M.stack M.action
    let H := quotientSlice (GT(r₀)).X (Over.mk (𝟙 S))
    let P := stackActionQuotientSlicePresentation GT(r₀) M.stack M.action
    let c := map (fst.{1,0} q.left a.classifying.left)
    let W := c ⋙ sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
    let t : H.CoGrothendieck := ⟨a.pair.quotient, a.pair.torsorObject⟩
    let χ := (actionQuotientUnderlyingTestMarking GT(r₀) M.stack M.action).val
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed q))
      (ψ : W ⋙ Pseudofunctor.CoGrothendieck.forget _ ⟶ (Functor.const _).obj t),
      (∀ x, (totalProj H).IsHomLift
        (show x.base ⟶ a.pair.quotient.left from x.fiber.snd.down.as) (ψ.app x)) →
      let Z := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
      ∀ (V : Scheme.{0}) (x : (sliceExtension P.1).obj ⟨op V⟩)
        (b : V ⟶ a.pair.quotient.left) (m : (Z.obj ⟨V,x⟩).base ⟶ t),
        (totalProj H).IsHomLift b m →
        ∃ y : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩, y.snd.down.as = b ∧
          ∃ j : W.obj ⟨V,y⟩ ≅ Z.obj ⟨V,x⟩,
            j.hom.base.base.left ≫ χ.hom.app ⟨V,x⟩ = χ.hom.app ⟨V,y.fst⟩ ∧
            j.hom.base ≫ m = ψ.app ⟨V,y⟩ := by
  intro M q H P
  intro c W t χ hM ψ hψ Z V x b m hm
  obtain ⟨i,hi⟩ := mixedCanonicalTorsorMap_exists a M.stack M.action V x ⟨⟨b⟩⟩ m hm
  obtain ⟨L,e,hq,hb,hL,he⟩ := mixedCanonicalWitnessTwist a M.stack M.action ψ hψ
  have hV := (StackInGroupoids.Hom.isFiberwiseEquiv_iff L.left).mp
    (mixedProjectionTwist_lowRank Y H₀ hT ρ₀ hr₀ n β a L hq hb) V
  rw [hL] at hV
  let R : StackActionQuotientTotal GT(r₀) M.action ⥤ H.CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.forget _
  obtain ⟨y,⟨a'⟩,j,hj,hj'⟩ := mixedWitnessPreimage q a.classifying
    (D₁ := P.1.CoGrothendieck) («T» := StackActionQuotientTotal GT(r₀) M.action)
    (C := H.CoGrothendieck) (sliceExtensionTotalComparison P.1) P.2.val.functor R t
    (mixedCanonicalTorsorMap a M.stack M.action) ψ e he V hV.essSurj ⟨x,⟨⟨b⟩⟩,i⟩
  refine ⟨y,Discrete.eq_of_hom (X := y.snd.down) (Y := Discrete.mk b) a',Z.mapIso j,?_,?_⟩
  · have h := χ.hom.naturality j.hom
    exact h.trans ((congrArg (χ.hom.app _ ≫ ·) hj).trans (Category.comp_id _))
  · exact (congrArg (R.map (Z.map j.hom) ≫ ·) hi.symm).trans hj'

end HodgeAtoms
