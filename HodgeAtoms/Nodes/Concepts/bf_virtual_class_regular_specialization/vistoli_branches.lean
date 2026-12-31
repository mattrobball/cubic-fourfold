module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.principal_sum
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.principal_coefficients
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_boundary
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transport_class
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.descend_unit
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

attribute [local instance] smallEtaleHasDerivedCategory

/-- In the pulled-back normal bundle, the difference of the two iterated cone
cycles is the weighted sum of divisors on the normalized common branches. -/
theorem regularSpecialization_vistoliBranches
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - (c : ℤ)))
    (p' : StackOver.Hom
      (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)
        i)
      (StackOver.twoFibreProduct t i))
    (e : ((StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left ≫
        p.left : (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).X.toSchPseudofunctor ⟶
        B.X.toSchPseudofunctor) ≅
      p'.left ≫ (StackOver.twoFibreProductFst t i).left)
    (cartesian : IsObstructionBaseChangeSquare p p'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i)
      (StackOver.twoFibreProductFst t i) e) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    let hX' : IsSeparatedDMFiniteType X' := twoFibreProduct_dmFiniteType hT' hT hX i test
    let M₁' := stackFiniteLocallyFree_pullback g.left hE.M₁
    let M₀' := stackFiniteLocallyFree_pullback g.left hE.M₀
    let S : Scheme.{0} := Spec (CommRingCat.of K)
    let V : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
    let hV := (hE.bundle_geometry hX hB p E).1
    let π : StackOver.Hom V X := Over.homMk hE.V₁.proj rfl
    let testV : StackOver.Hom V T := @CategoryStruct.comp _ _ V.toOver X.toOver T.toOver π test
    let P := StackOver.twoFibreProduct testV i
    let hP := twoFibreProduct_dmFiniteType hT' hT hV i testV
    let CE : ClosedSubstack V.X :=
      cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hE.bundleEq)
        (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
    let a := b + (r₀ : ℤ) - r₁
    let d := a + (r₁ : ℤ)
    let k := (b - (c : ℤ)) + r₀ - r₁
    ∀ (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
      (hF : BehrendFantechiConeWitness (E := F) hX' hB' p' r₁ r₀),
      let U : StackOver S := ⟨hF.V₁.total, hF.V₁.proj.vcomp X'.toBase⟩
      let CF : ClosedSubstack U.X :=
        cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hF.bundleEq)
          (hF.presentation.cone.subcone.inverseImage hF.presentation.quotient.left)
      E.IsBaseChangeCompatible F g.left j.left e →
      hF.M₁ = M₁' → hF.M₀ = M₀' →
      HEq hF.δ (stackFiniteLocallyFree_pullbackMap g.left hE.δ) →
      ∀ (gV : StackOver.Hom U V) (φ : StackOver.Hom U P) (R : ClosedSubstack P.X),
        IsTwoCartesian gV.left hF.V₁.proj hE.V₁.proj g.left →
        φ.left.IsFiberwiseEquiv →
        Nonempty (@Iso (U.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory
          (φ.left.vcomp (StackOver.twoFibreProductFst testV i).left) gV.left) →
        R.inverseImage φ.left = CF →
        ∀ (G : RefinedGysinGeometry i testV c hP) (_hk : 0 ≤ k),
          let D := G.deformation
          ∀ (L : ClosedSubstack D.total.X),
            L.inverseImage (D.zero.openComplement D.total).2.left =
              CE.inverseImage D.openProjection.left →
            IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter) →
            let C := D.zero.toStackOver D.total
            let N := bundleTotalSpace hP.1 G.bundle
            let A₀ := L.inverseImage (D.zero.inclusionOver D.total).left
            let B₀ := R.inverseImage (bundleProj hP.1 G.bundle).left
            ∃ (n : ℕ) (q : Fin n → ℚ) (W : Fin n → IntegralClosedSubstack N)
              (hw : ∀ j, (W j).dimension =
                if 0 ≤ d + 1 then ((d + 1).toNat : WithBot ℕ∞) else ⊥)
              (ν : ∀ j, normalizationDatum N (W j))
              (f : ∀ j, (substackFunctionField N (W j))ˣ),
              ∀ Z, cyclePushforward G.coneFinite G.normalFinite G.embed G.embedProper d
                  (closedSubstackFundamentalCycle_existsUnique C G.coneFinite A₀ d).exists.choose Z -
                (closedSubstackFundamentalCycle_existsUnique N G.normalFinite B₀ d).exists.choose Z =
                ∑ j, q j * cyclePushforward
                  ⟨(ν j).sourceWhole.isDeligneMumford, (ν j).sourceWhole.isSeparated,
                    (ν j).sourceWhole.isFiniteType⟩ G.normalFinite
                  (show (ν j).source.toOver ⟶ N.toOver from
                    (ν j).nu ≫ ClosedSubstack.inclusionOver N (W j).W)
                  (normalization_pushforward_proper N (W j) (ν j)) d
                  (principalDivisor K N d (W j) (hw j) (ν j) (f j)) Z := by
  classical
  intro test X' B' g j hX' M₁' M₀' S V hV π testV P hP CE a d k
  intro F hF U CF hc hm hm₀ hδ gV φ R hs he hφ hinv G hk D L hopen hflat C N A₀ B₀
  obtain ⟨_, hflatV, hdimV, _⟩ := hE.bundle_geometry hX hB p E
  obtain ⟨q, hq, dq, hcart, _⟩ := refinedGysin_flat hT' hT hX hV i test c hi π hflatV r₁ hdimV a
  have hs' : IsTwoCartesian (StackOver.twoFibreProductFst testV i).left q.left π.left g.left :=
    isTwoCartesian_swap hcart
  obtain ⟨R₀, hr₀, n, w, ξ, hξ, T₀, p₀, v, het, hsurj, hcompat, hcoeff⟩ :=
    regularSpecialization_markedBoundary hX hT' hT hB p t i hi E hE hB' p' e cartesian
      F hF hc hm hm₀ hδ q hq dq hs' G hk L hopen hflat
  obtain ⟨hU, hu, du, _⟩ := hF.bundle_geometry hX' hB' p' F
  let r : StackOver.Hom U X' := Over.homMk hF.V₁.proj rfl
  let z := behrendFantechiVirtualClass hX' hB' p' F hF
  have hr : rationalChowFlatPullback hU hX' r hu r₁ du k z =
      closedSubstackFundamentalChowClass U hU (R.inverseImage φ.left) (k + r₁) := by
    refine Eq.trans ?_ (congrArg (fun A => closedSubstackFundamentalChowClass U hU A (k + (r₁ : ℤ))) hinv.symm)
    unfold z
    rw [behrendFantechiVirtualClass_eq_coneChart hX' hB' p' F hF hU hu du]
    exact rationalChowFlatPullback_rationalChowZeroSectionGysin X' hX' r₁ hF.M₁ hF.V₁
      hU hu du k (closedSubstackFundamentalChowClass U hU CF (k + (r₁ : ℤ)))
  have hg := isClosedImmersion_twoFibreProductFst i test
    ((isStackRegularClosedImmersionOfCodimension_iff _ _).mp hi).1
  have hR := regularSpecialization_transportClass hX' hP hU g hg π
    (StackOver.twoFibreProductFst testV i) gV q r hs' hs φ he hφ.some r₁ hq hu dq du k z R hr
  let pr := bundleProj hP.1 G.bundle
  have hB₀ : closedSubstackFundamentalChowClass N G.normalFinite (R₀.inverseImage pr.left) d =
      closedSubstackFundamentalChowClass N G.normalFinite B₀ d := by
    have eq := congrArg (rationalChowFlatPullback G.normalFinite hP pr G.normalFlat c
      G.normalDim (k + r₁)) (hr₀.symm.trans hR)
    rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass G.normalFinite hP pr
        G.normalFlat G.normalDim R₀,
      rationalChowFlatPullback_closedSubstackFundamentalChowClass G.normalFinite hP pr
        G.normalFlat G.normalDim R] at eq
    have ed : k + (r₁ : ℤ) + (c : ℤ) = d := by omega
    have e' := congrArg (rationalChowReindex (X := N.X) ed) eq
    rw [closedSubstackFundamentalChowClass_reindex G.normalFinite _ ed,
      closedSubstackFundamentalChowClass_reindex G.normalFinite _ ed] at e'
    exact e'
  choose f hf using fun l => (regularSpecialization_descendUnit N.X (ξ l)
    (T₀ l) (p₀ l) (het l) (hsurj l) (v l) (hcompat l)).exists
  have hd : 0 ≤ d := by omega
  obtain ⟨W, hw, ν, f', h'⟩ := regularSpecialization_of_chartOrders N G.normalFinite d hd _
    n w ξ hξ f (hcoeff f hf)
  apply regularSpecialization_principalCoefficients
  refine Eq.trans ?_ hB₀
  exact regularSpecialization_principalSum G.coneFinite G.normalFinite G.embed G.embedProper
    A₀ (R₀.inverseImage pr.left) d ⟨n, w, W, hw, ν, f', h'⟩

end HodgeAtoms.Stack
