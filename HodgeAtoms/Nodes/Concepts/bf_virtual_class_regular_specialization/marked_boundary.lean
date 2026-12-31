module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_boundary
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.local_orders
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transport_product
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.principal_sum
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.descend_unit
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack Order Opposite

attribute [local instance] smallEtaleHasDerivedCategory

/-- The local Vistoli comparison for one choice of a representative
of the pulled-back class, before descent and normalization pushforward. -/
theorem regularSpecialization_markedBoundary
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
      E.IsBaseChangeCompatible F g.left j.left e →
      hF.M₁ = stackFiniteLocallyFree_pullback g.left hE.M₁ →
      hF.M₀ = stackFiniteLocallyFree_pullback g.left hE.M₀ →
      HEq hF.δ (stackFiniteLocallyFree_pullbackMap g.left hE.δ) →
      ∀ (q : StackOver.Hom P X') (hq : IsFlatMorphismDMStacks q.left)
        (dq : IsPureRelativeDimensionDMStacks q.left r₁),
        IsTwoCartesian (StackOver.twoFibreProductFst testV i).left q.left π.left g.left →
        ∀ (G : RefinedGysinGeometry i testV c hP) (_hk : 0 ≤ k),
          let D := G.deformation
          ∀ (L : ClosedSubstack D.total.X),
            L.inverseImage (D.zero.openComplement D.total).2.left =
              CE.inverseImage D.openProjection.left →
            IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter) →
            let C := D.zero.toStackOver D.total
            let N := bundleTotalSpace hP.1 G.bundle
            let A₀ := L.inverseImage (D.zero.inclusionOver D.total).left
            ∃ R₀ : ClosedSubstack P.X,
              rationalChowFlatPullback hP hX' q hq r₁ dq k
                (behrendFantechiVirtualClass hX' hB' p' F hF) =
                closedSubstackFundamentalChowClass P hP R₀ (k + r₁) ∧
              let B₀ := R₀.inverseImage (bundleProj hP.1 G.bundle).left
              let z := cyclePushforward G.coneFinite G.normalFinite G.embed G.embedProper d
                  (closedSubstackFundamentalCycle_existsUnique C G.coneFinite A₀ d).exists.choose -
                (closedSubstackFundamentalCycle_existsUnique N G.normalFinite B₀ d).exists.choose
              ∃ (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X),
                (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
                  (m : ℤ) = d + 1) ∧
                let A := fun l => {a : (T : Scheme.{0}) × N.X.toSchPseudofunctor.obj (.mk (op T)) //
                  IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ l}
                ∃ (U : ∀ l, A l → Scheme.{0}) (p : ∀ l (a : A l), U l a ⟶ a.1.1)
                  (v : ∀ l (a : A l), Γ(U l a, ⊤)ˣ),
                  (∀ l a, Etale (p l a)) ∧ (∀ l a, Surjective (p l a)) ∧
                  (∀ l (a b : A l) (g : b.1.1 ⟶ a.1.1),
                    Nonempty (b.1.2 ≅ (N.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
                    ∀ (Z : Scheme.{0}) (i : Z ⟶ U l b) (j : Z ⟶ U l a),
                    i ≫ p l b ≫ g = j ≫ p l a →
                    Units.map i.appTop.hom.toMonoidHom (v l b) =
                      Units.map j.appTop.hom.toMonoidHom (v l a)) ∧
                  ∀ f : ∀ l, (functionField N.X (ξ l))ˣ,
                    (∀ l (a : A l), (p l a).appTop ((f l).val.1 a) = (v l a).val) →
                    ∀ η : StackPoints N.X, (∃ m : ℕ,
                      @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
                    ∃ (T : Scheme.{0}) (hT : IsLocallyNoetherian T),
                      letI := hT
                      ∃ (u : StackInGroupoids.Hom (schemeStack T) N.X) (x : T),
                        IsRepresentableWith (HoldsViaSome @Etale) u ∧ StackPoints.ofScheme u x = η ∧
                        rationalCyclePointCoefficient η
                          ((rationalCycleBasisComparison N G.normalFinite d).choose z) =
                          ∑ l, w l * (ordAtlas u x (f l).val : ℚ) := by
  classical
  intro test X' B' g j hX' S V hV π testV P hP CE a d k F hF hc hm hm₀ hδ q hq dq hs G hk D L hopen hflat C N A₀
  have hd : 0 ≤ d := by omega
  obtain ⟨Z, L₁, ho, hl, eq, Q, b₀, b₁, hb, crit⟩ :=
    regularSpecialization_changeFlat hX hB p E hE G hd L hopen hflat
  obtain ⟨U, hW, hr, dr, CF, hCF, up⟩ :=
    regularSpecialization_pulledFrames hX hX' hB hB' p p' g j e E F hF hc
      hE.M₁ hE.M₀ hE.δ Q b₀ b₁ hb hm hm₀ hδ
  have hg := isClosedImmersion_twoFibreProductFst i test
    ((isStackRegularClosedImmersionOfCodimension_iff _ _).mp hi).1
  obtain ⟨tV, φ, R₀, hover, hsec, he, hφ, hi₀, hR⟩ :=
    regularSpecialization_transportToProduct hX hX' hP g hg r₁ hE.M₁ hE.V₁ U
      (StackOver.twoFibreProductFst testV i) q hs hW hq hr dq dr k
      (behrendFantechiVirtualClass hX' hB' p' F hF) CF hCF
  refine ⟨R₀, hR, ?_⟩
  intro B₀ z
  rw [← hi₀] at up
  obtain ⟨n, w, ξ, hξ, T₀, p₀, v, het, hsurj, hcompat, hcoeff⟩ :=
    regularSpecialization_frameBoundary hX hT' hT hB p t i hi E hE hB' p' e cartesian
      F hc Z Q b₀ b₁ hb crit U tV φ R₀ hover hsec he hφ up G hk L₁ ho hl
  choose f hf using fun l => (regularSpecialization_descendUnit N.X (ξ l)
    (T₀ l) (p₀ l) (het l) (hsurj l) (v l) (hcompat l)).exists
  have hx := hcoeff f hf
  let A₁ := L₁.inverseImage (D.zero.inclusionOver D.total).left
  let z₁ := cyclePushforward G.coneFinite G.normalFinite G.embed G.embedProper d
    (closedSubstackFundamentalCycle_existsUnique C G.coneFinite A₁ d).exists.choose -
    (closedSubstackFundamentalCycle_existsUnique N G.normalFinite B₀ d).exists.choose
  obtain ⟨W, hw, ν, f', h'⟩ := regularSpecialization_of_chartOrders N G.normalFinite d hd z₁
    n w ξ hξ f hx
  apply regularSpecialization_localOrders G.coneFinite G.normalFinite G.embed G.embedProper
    A₀ B₀ d hd
  · refine Eq.trans (congrArg (chowProperPushforward K d G.coneFinite G.normalFinite
      G.embed G.embedProper) eq) ?_
    exact regularSpecialization_principalSum G.coneFinite G.normalFinite G.embed G.embedProper
      A₁ B₀ d ⟨n, w, W, hw, ν, f', h'⟩
  · intro η hη
    obtain ⟨T₁, ht, u, x, hu, hu', _⟩ := hx η hη
    exact ⟨T₁, ht, u, x, hu, hu'⟩

end HodgeAtoms.Stack
