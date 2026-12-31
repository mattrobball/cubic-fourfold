module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.no_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A compatible square of presenting bundles identifies the restricted virtual classes by
the flat pullback formula for their cone cycles. -/
@[blueprint "bf_virtual_class_open_restriction_cone_class"]
theorem behrendFantechi_openRestrictionConeClass
    {K : Type} [Field K]
    {X U B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hU : IsSeparatedDMFiniteType U)
    (hB : SmoothAlgebraicStackOfDimension B b) (j : StackOver.Hom U X)
    (flat : IsFlatMorphismDMStacks j.left) (pure : IsPureRelativeDimensionDMStacks j.left 0)
    (p : StackOver.Hom X B) (pU : StackOver.Hom U B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (EU : RelativePerfectObstructionTheory pU.left hU.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (witnessU : BehrendFantechiConeWitness (E := EU) hU hB pU r₁ r₀)
    (q : StackOver.Hom witnessU.presentation.bundle hE.presentation.bundle)
    (qFlat : IsFlatMorphismDMStacks q.left) (qPure : IsPureRelativeDimensionDMStacks q.left 0)
    (qComm : Nonempty ((q.left ≫ hE.presentation.projection.left :
      witnessU.presentation.bundle.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      witnessU.presentation.projection.left ≫ j.left))
    (coneEq : witnessU.presentation.cone.subcone.inverseImage witnessU.presentation.quotient.left =
      (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left).inverseImage q.left) :
    rationalChowReindex (X := U.X)
      (show b + (r₀ : ℤ) - r₁ + (0 : ℕ) = b + r₀ - r₁ by omega)
      (rationalChowFlatPullback hU hX j flat 0 pure _
        (behrendFantechiVirtualClass hX hB p E hE)) =
      behrendFantechiVirtualClass hU hB pU EU witnessU := by
  let S : Scheme.{0} := Spec (CommRingCat.of K)
  let G := hE.presentation
  let GU := witnessU.presentation
  let VOver : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
  let VUOver : StackOver S := ⟨witnessU.V₁.total, witnessU.V₁.proj.vcomp U.toBase⟩
  let π : StackOver.Hom VOver X := Over.homMk hE.V₁.proj rfl
  let πU : StackOver.Hom VUOver U := Over.homMk witnessU.V₁.proj rfl
  let coneX : ClosedSubstack G.bundle.X := G.cone.subcone.inverseImage G.quotient.left
  let coneU : ClosedSubstack GU.bundle.X := GU.cone.subcone.inverseImage GU.quotient.left
  have eX : G.bundle = VOver := hE.bundleEq
  have eU : GU.bundle = VUOver := witnessU.bundleEq
  let CX : ClosedSubstack VOver.X :=
    cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eX) coneX
  let CU : ClosedSubstack VUOver.X :=
    cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eU) coneU
  let v : ℤ := b + (r₀ : ℤ) - (r₁ : ℤ)
  have hdeg : b + (r₀ : ℤ) - r₁ + (0 : ℕ) = b + r₀ - r₁ := by omega
  have hπ : (eX ▸ G.projection).left = π.left := congrArg (·.left) hE.projectionEq
  have hπU : (eU ▸ GU.projection).left = πU.left := congrArg (·.left) witnessU.projectionEq
  have hV : IsSeparatedDMFiniteType VOver :=
    Eq.mp (congrArg (fun Y => IsSeparatedDMFiniteType Y) eX) G.bundleDM
  have hVU : IsSeparatedDMFiniteType VUOver :=
    Eq.mp (congrArg (fun Y => IsSeparatedDMFiniteType Y) eU) GU.bundleDM
  have hFlat : IsFlatMorphismDMStacks π.left := by
    rw [← hπ]
    exact Eq.rec (motive := fun Y (eqY : G.bundle = Y) =>
      IsFlatMorphismDMStacks (eqY ▸ G.projection).left) G.projectionFlat eX
  have hFlatU : IsFlatMorphismDMStacks πU.left := by
    rw [← hπU]
    exact Eq.rec (motive := fun Y (eqY : GU.bundle = Y) =>
      IsFlatMorphismDMStacks (eqY ▸ GU.projection).left) GU.projectionFlat eU
  have hDim : IsPureRelativeDimensionDMStacks π.left r₁ := by
    rw [← hπ]
    exact Eq.rec (motive := fun Y (eqY : G.bundle = Y) =>
      IsPureRelativeDimensionDMStacks (eqY ▸ G.projection).left r₁) G.projectionDim eX
  have hDimU : IsPureRelativeDimensionDMStacks πU.left r₁ := by
    rw [← hπU]
    exact Eq.rec (motive := fun Y (eqY : GU.bundle = Y) =>
      IsPureRelativeDimensionDMStacks (eqY ▸ GU.projection).left r₁) GU.projectionDim eU
  have hVCX : behrendFantechiVirtualClass hX hB p E hE =
      rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim v
        (closedSubstackFundamentalChowClass VOver hV CX (v + (r₁ : ℤ))) := by
    rw [behrendFantechiVirtualClass_eq]
    change coneChartZeroSectionClass X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim CX v = _
    unfold coneChartZeroSectionClass
    rfl
  have hVCU : behrendFantechiVirtualClass hU hB pU EU witnessU =
      rationalChowZeroSectionGysin U hU r₁ witnessU.M₁ witnessU.V₁ hVU hFlatU hDimU v
        (closedSubstackFundamentalChowClass VUOver hVU CU (v + (r₁ : ℤ))) := by
    rw [behrendFantechiVirtualClass_eq]
    change coneChartZeroSectionClass U hU r₁ witnessU.M₁ witnessU.V₁ hVU hFlatU hDimU CU v = _
    unfold coneChartZeroSectionClass
    rfl
  rw [hVCX, hVCU]
  -- General cast lemmas.
  have hself : ∀ {A : TauCeti.AlgebraicGeometry.StackInGroupoids.{0}} {m : ℤ}
      (e : m = m) (z : rationalChowGroup A m), rationalChowReindex (X := A) e z = z := by
    intro A m e z
    exact LinearEquiv.cast_refl_apply e z
  have hFundReindex : ∀ {W : StackOver S} (hW : IsSeparatedDMFiniteType W)
      (Z : ClosedSubstack W.X) {m n : ℤ} (e : m = n),
      rationalChowReindex (X := W.X) e (closedSubstackFundamentalChowClass W hW Z m) =
        closedSubstackFundamentalChowClass W hW Z n := by
    intro W hW Z m n e
    cases e
    exact LinearEquiv.cast_refl_apply _ _
  have hcastVsRec : ∀ {A A' C : StackOver S} (e : A = A') (f : StackOver.Hom A C),
      (cast (congrArg (fun Y : StackOver S => StackOver.Hom Y C) e) f).left =
        (e ▸ f).left := by
    intro A A' C e f
    cases e
    rfl
  have hcastIso : ∀ {A A' D : StackOver S} (e : A = A')
      {m n : A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor}
      (h : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := A.X.toSchPseudofunctor) (G := D.X.toSchPseudofunctor)) m n)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := A'.X.toSchPseudofunctor) (G := D.X.toSchPseudofunctor))
        (cast (congrArg (fun Y : StackOver S =>
          Y.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) e) m)
        (cast (congrArg (fun Y : StackOver S =>
          Y.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) e) n)) := by
    intro A A' D e m n h
    cases e
    exact h
  have htransportIso : ∀ {A D : StackOver S}
      {m m' n n' : A.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor}
      (hm : m = m') (hn : n = n')
      (h : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := A.X.toSchPseudofunctor) (G := D.X.toSchPseudofunctor)) m n)),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := A.X.toSchPseudofunctor) (G := D.X.toSchPseudofunctor)) m' n') := by
    intro A D m m' n n' hm hn h
    cases hm
    cases hn
    exact h
  have hπUcast : (cast (congrArg (fun Y : StackOver S => StackOver.Hom Y U) eU)
      GU.projection).left = πU.left := by
    exact (hcastVsRec eU GU.projection).trans hπU
  have hflatCastTgt : ∀ {A B B' : StackOver S} (e : B = B') {f : StackOver.Hom A B}
      (hf : IsFlatMorphismDMStacks f.left),
      IsFlatMorphismDMStacks
        (cast (congrArg (fun Y : StackOver S => StackOver.Hom A Y) e) f).left := by
    intro A B B' e f hf
    cases e
    exact hf
  have hpureCastTgt : ∀ {A B B' : StackOver S} (e : B = B') {f : StackOver.Hom A B} {n : ℕ}
      (hf : IsPureRelativeDimensionDMStacks f.left n),
      IsPureRelativeDimensionDMStacks
        (cast (congrArg (fun Y : StackOver S => StackOver.Hom A Y) e) f).left n := by
    intro A B B' e f n hf
    cases e
    exact hf
  have hflatCastSrc : ∀ {A A' : StackOver S} (e : A = A') {f : StackOver.Hom A VOver}
      (hf : IsFlatMorphismDMStacks f.left),
      IsFlatMorphismDMStacks
        (cast (congrArg (fun Y : StackOver S => StackOver.Hom Y VOver) e) f).left := by
    intro A A' e f hf
    cases e
    exact hf
  have hpureCastSrc : ∀ {A A' : StackOver S} (e : A = A') {f : StackOver.Hom A VOver}
      {n : ℕ} (hf : IsPureRelativeDimensionDMStacks f.left n),
      IsPureRelativeDimensionDMStacks
        (cast (congrArg (fun Y : StackOver S => StackOver.Hom Y VOver) e) f).left n := by
    intro A A' e f n hf
    cases e
    exact hf
  let qX : StackOver.Hom GU.bundle VOver :=
    cast (congrArg (fun Y : StackOver S => StackOver.Hom GU.bundle Y) eX) q
  let q' : StackOver.Hom VUOver VOver :=
    cast (congrArg (fun Y : StackOver S => StackOver.Hom Y VOver) eU) qX
  have hq'Flat : IsFlatMorphismDMStacks q'.left :=
    hflatCastSrc eU (hflatCastTgt eX qFlat)
  have hq'Pure : IsPureRelativeDimensionDMStacks q'.left 0 :=
    hpureCastSrc eU (hpureCastTgt eX qPure)
  -- Pullback along a bundle projection inverts the zero-section Gysin map.
  have hpullGysX : ∀ w : rationalChowGroup VOver.X (v + (r₁ : ℤ)),
      rationalChowFlatPullback hV hX π hFlat r₁ hDim v
        (rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim v w) = w := by
    intro w
    rw [rationalChowZeroSectionGysin_def, ← LinearEquiv.ofBijective_apply]
    exact LinearEquiv.apply_symm_apply _ w
  have hpullGysU : ∀ w : rationalChowGroup VUOver.X (v + (r₁ : ℤ)),
      rationalChowFlatPullback hVU hU πU hFlatU r₁ hDimU v
        (rationalChowZeroSectionGysin U hU r₁ witnessU.M₁ witnessU.V₁ hVU hFlatU hDimU v w) = w := by
    intro w
    rw [rationalChowZeroSectionGysin_def, ← LinearEquiv.ofBijective_apply]
    exact LinearEquiv.apply_symm_apply _ w
  have hgysPullU : ∀ w : rationalChowGroup U.X v,
      rationalChowZeroSectionGysin U hU r₁ witnessU.M₁ witnessU.V₁ hVU hFlatU hDimU v
        (rationalChowFlatPullback hVU hU πU hFlatU r₁ hDimU v w) = w := by
    intro w
    rw [rationalChowZeroSectionGysin_def]
    exact LinearEquiv.symm_apply_apply _ w
  have hinj : Function.Injective (rationalChowFlatPullback hVU hU πU hFlatU r₁ hDimU v) :=
    Function.LeftInverse.injective hgysPullU
  apply hinj
  rw [hpullGysU]
  -- Move the outer reindexing inside the pullback.
  rw [rationalChowReindex_eq_proof _ hdeg]
  rw [rationalChowFlatPullback_reindex hVU hU πU hFlatU r₁ hDimU hdeg]
  -- The composite `pi_U` after `j`.
  obtain ⟨hfg₁Flat, hfg₁Dim, hcomp₁⟩ :=
    rationalChowFlatPullback_comp hVU hU hX πU j hFlatU flat r₁ 0 hDimU pure v
  obtain ⟨hfg₂Flat, hfg₂Dim, hcomp₂⟩ :=
    rationalChowFlatPullback_comp hVU hV hX q' π hq'Flat hFlat 0 r₁ hq'Pure hDim v
  rw [← hcomp₁]
  rw [rationalChowReindex_trans_apply]
  -- The pullback along a composite does not depend on the chosen dimension proof.
  have hDimCongr : ∀ {A C : StackOver S} (hA : IsSeparatedDMFiniteType A)
      (hC : IsSeparatedDMFiniteType C) (f : StackOver.Hom A C)
      (hf : IsFlatMorphismDMStacks f.left)
      {n₁ n₂ : ℕ} (hn : n₁ = n₂)
      (h₁ : IsPureRelativeDimensionDMStacks f.left n₁)
      (h₂ : IsPureRelativeDimensionDMStacks f.left n₂) (d : ℤ)
      (z : rationalChowGroup C.X d),
      rationalChowReindex (X := A.X) (show d + (n₁ : ℤ) = d + (n₂ : ℤ) by omega)
        (rationalChowFlatPullback hA hC f hf n₁ h₁ d z) =
      rationalChowFlatPullback hA hC f hf n₂ h₂ d z := by
    intro A C hA hC f hf n₁ n₂ hn h₁ h₂ d z
    cases hn
    exact (hself _ _).trans rfl
  -- Abbreviations for the two composite pullbacks.
  let fg₁ : StackOver.Hom VUOver X :=
    Over.homMk (πU.left ≫ j.left) (by rw [Category.assoc, Over.w j, Over.w πU])
  let fg₂ : StackOver.Hom VUOver X :=
    Over.homMk (q'.left ≫ π.left) (by rw [Category.assoc, Over.w π, Over.w q'])
  have hfg₁Dim' : IsPureRelativeDimensionDMStacks fg₁.left r₁ :=
    (Nat.zero_add r₁) ▸ hfg₁Dim
  have hfg₂Dim' : IsPureRelativeDimensionDMStacks fg₂.left r₁ :=
    (Nat.add_zero r₁) ▸ hfg₂Dim
  -- Rewrite the composite pullback at dimension `0 + r₁` as one at dimension `r₁`.
  have hbridge : v + ((0 + r₁ : ℕ) : ℤ) = v + (r₁ : ℤ) := by omega
  have hstep₁ :
      rationalChowFlatPullback hVU hX fg₁ hfg₁Flat (0 + r₁) hfg₁Dim v
          (rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim v
            (closedSubstackFundamentalChowClass VOver hV CX (v + (r₁ : ℤ)))) =
        rationalChowReindex (X := VUOver.X) hbridge.symm
          (rationalChowFlatPullback hVU hX fg₁ hfg₁Flat r₁ hfg₁Dim' v
            (rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim v
              (closedSubstackFundamentalChowClass VOver hV CX (v + (r₁ : ℤ))))) := by
    rw [← hDimCongr hVU hX fg₁ hfg₁Flat (Nat.zero_add r₁) hfg₁Dim hfg₁Dim' v
      (rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim v
        (closedSubstackFundamentalChowClass VOver hV CX (v + (r₁ : ℤ))))]
    rw [rationalChowReindex_trans_apply]
    exact (hself _ _).symm
  rw [hstep₁]
  rw [rationalChowReindex_trans_apply]
  rw [hself]
  -- The two composite pullbacks agree because the composites are isomorphic.
  have hcommIso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := VUOver.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (πU.left ≫ j.left) (q'.left ≫ π.left)) := by
    have hleftCastTgt : ∀ {A B B' : StackOver S} (e : B = B') (f : StackOver.Hom A B),
        (cast (congrArg (fun Y : StackOver S => StackOver.Hom A Y) e) f).left =
          cast (congrArg (fun Y : StackOver S => A.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) e) f.left := by
      intro A B B' e f
      cases e
      rfl
    have hleftCastSrc : ∀ {A A' B : StackOver S} (e : A = A') (f : StackOver.Hom A B),
        (cast (congrArg (fun Y : StackOver S => StackOver.Hom Y B) e) f).left =
          cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) e) f.left := by
      intro A A' B e f
      cases e
      rfl
    have hcastCompT : ∀ {A B B' C : StackOver S} (e : B = B')
        (f : A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
        (g : B.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor),
        cast (congrArg (fun Y : StackOver S => A.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) e) f ≫
          cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) e) g = f ≫ g := by
      intro A B B' C e f g
      cases e
      rfl
    have hcastCompS : ∀ {A A' C D : StackOver S} (e : A = A')
        (f : A.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
        (g : C.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor),
        cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor) e) f ≫ g =
          cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) e) (f ≫ g) := by
      intro A A' C D e f g
      cases e
      rfl
    have hqX : qX.left = cast (congrArg (fun Y : StackOver S => GU.bundle.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) eX) q.left := hleftCastTgt eX q
    have hπ' : π.left = cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) eX) G.projection.left :=
      hπ.symm.trans ((hcastVsRec eX G.projection).symm.trans (hleftCastSrc eX G.projection))
    have hE1 : qX.left ≫ π.left = q.left ≫ G.projection.left := by
      rw [hqX, hπ']
      exact hcastCompT eX q.left G.projection.left
    have hα : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := GU.bundle.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (qX.left ≫ π.left) (GU.projection.left ≫ j.left)) :=
      htransportIso hE1.symm rfl qComm
    have h2 : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VUOver.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) eU) (qX.left ≫ π.left))
        (cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) eU)
          (GU.projection.left ≫ j.left))) :=
      hcastIso eU hα
    have hE2 : q'.left ≫ π.left =
        cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) eU) (qX.left ≫ π.left) := by
      have hq' : q'.left = cast (congrArg (fun Y : StackOver S =>
          Y.X.toSchPseudofunctor ⟶ VOver.X.toSchPseudofunctor) eU) qX.left := hleftCastSrc eU qX
      rw [hq']
      exact @hcastCompS GU.bundle VUOver VOver X eU qX.left π.left
    have hE3 : πU.left ≫ j.left =
        cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) eU) (GU.projection.left ≫ j.left) := by
      have hπU' : πU.left = cast (congrArg (fun Y : StackOver S => Y.X.toSchPseudofunctor ⟶ U.X.toSchPseudofunctor) eU) GU.projection.left :=
        hπUcast.symm.trans (hleftCastSrc eU GU.projection)
      rw [hπU']
      exact hcastCompS eU GU.projection.left j.left
    exact (htransportIso hE2.symm hE3.symm h2).map fun i => i.symm
  have hIso :
      rationalChowFlatPullback hVU hX fg₁ hfg₁Flat r₁ hfg₁Dim' v =
      rationalChowFlatPullback hVU hX fg₂ hfg₂Flat r₁ hfg₂Dim' v :=
    dmFlatPullbackIsoInvariance hVU hX fg₁ fg₂ (hcommIso.some) hfg₁Flat hfg₂Flat r₁
      hfg₁Dim' hfg₂Dim' v
  rw [hIso]
  -- Invert the composite pullback.
  have hstep₂ :
      rationalChowFlatPullback hVU hX fg₂ hfg₂Flat r₁ hfg₂Dim' v
          (rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim v
            (closedSubstackFundamentalChowClass VOver hV CX (v + (r₁ : ℤ)))) =
        rationalChowReindex (X := VUOver.X)
          (show v + ((r₁ + 0 : ℕ) : ℤ) = (v + (r₁ : ℤ)) + (0 : ℤ) by omega).symm
          (rationalChowFlatPullback hVU hV q' hq'Flat 0 hq'Pure (v + (r₁ : ℤ))
            (rationalChowFlatPullback hV hX π hFlat r₁ hDim v
              (rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim v
                (closedSubstackFundamentalChowClass VOver hV CX (v + (r₁ : ℤ)))))) := by
    have hz := hcomp₂ (rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hV hFlat hDim v
      (closedSubstackFundamentalChowClass VOver hV CX (v + (r₁ : ℤ))))
    rw [← hz]
    rw [rationalChowReindex_trans_apply]
    exact (hself _ _).symm
  rw [hstep₂]
  rw [hpullGysX]
  -- Flat pullback of the fundamental class of the cone is the class of its inverse image.
  have hdm : rationalChowFlatPullback hVU hV q' hq'Flat 0 hq'Pure (v + (r₁ : ℤ))
      (closedSubstackFundamentalChowClass VOver hV CX (v + (r₁ : ℤ))) =
      closedSubstackFundamentalChowClass VUOver hVU CU ((v + (r₁ : ℤ)) + 0) := by
    have h := dmFlatPullbackClosedFundamentalClassWithoutDim hVU hV q' hq'Flat 0 hq'Pure
      CX (v + (r₁ : ℤ))
    have hcone : CX.inverseImage q'.left = CU := by
      have hinvCastTgt : ∀ {A B B' : StackOver S} (e : B = B') (Z : ClosedSubstack B.X)
          (f : A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor),
          (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) e) Z).inverseImage
              (cast (congrArg (fun Y : StackOver S =>
                A.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) e) f) =
            Z.inverseImage f := by
        intro A B B' e Z f
        cases e
        rfl
      have hinvCastSrc : ∀ {A A' B : StackOver S} (e : A = A') (Z : ClosedSubstack B.X)
          (f : A.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor),
          Z.inverseImage (cast (congrArg (fun Y : StackOver S =>
              Y.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) e) f) =
            cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) e) (Z.inverseImage f) := by
        intro A A' B e Z f
        cases e
        rfl
      have hleftCastTgt : ∀ {A B B' : StackOver S} (e : B = B') (f : StackOver.Hom A B),
          (cast (congrArg (fun Y : StackOver S => StackOver.Hom A Y) e) f).left =
            cast (congrArg (fun Y : StackOver S => A.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) e) f.left := by
        intro A B B' e f
        cases e
        rfl
      have hleftCastSrc : ∀ {A A' B : StackOver S} (e : A = A') (f : StackOver.Hom A B),
          (cast (congrArg (fun Y : StackOver S => StackOver.Hom Y B) e) f).left =
            cast (congrArg (fun Y : StackOver S =>
              Y.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) e) f.left := by
        intro A A' B e f
        cases e
        rfl
      have hq'left : q'.left = cast (congrArg (fun Y : StackOver S =>
            Y.X.toSchPseudofunctor ⟶ VOver.X.toSchPseudofunctor) eU) qX.left :=
        hleftCastSrc eU qX
      have h0 : CX.inverseImage q'.left =
          (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eX) coneX).inverseImage
            (cast (congrArg (fun Y : StackOver S =>
              Y.X.toSchPseudofunctor ⟶ VOver.X.toSchPseudofunctor) eU) qX.left) :=
        (congrArg (fun φ => CX.inverseImage φ) hq'left).trans
          (show CX.inverseImage
              (cast (congrArg (fun Y : StackOver S =>
                Y.X.toSchPseudofunctor ⟶ VOver.X.toSchPseudofunctor) eU) qX.left) =
            (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eX)
              coneX).inverseImage
              (cast (congrArg (fun Y : StackOver S =>
                Y.X.toSchPseudofunctor ⟶ VOver.X.toSchPseudofunctor) eU) qX.left) from rfl)
      have h1 : (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eX) coneX).inverseImage
            (cast (congrArg (fun Y : StackOver S =>
              Y.X.toSchPseudofunctor ⟶ VOver.X.toSchPseudofunctor) eU) qX.left) =
          (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eX) coneX).inverseImage
            (cast (congrArg (fun Y : StackOver S =>
              Y.X.toSchPseudofunctor ⟶ VOver.X.toSchPseudofunctor) eU)
                (cast (congrArg (fun Y : StackOver S =>
                  GU.bundle.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) eX) q.left)) :=
        congrArg (fun φ => (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eX)
          coneX).inverseImage (cast (congrArg (fun Y : StackOver S =>
            Y.X.toSchPseudofunctor ⟶ VOver.X.toSchPseudofunctor) eU) φ)) (hleftCastTgt eX q)
      exact h0.trans (h1.trans ((hinvCastSrc eU _ _).trans
        ((congrArg (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eU))
          (hinvCastTgt eX coneX q.left)).trans
          (congrArg (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eU))
            coneEq.symm))))
    rw [← hcone]
    exact h
  rw [hdm]
  exact hFundReindex hVU CU
    (show (v + (r₁ : ℤ)) + 0 = v + r₁ by omega)

end HodgeAtoms.Stack
