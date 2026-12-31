module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle
public import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class
public import HodgeAtoms.Nodes.Concepts.cone_presentation_independence_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.def.chow.equivariant_chow_chern_class.independence

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Changing the global resolution of the relative obstruction morphism preserves the virtual
class in the common virtual degree. -/
@[blueprint "behrend_fantechi_virtual_class_presentation_independence"]
theorem behrendFantechiVirtualClass_presentationIndependence
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hB : SmoothAlgebraicStackOfDimension B b) (p : StackOver.Hom X B)
    (E F : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ s₁ s₀ : ℕ}
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) (hF : BehrendFantechiConeWitness (E := F) hX hB p s₁ s₀)
    (comparison : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj F.resolution)
    (commutes :
      comparison.hom ≫ F.morphism = E.morphism ≫
        (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation F.presentation).hom)
    (hRank : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁) :
    rationalChowReindex (X := X.X) (show b + (r₀ : ℤ) - r₁ = b + (s₀ : ℤ) - s₁ by omega)
        (behrendFantechiVirtualClass hX hB p E hE) =
      behrendFantechiVirtualClass hX hB p F hF := by
  classical
  let S : Scheme.{0} := Spec (CommRingCat.of K)
  let G := hE.presentation
  let G' := hF.presentation
  let VG : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
  let VH : StackOver S := ⟨hF.V₁.total, hF.V₁.proj.vcomp X.toBase⟩
  let πG : StackOver.Hom VG X := Over.homMk hE.V₁.proj rfl
  let πH : StackOver.Hom VH X := Over.homMk hF.V₁.proj rfl
  let CG : ClosedSubstack hE.V₁.total :=
    cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hE.bundleEq)
      (G.cone.subcone.inverseImage G.quotient.left)
  let CH : ClosedSubstack hF.V₁.total :=
    cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) hF.bundleEq)
      (G'.cone.subcone.inverseImage G'.quotient.left)
  have hVG : IsSeparatedDMFiniteType VG :=
    Eq.mp (congrArg (fun Y : StackOver S => IsSeparatedDMFiniteType Y) hE.bundleEq) G.bundleDM
  have hVH : IsSeparatedDMFiniteType VH :=
    Eq.mp (congrArg (fun Y : StackOver S => IsSeparatedDMFiniteType Y) hF.bundleEq) G'.bundleDM
  have hπG : (hE.bundleEq ▸ G.projection).left = πG.left := congrArg (·.left) hE.projectionEq
  have hπH : (hF.bundleEq ▸ G'.projection).left = πH.left := congrArg (·.left) hF.projectionEq
  have hfG : IsFlatMorphismDMStacks πG.left := by
    rw [← hπG]
    exact Eq.rec (motive := fun Y (eqY : G.bundle = Y) =>
      IsFlatMorphismDMStacks (eqY ▸ G.projection).left) G.projectionFlat hE.bundleEq
  have hfH : IsFlatMorphismDMStacks πH.left := by
    rw [← hπH]
    exact Eq.rec (motive := fun Y (eqY : G'.bundle = Y) =>
      IsFlatMorphismDMStacks (eqY ▸ G'.projection).left) G'.projectionFlat hF.bundleEq
  have hrG : IsPureRelativeDimensionDMStacks πG.left r₁ := by
    rw [← hπG]
    exact Eq.rec (motive := fun Y (eqY : G.bundle = Y) =>
      IsPureRelativeDimensionDMStacks (eqY ▸ G.projection).left r₁) G.projectionDim hE.bundleEq
  have hrH : IsPureRelativeDimensionDMStacks πH.left s₁ := by
    rw [← hπH]
    exact Eq.rec (motive := fun Y (eqY : G'.bundle = Y) =>
      IsPureRelativeDimensionDMStacks (eqY ▸ G'.projection).left s₁) G'.projectionDim hF.bundleEq
  have hdimCG : ∀ x : GeometricPoint (CG.toStackOver VG).X,
      HasDimensionAt (CG.toStackOver VG) x (b + (r₀ : ℤ)) :=
    Eq.rec (motive := fun Y (eqY : G.bundle = Y) =>
      ∀ x : GeometricPoint
        ((cast (congrArg (fun Z : StackOver S => ClosedSubstack Z.X) eqY)
          (G.cone.subcone.inverseImage G.quotient.left)).toStackOver Y).X,
        HasDimensionAt
          ((cast (congrArg (fun Z : StackOver S => ClosedSubstack Z.X) eqY)
            (G.cone.subcone.inverseImage G.quotient.left)).toStackOver Y)
          x (b + (r₀ : ℤ))) hE.coneDimension hE.bundleEq
  have hdimCH : ∀ x : GeometricPoint (CH.toStackOver VH).X,
      HasDimensionAt (CH.toStackOver VH) x (b + (s₀ : ℤ)) :=
    Eq.rec (motive := fun Y (eqY : G'.bundle = Y) =>
      ∀ x : GeometricPoint
        ((cast (congrArg (fun Z : StackOver S => ClosedSubstack Z.X) eqY)
          (G'.cone.subcone.inverseImage G'.quotient.left)).toStackOver Y).X,
        HasDimensionAt
          ((cast (congrArg (fun Z : StackOver S => ClosedSubstack Z.X) eqY)
            (G'.cone.subcone.inverseImage G'.quotient.left)).toStackOver Y)
          x (b + (s₀ : ℤ))) hF.coneDimension hF.bundleEq
  obtain ⟨N, V, g, h, hU, hVflat, hVdim, hgFlat, hgDim, hhFlat, hhDim, ⟨hgX⟩, ⟨hhX⟩,
    hconeEq⟩ :=
    bfMarkedConeCommonBundle hX hB p E F hE hF comparison commutes
  let VW : StackOver S := ⟨V.total, V.proj.vcomp X.toBase⟩
  have hVW : IsSeparatedDMFiniteType VW := hU
  let p' : StackOver.Hom VW VG :=
    cast (congrArg (fun Y : StackOver S => StackOver.Hom VW Y) hE.bundleEq) g
  let q' : StackOver.Hom VW VH :=
    cast (congrArg (fun Y : StackOver S => StackOver.Hom VW Y) hF.bundleEq) h
  have flat_cast : ∀ {Y₁ Y₂ : StackOver S} (eq : Y₁ = Y₂) {f : StackOver.Hom VW Y₁}
      (hf : IsFlatMorphismDMStacks f.left),
      IsFlatMorphismDMStacks
        (cast (congrArg (fun Y : StackOver S => StackOver.Hom VW Y) eq) f).left := by
    intro Y₁ Y₂ eq f hf
    cases eq
    exact hf
  have pure_cast : ∀ {Y₁ Y₂ : StackOver S} (eq : Y₁ = Y₂) {f : StackOver.Hom VW Y₁} {n : ℕ}
      (hf : IsPureRelativeDimensionDMStacks f.left n),
      IsPureRelativeDimensionDMStacks
        (cast (congrArg (fun Y : StackOver S => StackOver.Hom VW Y) eq) f).left n := by
    intro Y₁ Y₂ eq f n hf
    cases eq
    exact hf
  have hpFlat : IsFlatMorphismDMStacks p'.left := flat_cast hE.bundleEq hgFlat
  have hpDim : IsPureRelativeDimensionDMStacks p'.left s₀ := pure_cast hE.bundleEq hgDim
  have hqFlat : IsFlatMorphismDMStacks q'.left := flat_cast hF.bundleEq hhFlat
  have hqDim : IsPureRelativeDimensionDMStacks q'.left r₀ := pure_cast hF.bundleEq hhDim
  have cancel : ∀ {Y Y' : StackOver S} (eq : Y = Y') (ρ : StackOver.Hom Y' X),
      eq ▸ (eq.symm ▸ ρ) = ρ := by
    intro Y Y' eq ρ
    cases eq
    rfl
  have cancel' : ∀ {Y Y' : StackOver S} (eq : Y = Y') (ρ : StackOver.Hom Y X),
      eq.symm ▸ (eq ▸ ρ) = ρ := by
    intro Y Y' eq ρ
    cases eq
    rfl
  have hρG : hE.bundleEq.symm ▸ (Over.homMk hE.V₁.proj rfl :
      StackOver.Hom ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩ X) =
      (show StackOver.Hom hE.presentation.bundle X from G.projection) := by
    rw [← hE.projectionEq]
    exact cancel' _ _
  have hρH : hF.bundleEq.symm ▸ (Over.homMk hF.V₁.proj rfl :
      StackOver.Hom ⟨hF.V₁.total, hF.V₁.proj.vcomp X.toBase⟩ X) =
      (show StackOver.Hom hF.presentation.bundle X from G'.projection) := by
    rw [← hF.projectionEq]
    exact cancel' _ _
  have iso_vcomp_cast : ∀ {Y₁ Y₂ : StackOver S} (eq : Y₁ = Y₂) (f : StackOver.Hom VW Y₁)
      (π₁ : StackOver.Hom Y₁ X) (π₂ : StackOver.Hom Y₂ X) (hπ : eq.symm ▸ π₂ = π₁)
      (πU : VW.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      (hh : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VW.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        (f.left.vcomp π₁.left) πU),
      @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := VW.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
        ((cast (congrArg (fun Y : StackOver S => StackOver.Hom VW Y) eq) f).left.vcomp
          π₂.left) πU := by
    intro Y₁ Y₂ eq f π₁ π₂ hπ πU hh
    cases eq
    have hπ' : π₂ = π₁ := hπ
    rw [hπ']
    exact hh
  have hpX : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := VW.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (p'.left.vcomp πG.left) V.proj :=
    iso_vcomp_cast hE.bundleEq g G.projection πG hρG V.proj hgX
  have hqX : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := VW.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
      (q'.left.vcomp πH.left) V.proj :=
    iso_vcomp_cast hF.bundleEq h G'.projection πH hρH V.proj hhX
  have inverseImage_cast : ∀ {Y₁ Y₂ : StackOver S} (eq : Y₁ = Y₂) (Z : ClosedSubstack Y₁.X)
      (f : StackOver.Hom VW Y₁),
      (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) eq) Z).inverseImage
          (cast (congrArg (fun Y : StackOver S => StackOver.Hom VW Y) eq) f).left =
        Z.inverseImage f.left := by
    intro Y₁ Y₂ eq Z f
    cases eq
    rfl
  have hcone : CG.inverseImage p'.left = CH.inverseImage q'.left := by
    have h1 : CG.inverseImage p'.left =
        (G.cone.subcone.inverseImage G.quotient.left).inverseImage g.left :=
      inverseImage_cast hE.bundleEq (G.cone.subcone.inverseImage G.quotient.left) g
    have h2 : CH.inverseImage q'.left =
        (G'.cone.subcone.inverseImage G'.quotient.left).inverseImage h.left :=
      inverseImage_cast hF.bundleEq (G'.cone.subcone.inverseImage G'.quotient.left) h
    rw [h1, h2]
    exact hconeEq
  let e : ℤ := b + (s₀ : ℤ) - (s₁ : ℤ)
  have hdG : e + (r₁ : ℤ) = b + (r₀ : ℤ) := by
    dsimp only [e]
    omega
  have hdH : e + (s₁ : ℤ) = b + (s₀ : ℤ) := by
    dsimp only [e]
    omega
  have hdeg : b + (r₀ : ℤ) - (r₁ : ℤ) = e := by
    dsimp only [e]
    omega
  have hRankNat : r₁ + s₀ = s₁ + r₀ := by omega
  have hdimCG' : ∀ x : GeometricPoint (CG.toStackOver VG).X,
      HasDimensionAt (CG.toStackOver VG) x (e + (r₁ : ℤ)) := by
    rw [hdG]
    exact hdimCG
  have hdimCH' : ∀ x : GeometricPoint (CH.toStackOver VH).X,
      HasDimensionAt (CH.toStackOver VH) x (e + (s₁ : ℤ)) := by
    rw [hdH]
    exact hdimCH
  have cast_eq_reindex : ∀ {m n : ℤ} (eq : m = n) (z : rationalChowGroup VW.X n),
      (eq.symm ▸ z) = rationalChowReindex (X := VW.X) eq.symm z := by
    intro m n eq z
    cases eq
    rfl
  have hdeg2 : (e + (r₁ : ℤ)) + (s₀ : ℤ) = (e + (s₁ : ℤ)) + (r₀ : ℤ) := by
    dsimp only [e]
    omega
  have hCycleGen : ∀ (hd : (e + (r₁ : ℤ)) + (s₀ : ℤ) = (e + (s₁ : ℤ)) + (r₀ : ℤ)),
      rationalChowFlatPullback hVW hVG p' hpFlat s₀ hpDim (e + (r₁ : ℤ))
          (closedSubstackFundamentalChowClass VG hVG CG (e + (r₁ : ℤ))) =
        hd.symm ▸
          rationalChowFlatPullback hVW hVH q' hqFlat r₀ hqDim (e + (s₁ : ℤ))
            (closedSubstackFundamentalChowClass VH hVH CH (e + (s₁ : ℤ))) := by
    intro hd
    rw [dmFlatPullbackClosedFundamentalClass hVW hVG p' hpFlat s₀ hpDim CG (e + (r₁ : ℤ))
      hdimCG']
    rw [dmFlatPullbackClosedFundamentalClass hVW hVH q' hqFlat r₀ hqDim CH (e + (s₁ : ℤ))
      hdimCH']
    rw [cast_eq_reindex hd]
    rw [closedSubstackFundamentalChowClass_reindex]
    exact congrArg (fun Z => closedSubstackFundamentalChowClass VW hVW Z _) hcone
  have hmain : coneChartZeroSectionClass X hX r₁ hE.M₁ hE.V₁ hVG hfG hrG CG e =
      coneChartZeroSectionClass X hX s₁ hF.M₁ hF.V₁ hVH hfH hrH CH e := by
    have h := conePresentationIndependenceOverField X hX r₁ s₁ (r₁ + s₀) hE.M₁ hE.V₁ hF.M₁
      hF.V₁ N V hVG hVH hU hfG hfH hVflat hrG hrH hVdim p' q' hpX hqX s₀ r₀ hpFlat hqFlat
      hpDim hqDim rfl hRankNat e (e + (r₁ : ℤ)) (e + (s₁ : ℤ)) rfl rfl
      (closedSubstackFundamentalChowClass VG hVG CG (e + (r₁ : ℤ)))
      (closedSubstackFundamentalChowClass VH hVH CH (e + (s₁ : ℤ))) (hCycleGen (by omega))
    show rationalChowZeroSectionGysin X hX r₁ hE.M₁ hE.V₁ hVG hfG hrG e
        (closedSubstackFundamentalChowClass VG hVG CG (e + (r₁ : ℤ))) =
      rationalChowZeroSectionGysin X hX s₁ hF.M₁ hF.V₁ hVH hfH hrH e
        (closedSubstackFundamentalChowClass VH hVH CH (e + (s₁ : ℤ)))
    exact h
  rw [behrendFantechiVirtualClass_eq, behrendFantechiVirtualClass_eq]
  change rationalChowReindex (X := X.X)
      (show b + (r₀ : ℤ) - (r₁ : ℤ) = b + (s₀ : ℤ) - (s₁ : ℤ) by omega)
      (coneChartZeroSectionClass X hX r₁ hE.M₁ hE.V₁ hVG hfG hrG CG
        (b + (r₀ : ℤ) - (r₁ : ℤ))) =
    coneChartZeroSectionClass X hX s₁ hF.M₁ hF.V₁ hVH hfH hrH CH
      (b + (s₀ : ℤ) - (s₁ : ℤ))
  have hReindexChart : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂),
      rationalChowReindex (X := X.X) hk
        (coneChartZeroSectionClass X hX r₁ hE.M₁ hE.V₁ hVG hfG hrG CG k₁) =
      coneChartZeroSectionClass X hX r₁ hE.M₁ hE.V₁ hVG hfG hrG CG k₂ := by
    intro k₁ k₂ hk
    subst hk
    rfl
  refine (rationalChowReindex_eq_proof _ hdeg _).trans ?_
  rw [hReindexChart hdeg]
  exact hmain

end HodgeAtoms.Stack
