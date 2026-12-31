module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
public import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Irreducible
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ResidueDegree
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Sites.Adjunction
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Data.Int.Interval
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Basic
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.CommRingCat
import TauCeti.CategoryTheory.Sites.Limits
import TauCeti.CategoryTheory.Sites.Whiskering

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

private theorem projective_pullback_base_complex {X₁ X₂ : Scheme.{0}}
    (f : X₁ ⟶ S) (g : X₂ ⟶ S) (hf : IsProjective f) (hg : IsProjective g) :
    IsProjective (pullback.fst f g ≫ f) := by
  let Sscheme : Scheme := S
  obtain ⟨P₁⟩ := hf.nonempty_presentation
  obtain ⟨P₂⟩ := hg.nonempty_presentation
  let _ := P₁.isClosedImmersion
  let _ := P₂.isClosedImmersion
  let a := P₁.ambientDimension
  let b := P₂.ambientDimension
  let d := a * b + a + b
  have hd : (a + 1) * (b + 1) = d + 1 := by dsimp [d]; ring
  let ι₁ := Fin (a + 1)
  let ι₂ := Fin (b + 1)
  let iota := Fin (d + 1)
  let D₁ := (FiniteLocallyFreeSheaf.toQuasicoherent Sscheme).obj
    (FiniteLocallyFreeSheaf.free Sscheme ι₁).dual
  let D₂ := (FiniteLocallyFreeSheaf.toQuasicoherent Sscheme).obj
    (FiniteLocallyFreeSheaf.free Sscheme ι₂).dual
  let D := (FiniteLocallyFreeSheaf.toQuasicoherent Sscheme).obj
    (FiniteLocallyFreeSheaf.free Sscheme iota).dual
  let F₁ : Sscheme.Modules := D₁.obj
  let F₂ : Sscheme.Modules := D₂.obj
  let F : Sscheme.Modules := D.obj
  have : F₁.IsQuasicoherent := D₁.property
  have : F₂.IsQuasicoherent := D₂.property
  have : F.IsQuasicoherent := D.property
  have : SheafOfModules.IsFiniteType.{0} F₁ :=
    FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
      (FiniteLocallyFreeSheaf.free Sscheme ι₁).dual
  have : SheafOfModules.IsFiniteType.{0} F₂ :=
    FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
      (FiniteLocallyFreeSheaf.free Sscheme ι₂).dual
  let c₁ := canonicalProjectiveSpaceBundleComparison ι₁ Sscheme
  let c₂ := canonicalProjectiveSpaceBundleComparison ι₂ Sscheme
  let c := canonicalProjectiveSpaceBundleComparison iota Sscheme
  let i₁ : X₁ ⟶ F₁.projectiveBundle := P₁.immersion ≫ c₁.hom.left
  let i₂ : X₂ ⟶ F₂.projectiveBundle := P₂.immersion ≫ c₂.hom.left
  have hc₁ : c₁.hom.left ≫ F₁.projectiveBundleπ = ProjectiveSpace.toBase ι₁ Sscheme :=
    Over.w c₁.hom
  have hc₂ : c₂.hom.left ≫ F₂.projectiveBundleπ = ProjectiveSpace.toBase ι₂ Sscheme :=
    Over.w c₂.hom
  have hc : c.inv.left ≫ ProjectiveSpace.toBase iota Sscheme = F.projectiveBundleπ := Over.w c.inv
  have hi₁ : i₁ ≫ F₁.projectiveBundleπ = f := by
    dsimp [i₁]
    rw [Category.assoc, hc₁, P₁.immersion_toBase]
  have hi₂ : i₂ ≫ F₂.projectiveBundleπ = g := by
    dsimp [i₂]
    rw [Category.assoc, hc₂, P₂.immersion_toBase]
  have : IsIso c₁.hom.left := ⟨c₁.inv.left,
    congrArg CommaMorphism.left c₁.hom_inv_id,
    congrArg CommaMorphism.left c₁.inv_hom_id⟩
  have : IsIso c₂.hom.left := ⟨c₂.inv.left,
    congrArg CommaMorphism.left c₂.hom_inv_id,
    congrArg CommaMorphism.left c₂.inv_hom_id⟩
  have : IsIso c.inv.left := ⟨c.hom.left,
    congrArg CommaMorphism.left c.inv_hom_id,
    congrArg CommaMorphism.left c.hom_inv_id⟩
  have : IsClosedImmersion i₁ := inferInstance
  have : IsClosedImmersion i₂ := inferInstance
  let m₁ : pullback f g ⟶ pullback f F₂.projectiveBundleπ :=
    pullback.lift (pullback.fst f g) (pullback.snd f g ≫ i₂)
      (by rw [Category.assoc, hi₂, pullback.condition])
  have hm₁_pb : IsPullback m₁ (pullback.snd f g)
      (pullback.snd f F₂.projectiveBundleπ) i₂ := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f F₂.projectiveBundleπ)
    simpa [m₁, hi₂] using IsPullback.of_hasPullback f g
  have : IsClosedImmersion m₁ :=
    MorphismProperty.of_isPullback hm₁_pb.flip inferInstance
  let m₂ : pullback f F₂.projectiveBundleπ ⟶
      pullback F₁.projectiveBundleπ F₂.projectiveBundleπ :=
    pullback.lift (pullback.fst f F₂.projectiveBundleπ ≫ i₁)
      (pullback.snd f F₂.projectiveBundleπ)
      (by rw [Category.assoc, hi₁, pullback.condition])
  have hm₂_pb : IsPullback m₂ (pullback.fst f F₂.projectiveBundleπ)
      (pullback.fst F₁.projectiveBundleπ F₂.projectiveBundleπ) i₁ := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback F₁.projectiveBundleπ F₂.projectiveBundleπ).flip
    simpa [m₂, hi₁] using (IsPullback.of_hasPullback f F₂.projectiveBundleπ).flip
  have : IsClosedImmersion m₂ :=
    MorphismProperty.of_isPullback hm₂_pb.flip inferInstance
  let seg := relativeSegreEmbedding Sscheme F₁ F₂
  have : IsClosedImmersion seg.val := seg.property.1
  let d₁ := TauCeti.SheafOfModules.dualFreeIso (R := Sscheme.sheaf) ι₁
  let d₂ := TauCeti.SheafOfModules.dualFreeIso (R := Sscheme.sheaf) ι₂
  let d₀ := TauCeti.SheafOfModules.dualFreeIso (R := Sscheme.sheaf) iota
  let eFin : ι₁ × ι₂ ≃ iota := finProdFinEquiv.trans (finCongr hd)
  let F₁₂ : Sscheme.Modules := F₁ ⊗ F₂
  let φ : F₁₂ ≅ (Scheme.Modules.pullback (𝟙 Sscheme)).obj F :=
    (MonoidalCategory.tensorIso d₁ d₂) ≪≫
      TauCeti.SheafOfModules.freeTensorFreeIso (R := Sscheme.sheaf) ι₁ ι₂ ≪≫
      SheafOfModules.freeCongr eFin ≪≫
      d₀.symm ≪≫ ((Scheme.Modules.pullbackId Sscheme).app F).symm
  let data := existsUnique_projectiveBundleBaseChange_chartCanonical
    (𝟙 Sscheme) F F₁₂ φ
  let eBC := Classical.choose (Classical.choose_spec data)
  have heBC : eBC.hom ≫ pullback.snd F.projectiveBundleπ (𝟙 Sscheme) =
      F₁₂.projectiveBundleπ :=
    (Classical.choose_spec (Classical.choose_spec data)).1.1
  let projIso : F₁₂.projectiveBundle ⟶ F.projectiveBundle :=
    eBC.hom ≫ pullback.fst F.projectiveBundleπ (𝟙 Sscheme)
  have : IsIso (pullback.fst F.projectiveBundleπ (𝟙 Sscheme)) := inferInstance
  have : IsIso projIso := inferInstance
  have hprojIso : projIso ≫ F.projectiveBundleπ = F₁₂.projectiveBundleπ := by
    dsimp [projIso]
    rw [Category.assoc, pullback.condition, Category.comp_id, heBC]
  let emb : pullback f g ⟶ ProjectiveSpace iota Sscheme :=
    m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫ c.inv.left
  have hemb : emb ≫ ProjectiveSpace.toBase iota Sscheme = pullback.fst f g ≫ f := by
    calc emb ≫ ProjectiveSpace.toBase iota Sscheme
        = m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫
            (c.inv.left ≫ ProjectiveSpace.toBase iota Sscheme) := by
              simp only [emb, Category.assoc]
      _ = m₁ ≫ m₂ ≫ seg.val ≫ (projIso ≫ F.projectiveBundleπ) := by rw [hc]
      _ = m₁ ≫ m₂ ≫ (seg.val ≫ F₁₂.projectiveBundleπ) := by rw [hprojIso]
      _ = m₁ ≫ (m₂ ≫ pullback.fst F₁.projectiveBundleπ F₂.projectiveBundleπ) ≫
            F₁.projectiveBundleπ := by
              rw [seg.property.2, Category.assoc]
      _ = m₁ ≫ (pullback.fst f F₂.projectiveBundleπ ≫ i₁) ≫
            F₁.projectiveBundleπ := by rw [pullback.lift_fst]
      _ = (m₁ ≫ pullback.fst f F₂.projectiveBundleπ) ≫ f := by
            rw [Category.assoc, hi₁, Category.assoc]
      _ = pullback.fst f g ≫ f := by rw [pullback.lift_fst]
  exact ⟨⟨{ ambientDimension := d, immersion := emb, immersion_toBase := hemb }⟩⟩

/-- The deformation blowup and its exceptional divisor are projective and smooth
of consecutive dimensions. -/
@[blueprint "degeneration_exceptional_and_blowup_projective_smooth"]
theorem degenerationExceptionalAndBlowupProjectiveSmooth
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    : ∃ n : ℕ, SmoothOfRelativeDimension n (D̂[X,I]).hom ∧
      SmoothOfRelativeDimension (n + 1) (W[X,I]).hom ∧
      IsProjective (D̂[X,I]).hom ∧ IsProjective (W[X,I]).hom := by
  letI : AlgebraicGeometry.IsIntegral X.left := hX.1
  obtain ⟨nX, hnX⟩ := Smooth.exists_smoothOfRelativeDimension X.hom
  letI : SmoothOfRelativeDimension nX X.hom := hnX
  have hPlineDim : SmoothOfRelativeDimension 1 (Pline).hom := by
    simpa using HodgeAtoms.projective_space_smooth_relative_dimension 1
  letI : SmoothOfRelativeDimension 1 (Pline).hom := hPlineDim
  let m := 1 + nX
  have hbase : SmoothOfRelativeDimension 1 (pullback.fst X.hom (Pline).hom) := by
    infer_instance
  have hmY : SmoothOfRelativeDimension m (X ⊗ Pline).hom := by
    change SmoothOfRelativeDimension m (pullback.fst X.hom (Pline).hom ≫ X.hom)
    letI : SmoothOfRelativeDimension 1 (pullback.fst X.hom (Pline).hom) := hbase
    simpa [m] using
      (smoothOfRelativeDimension_comp 1 nX (pullback.fst X.hom (Pline).hom) X.hom)
  have hm : 1 ≤ m := by
    dsimp [m]
    omega
  have hPlineproj : IsProjective (Pline).hom := by
    refine ⟨⟨{
      ambientDimension := 1
      immersion := 𝟙 (Pline).left
      immersion_toBase := by simp
    }⟩⟩
  letI : IsProjective (Pline).hom := hPlineproj
  letI : IsProper (Pline).hom := IsProjective.isProper
  obtain ⟨nI, hnI⟩ := Smooth.exists_smoothOfRelativeDimension (I.subschemeι ≫ X.hom)
  letI : SmoothOfRelativeDimension nI (I.subschemeι ≫ X.hom) := hnI
  let source : Over S := Z[X,I]
  let inclusion : source ⟶ X := Over.homMk I.subschemeι rfl
  let sourceProd : Over S := source ⊗ 𝟙_ (Over S)
  let zeroSection := scalingActionEndpoint (B := S) (0 : Fin 2)
  let productMap := inclusion ⊗ₘ zeroSection
  let j := productMap.left
  have hSection : IsClosedImmersion zeroSection.left := by
    have hs : zeroSection.left ≫ (Pline).hom = 𝟙 S := by simpa using Over.w zeroSection
    exact AlgebraicGeometry.Scheme.Hom.isClosedImmersion_of_comp_eq_id zeroSection.left hs
  have hInclusion : IsClosedImmersion inclusion.left := by
    change IsClosedImmersion I.subschemeι
    infer_instance
  have e1 : source.hom = inclusion.left ≫ X.hom := (Over.w inclusion).symm
  have e2 : (𝟙 S) = zeroSection.left ≫ (Pline).hom := by
    simpa using (Over.w zeroSection).symm
  have hj : IsClosedImmersion j := by
    let hmultiplicative : MorphismProperty.IsMultiplicative @IsClosedImmersion := inferInstance
    letI : MorphismProperty.IsStableUnderComposition @IsClosedImmersion :=
      hmultiplicative.toIsStableUnderComposition
    change IsClosedImmersion (inclusion ⊗ₘ zeroSection).left
    rw [Over.tensorHom_left]
    simpa [e1, e2] using
      (MorphismProperty.pullbackMap (P := @IsClosedImmersion) hInclusion hSection e1 e2)
  letI : IsClosedImmersion j := hj
  have hji : IsIso j.toImage := inferInstance
  have hcomm : (j.toImage ≫ j.ker.subschemeι) ≫ (X ⊗ Pline).hom =
      sourceProd.hom := by
    change j.toImage ≫ j.ker.subschemeι ≫ (X ⊗ Pline).hom = sourceProd.hom
    rw [← Category.assoc, Scheme.Hom.toImage_imageι]
    exact Over.w productMap
  have hsourceDim : SmoothOfRelativeDimension nI sourceProd.hom := by
    change SmoothOfRelativeDimension nI (pullback.fst source.hom (𝟙 S) ≫ source.hom)
    letI : SmoothOfRelativeDimension 0 (pullback.fst source.hom (𝟙 S)) := by infer_instance
    letI : SmoothOfRelativeDimension nI source.hom := by
      change SmoothOfRelativeDimension nI (I.subschemeι ≫ X.hom)
      exact hnI
    simpa using (smoothOfRelativeDimension_comp 0 nI
      (pullback.fst source.hom (𝟙 S)) source.hom)
  have hImageArrow : Arrow.mk sourceProd.hom ≅
      Arrow.mk (j.ker.subschemeι ≫ (X ⊗ Pline).hom) :=
    Arrow.isoMk (asIso j.toImage) (Iso.refl S) hcomm
  have hRelLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} nI) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
  have hRelRespectsIso : MorphismProperty.RespectsIso
      (@SmoothOfRelativeDimension.{0} nI) := hRelLocal.toRespects
  letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} nI) := hRelRespectsIso
  have hCcomm : (masterBlowupCentreSubschemeIso X I).hom ≫
      ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) = (I.subschemeι ≫ X.hom) ≫ 𝟙 S := by
    rw [Category.comp_id, ← Over.w (fst X Pline), ← Category.assoc (C[X,I]).subschemeι,
      ← Category.assoc (masterBlowupCentreSubschemeIso X I).hom,
      masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst]
  have hCarrow : Arrow.mk (I.subschemeι ≫ X.hom) ≅
      Arrow.mk ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) :=
    Arrow.isoMk (masterBlowupCentreSubschemeIso X I) (Iso.refl S) hCcomm
  have hCrel : SmoothOfRelativeDimension nI
      ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) :=
    (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension nI) hCarrow).mp hnI
  have hCsm : Smooth ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) :=
    SmoothOfRelativeDimension.smooth nI _
  have hW' : SmoothOfRelativeDimension m ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom) := by
    letI : SmoothOfRelativeDimension m (X ⊗ Pline).hom := hmY
    letI : Smooth ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) := hCsm
    exact smoothOfRelativeDimension_blowUpπ_comp_of_smooth (X ⊗ Pline).hom m (C[X,I])
  have hW : SmoothOfRelativeDimension m (W[X,I]).hom := by
    have hWRelLocal : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} m) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{0} m) :=
      hWRelLocal.toRespects
    have hWarrow : Arrow.mk (W[X,I]).hom ≅
        Arrow.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom) :=
      Arrow.isoMk (eqToIso (masterBlowup_left X I)) (Iso.refl S) (by
        simp [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc])
    exact (MorphismProperty.arrow_mk_iso_iff (@SmoothOfRelativeDimension m) hWarrow).mpr hW'
  have hD : SmoothOfRelativeDimension (m - 1) (D̂[X,I]).hom := by
    have hIrrX : IrreducibleSpace X.left :=
      TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace X.hom
    have hIrrI : IrreducibleSpace I.subscheme :=
      TauCeti.AlgebraicGeometry.Smooth.irreducibleSpace_of_connectedSpace
        (I.subschemeι ≫ X.hom)
    letI : IrreducibleSpace X.left := hIrrX
    letI : IrreducibleSpace I.subscheme := hIrrI
    have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := by
      change LocallyOfFiniteType X.hom
      infer_instance
    have : LocallyOfFiniteType (I.subscheme ↘ Spec (CommRingCat.of ℂ)) := by
      rw [Scheme.IdealSheafData.over_eq_subschemeι_comp]
      infer_instance
    have hdimX : topologicalKrullDim X.left = nX :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension X.hom
    have hdimI : topologicalKrullDim I.subscheme = nI :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (I.subschemeι ≫ X.hom)
    let generic : I.subscheme := genericPoint I.subscheme
    have hη0 : Order.coheight generic = 0 :=
      Order.IsMax.coheight_eq_zero TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
    obtain ⟨k, hk, hkX⟩ := hcodim generic
    have hk0 : k = 0 := by
      apply WithTop.coe_injective
      calc
        (k : ℕ∞) = Order.coheight generic := hk
        _ = 0 := hη0
    have hηX : Order.coheight (I.subschemeι generic) = r := by
      simpa [hk0] using hkX.symm
    have hheight (z : I.subscheme) : Order.height (I.subschemeι z) = Order.height z :=
      TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero ℂ
        I.subschemeι (by
          rw [AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]
          exact one_ne_zero)
    have hsumI :
        (Order.coheight generic : WithBot ℕ∞) + (Order.height generic : WithBot ℕ∞) =
          (nI : WithBot ℕ∞) := by
      rw [← hdimI]
      exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ generic
    have hsumX :
        (Order.coheight (I.subschemeι generic) : WithBot ℕ∞) +
          (Order.height (I.subschemeι generic) : WithBot ℕ∞) = (nX : WithBot ℕ∞) := by
      rw [← hdimX]
      exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
        (I.subschemeι generic)
    have hheightGeneric : (Order.height generic : WithBot ℕ∞) = (nI : WithBot ℕ∞) := by
      simpa [hη0] using hsumI
    have hdimWB : (r : WithBot ℕ∞) + (nI : WithBot ℕ∞) = (nX : WithBot ℕ∞) := by
      calc
        (r : WithBot ℕ∞) + (nI : WithBot ℕ∞) =
            (Order.coheight (I.subschemeι generic) : WithBot ℕ∞) +
              (Order.height (I.subschemeι generic) : WithBot ℕ∞) := by
                rw [hηX, hheight generic, ← hheightGeneric]
                norm_cast
        _ = (nX : WithBot ℕ∞) := hsumX
    have hdimNat : nX = nI + r := by
      have hcast : r + nI = nX := by exact_mod_cast hdimWB
      omega
    have hrC : r + 1 ≤ m := by
      dsimp [m]
      omega
    have hdimC : m - (r + 1) = nI := by
      dsimp [m]
      omega
    letI : SmoothOfRelativeDimension (m - (r + 1))
        ((C[X,I]).subschemeι ≫ (X ⊗ Pline).hom) := by
      rw [hdimC]
      exact hCrel
    change SmoothOfRelativeDimension (m - 1)
      ((C[X,I]).exceptionalDivisor.subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
    exact AlgebraicGeometry.smoothOfRelativeDimension_exceptional
      (X ⊗ Pline).hom m (r + 1) (C[X,I]) hrC
  have hYproj : IsProjective (X ⊗ Pline).hom := by
    change IsProjective (pullback.fst X.hom (Pline).hom ≫ X.hom)
    exact projective_pullback_base_complex X.hom (Pline).hom hX.2 hPlineproj
  have hWproj' : IsProjective ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom) := by
    letI : IsProjective (X ⊗ Pline).hom := hYproj
    exact (HodgeAtoms.blowup_projectivity (X := X ⊗ Pline) (C[X,I])).2
  have hWproj : IsProjective (W[X,I]).hom := by
    obtain ⟨P⟩ := hWproj'.nonempty_presentation
    haveI := P.isClosedImmersion
    exact ⟨⟨{
      ambientDimension := P.ambientDimension
      immersion := eqToHom (masterBlowup_left X I) ≫ P.immersion
      immersion_toBase := by
        rw [Category.assoc, P.immersion_toBase, ← Category.assoc, ← masterBlowupBlowdown_left,
          ← masterBlowup_hom] }⟩⟩
  have hDproj : IsProjective (D̂[X,I]).hom := by
    change IsProjective ((C[X,I]).exceptionalDivisor.subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
    exact HodgeAtoms.projective_closedImmersion_comp _ _ (by infer_instance) hWproj'
  refine ⟨m - 1, ?_, ?_, hDproj, hWproj⟩
  · exact hD
  · have hdim : m - 1 + 1 = m := Nat.sub_add_cancel hm
    simpa [hdim] using hW

end HodgeAtoms
