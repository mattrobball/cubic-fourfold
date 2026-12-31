module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import Mathlib.Algebra.Category.Grp.CartesianMonoidal
import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Order.Sigma
public import Mathlib.RingTheory.Henselian
public import Mathlib.SetTheory.Cardinal.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_virtual_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_cone_partition_of_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_map_obstruction_complex.api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory

set_option synthInstance.maxSize 512
set_option quotPrecheck false

local notation "BaseC" => Spec (CommRingCat.of ℂ)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport of a realization square along a second presentation of the same object. -/
private theorem comm_transport {C : Type*} [Category C] {X Y Z W V : C} (e : Y ≅ X) (f : Z ≅ Y)
    (φ : Y ⟶ W) (m : Z ⟶ V) (h : V ⟶ W) (hc : f.hom ≫ φ = m ≫ h) :
    e.symm.hom ≫ φ = ((e.symm ≪≫ f.symm).hom ≫ m) ≫ h := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hc, Iso.inv_hom_id_assoc]

/-- On the universal square the relative obstruction complex has a global two-term resolution of
constant ranks whose difference is `d + c₁(T_Y) · β`. -/
private theorem exists_resolution_on_square
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (moduli : StackOver BaseC)
    (_hModuliEq : moduli = stableMapDMRealization Y n β)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U moduli.X)
    (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (isTargetLift : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom U (schemeStack Y.scheme) → Prop)
    (_hSquareEq : ∃ (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B),
      HEq p p₀ ∧
      U = twoFibreProductStack p₀ q ∧
      HEq π (TauCeti.Stack.twoFiberProduct.fst p₀ q) ∧
      HEq ρ (TauCeti.Stack.twoFiberProduct.snd p₀ q) ∧
      HEq eComm (twoFibreProductComm p₀ q) ∧
      HEq isTargetLift (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q h F))
    (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) moduli p q π ρ eComm isTargetLift) :
    ∃ (G : CochainComplex (Modules moduli.X) ℤ) (r₁ r₀ : ℕ),
      G.IsStrictlyGE (-1) ∧ G.IsStrictlyLE 0 ∧
      SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing moduli.X.toSchPseudofunctor)) (G.X (-1)) ∧
      SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing moduli.X.toSchPseudofunctor)) (G.X 0) ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison moduli.X).inv).obj
          (G.X (-1))) r₁ ∧
      EtaleModuleHasRank
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison moduli.X).inv).obj
          (G.X 0)) r₀ ∧
      Nonempty (relativeMapObstructionComplex D.F π (SDM Y.scheme) D.hU D.hM
        (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap)
          (SDM BaseC) (SDM Y.scheme)).structureMap).1 ≅ DerivedCategory.Q.obj G) ∧
      (Nonempty (GeometricPoint moduli.X) →
        (r₀ : ℤ) - (r₁ : ℤ) = (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β) := by
  subst _hModuliEq
  obtain ⟨p₀, hp, hUeq, hπ, hρ, hec, htl⟩ := _hSquareEq
  cases eq_of_heq hp
  subst hUeq
  cases eq_of_heq hπ
  cases eq_of_heq hρ
  cases eq_of_heq hec
  cases eq_of_heq htl
  obtain ⟨G, r₁, r₀, hG1, hG0, hflf1, hflf0, hr1, hr0, ⟨eG⟩, hdeg⟩ :=
    stableMapVirtualRank Y d n β p q D.hM D.hU (SDM Y.scheme) (SDM BaseC) D.h D.F
      D.valid.1 D.hc
  exact ⟨G, r₁, r₀, hG1, hG0, hflf1, hflf0, hr1, hr0,
    ⟨eqToIso (relativeMapObstructionComplex_eq _ _ _ _ _ _) ≪≫ eG⟩, hdeg⟩

set_option cleanup.letToHave false in
/-- Given universal stable-map relative obstruction-theory data `D : StableMapRelativePOTData`
on `p : M → B_n`, there exists a finite clopen partition of `M` into separated finite-type
Deligne–Mumford stacks on which every realizing `RelativePerfectObstructionTheory` pulls back
with `ConeHypotheses` and constant virtual relative rank `r₀ - r₁ = d + c₁(T_Y) · β` on every
nonempty piece. -/
@[blueprint "stable_map_cone_partition_and_rank"]
theorem stableMapConePartitionAndRank
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (moduli : StackOver BaseC)
    (_hModuliEq : moduli = stableMapDMRealization Y n β)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U moduli.X)
    (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (isTargetLift : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom U (schemeStack Y.scheme) → Prop)
    (_hSquareEq : ∃ (p₀ : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B),
      HEq p p₀ ∧
      U = twoFibreProductStack p₀ q ∧
      HEq π (TauCeti.Stack.twoFiberProduct.fst p₀ q) ∧
      HEq ρ (TauCeti.Stack.twoFiberProduct.snd p₀ q) ∧
      HEq eComm (twoFibreProductComm p₀ q) ∧
      HEq isTargetLift (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p₀ q h F))
    (D : StableMapRelativePOTData Y.structureMap ((n : ℤ) - 3) moduli p q π ρ eComm isTargetLift) :
    let S : Scheme := BaseC
    let relRank : ℤ := (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2 β
    let M := moduli.X
    let y := schemeStackMap Y.structureMap
    let hM_sep : IsSeparatedDMFiniteType moduli := ⟨D.hM, D.hSep, D.hFT⟩
    let Bover : StackOver S := ⟨B, D.b⟩
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y.scheme)).structureMap).1
    let E := (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π D.hM D.hU)).obj
      ((DerivedCategory.singleFunctor (Modules U) 0).obj
        (dmModulePullbackObj (SDM Y.scheme) D.hU D.F Ω) ⊗
       (DerivedCategory.singleFunctor (Modules U) (-1)).obj
        (D.system.descent π D.hU D.hM D.hc).data.line)
    have I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) D.hM D.hB D.a
    ∀ (hbc : IsIso (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm I
          (RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a')).val)
      (hproj : IsIso ((canonicalProjectionMorphism
        (structureSheafCommRing M.toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism π D.hM D.hU)).1
          ((DerivedCategory.singleFunctor (Modules U) (-1)).obj
            (D.system.descent π D.hU D.hM D.hc).data.line)
          (I.cotangentObject D.hM D.hB))),
    have φ := @universalCotangentMorphismComposite U M π D.hU D.hM
      ((DerivedCategory.singleFunctor (Modules U) 0).obj
        (dmModulePullbackObj (SDM Y.scheme) D.hU D.F Ω))
      ((DerivedCategory.singleFunctor (Modules U) (-1)).obj
        (D.system.descent π D.hU D.hM D.hc).data.line)
      ((RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a').cotangentObject D.hU D.hC)
      (I.cotangentObject D.hM D.hB)
      (smoothTargetRelativeDifferential Y.structureMap (SDM Y.scheme) (SDM S)
        D.aS D.hU D.hC ρ D.hρ D.a' D.h D.F D.eF).val
      (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm I
        (RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a')).val
      hbc
      (@NodalTraceData.trace U M π D.hU D.hM D.tr (D.system.descent π D.hU D.hM D.hc).data ≫
        (etaleDerivedTensorUnitIso M).inv)
      hproj
    let IsStableMapPOT (pot : RelativePerfectObstructionTheory p D.hM D.hB) : Prop :=
      ∃ (hPres : pot.presentation = I)
        (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
        eE.hom ≫ φ = pot.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject D.hM D.hB) hPres)
    ∃ (ι : Type) (_hFin : Fintype ι)
      (partition : ConePresentationPartition moduli ι)
      (hPiece : ∀ i : ι,
        IsSeparatedDMFiniteType ((partition.piece i).toStackOver moduli))
      (hProper : ∀ i : ι,
        IsProperMorphismDMStacks (hPiece i) hM_sep
          ((partition.piece i).inclusionOver moduli)),
      let pieceMap (i : ι) :
          StackOver.Hom ((partition.piece i).toStackOver moduli) Bover :=
        StackOver.Hom.mk' (((partition.piece i).inclusionOver moduli).left.vcomp p)
          (fun T x =>
            (congrArg (fun f : StackInGroupoids.Hom M B =>
              (⟨B, D.b⟩ : StackOver S).str ((f.app (.mk (op T))).toFunctor.obj
                ((((partition.piece i).inclusionOver moduli).left.app (.mk (op T))).toFunctor.obj x)))
              D.hpOver.symm).trans
            ((StackOver.Hom.str_app D.pOver T _).trans
              (StackOver.Hom.str_app ((partition.piece i).inclusionOver moduli) T x)))
      let pieceSquare (i : ι) :
          ((((partition.piece i).inclusionOver moduli).left ≫ p :
            ((partition.piece i).toStackOver moduli).X.toSchPseudofunctor ⟶
              B.toSchPseudofunctor)) ≅
          (pieceMap i).left ≫ (𝟙 B : StackInGroupoids.Hom B B) :=
        (Bicategory.rightUnitor (((partition.piece i).inclusionOver moduli).left ≫ p :
          ((partition.piece i).toStackOver moduli).X.toSchPseudofunctor ⟶
            B.toSchPseudofunctor)).symm
      ∀ pot : RelativePerfectObstructionTheory p D.hM D.hB,
        IsStableMapPOT pot →
        ∃ (r₁ r₀ : ι → ℕ)
          (potPiece : ∀ i : ι,
            RelativePerfectObstructionTheory (pieceMap i).left (hPiece i).1 D.hB_dim.1)
          (hCone : ∀ i : ι,
            BehrendFantechiConeWitness (E := potPiece i) (hPiece i) D.hB_dim (pieceMap i) (r₁ i) (r₀ i)),
          ∀ i : ι,
            Nonempty (pot.Pullback (potPiece i)
              ((partition.piece i).inclusionOver moduli).left (𝟙 B)
              (pieceSquare i)) ∧
            (Nonempty (GeometricPoint ((partition.piece i).toStackOver moduli).X) →
              (r₀ i : ℤ) - (r₁ i : ℤ) = relRank) := by
  dsimp only
  intro hbc hproj
  -- one global two-term complex of constant ranks resolving the obstruction complex
  obtain ⟨G, r₁, r₀, hG1, hG0, hflf1, hflf0, hr1, hr0, ⟨eG⟩, hdeg⟩ :=
    exists_resolution_on_square Y d n β moduli _hModuliEq p q π ρ eComm isTargetLift
      _hSquareEq D
  have hOSC := (stableMapObstructionComplexWith_iff ..).mp D.valid.2.2.2.2.2
  obtain ⟨-, ⟨eRel⟩, -, _hbc', _hproj', hPresD, eED, hcommD⟩ := hOSC
  have eK := eRel ≪≫ eG
  have := D.pot.isoH0
  have := D.pot.epiHMinus1
  -- the obstruction theory on that complex
  let G' : RelativePerfectObstructionTheory p D.hM D.hB :=
    { presentation := D.pot.presentation
      resolution := G
      boundedBelow := hG1
      boundedAbove := hG0
      finiteLocallyFreeMinusOne := hflf1
      finiteLocallyFreeZero := hflf0
      morphism := (eK.symm ≪≫ eED.symm).hom ≫ D.pot.morphism
      isoH0 := by rw [Functor.map_comp]; infer_instance
      epiHMinus1 := by rw [Functor.map_comp]; infer_instance }
  have hM_sep : IsSeparatedDMFiniteType moduli := ⟨D.hM, D.hSep, D.hFT⟩
  let pB : StackOver.Hom moduli (⟨B, D.b⟩ : StackOver BaseC) :=
    StackOver.Hom.mk' p (fun T x =>
      (congrArg (fun f : StackInGroupoids.Hom moduli.X B =>
        (⟨B, D.b⟩ : StackOver BaseC).str ((f.app (.mk (op T))).toFunctor.obj x))
        D.hpOver.symm).trans (StackOver.Hom.str_app D.pOver T x))
  have hcommG := comm_transport eK eED _ _ _ hcommD
  obtain ⟨ι, hFin, partition, hPiece, hProper, hmain⟩ :=
    conePartition_of_globalResolution hM_sep D.hB_dim pB G' (r₁ := r₁) (r₀ := r₀) ⟨hr1, hr0⟩
      _ _ hPresD eK.symm hcommG
  refine ⟨ι, hFin, partition, hPiece, hProper, ?_⟩
  intro pot hpot
  obtain ⟨potPiece, hCone, hpull⟩ := hmain pot hpot
  refine ⟨fun _ => r₁, fun _ => r₀, potPiece, hCone, fun i => ⟨hpull i, ?_⟩⟩
  rintro ⟨pt⟩
  let := pt.instField
  have := pt.instIsAlgClosed
  exact hdeg ⟨⟨pt.K, pt.point.vcomp ((partition.piece i).inclusionOver moduli).left⟩⟩

end HodgeAtoms.Stack
