module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation_public.torsorQuotientCoconeDescent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_moduli_space_exists
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack SchemeEtaleZariski

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)

open QRR
open Opposite CategoryTheory.Limits AlgebraicTopology.Singular
/-- Realize the cotangent lines, normal terms, and each marked normal
insertion on the central degree slice with its joint evaluation. -/
theorem bigJFixed_central_presentation (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme) :
    let _hF := degreeStableMapProperty_isClosed F n β
    let H : FppfSliceStack S := ⟨(degreeStableMapProperty F n β).fullsubcategory,
      HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} F n β,
      HilbertGraph.homologicalDegreeComponent_isStack.{0} F n β⟩
    let M := stableMapDMRealization F n β
    let Fn := schemePower F.over n
    let ev := evaluationProductMorphism F n β
    let mark := fun j => (sliceStackMapToScheme (X := H) (V := F.over)
      (stableMapSliceMarkedEvaluation F n β j)).val
    let hM := stableMapDMRealization_dm F n β
    ∃ (U : StableMapUniversalCurve F n β)
      (R : ∀ α, StableMapIndexResolution U hM.1 ((normalChartEtaleModule F.scheme).obj (V α).obj))
      (E₀ : W → StackFiniteLocallyFreeModule (schemeStack F.scheme))
      (hH : IsSeparatedDMFiniteType (Base(H))) (_pr : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      (p : StackOver.Hom M (Base(H))) (_hp : IsProperMorphismDMStacks hM hH p)
      (Y : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace Y))
      (_hc : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 Y.left π.left)
      (desc : _) (_hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) desc)
      (E G : W → StackFiniteLocallyFreeModule (Base(H)).X)
      (B : Fin n → StackFiniteLocallyFreeModule (Base(H)).X)
      (fev : StackOver.Hom (Base(H)) (schemeOverStack Fn)),
      (∃ e : M = Base(H), p = eqToHom (congrArg StackOver.toOver e)) ∧
      p.left.IsFiberwiseEquiv ∧
      (∀ α z w, ((E α).pullback z).rank w = (R α).rankA) ∧
      (∀ α z w, ((G α).pullback z).rank w = (R α).rankB) ∧
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (E α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EA)) ∧
      (∀ α, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (G α)) ≅
        stackFiniteLocallyFree_toEtale (R α).EB)) ∧
      (∀ i z t, ((B i).pullback z).rank t = 1) ∧
      (∀ i, Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left (B i)) ≅
        stableMapPsiPowerCotangentModule F n β hM.1
          (chosenStableMapMarkedCotangentPresentation F n β hM.1) i)) ∧
    (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) z j,
      (((fev.left.app T).toFunctor.obj z).down.as ≫ WidePullback.π (fun _ : Fin n => F.over.hom) j) =
        (((mark j).left.app T).toFunctor.obj z).down.as) ∧
    (∀ o, (ev.left.app ⟨op S⟩).toFunctor.obj o =
      (fev.left.app ⟨op S⟩).toFunctor.obj ((p.left.app ⟨op S⟩).toFunctor.obj o)) ∧
    (∀ j x t, ((E₀ j).pullback x).rank t = (V j).rank (genericPoint F.scheme)) ∧
    (∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (E₀ j)) ≅ (normalChartEtaleModule F.scheme).obj (V j).obj)) ∧
    let N := fun i j => stackFiniteLocallyFree_pullback fev.left (stackFiniteLocallyFree_pullback
      (schemeStackMap (WidePullback.π (fun _ : Fin n => F.over.hom) i)) (E₀ j))
    (∀ i j z t, ((N i j).pullback z).rank t = (V j).rank (genericPoint F.scheme)) ∧
    ∀ i j, stackFiniteLocallyFree_pullback p.left (N i j) =
      stackFiniteLocallyFree_pullback ev.left (stackFiniteLocallyFree_pullback
        (schemeStackMap (WidePullback.π (fun _ : Fin n => F.over.hom) i)) (E₀ j)) := by
  intro hF H M Fn ev mark hM
  obtain ⟨U,R,E₀,hr,iso⟩ := bigJFixed_normal_bundle F n β V
  obtain ⟨hH,p,eq,fib,hp,E,G,B,hE,hG,ea,eb,hB,eψ⟩ := bigJFixed_central_inputs F n β V U R
  obtain ⟨pr,fev,proj,he⟩ := bigJFixed_central_evaluation F n β
  obtain ⟨Y,π,_,_,hc⟩ := coarseModuliSpace_exists (Base(H)) hH.1 hH.2.1 hH.2.2
  obtain ⟨desc,hd⟩ := torsorQuotientCoconeDescent (𝟙 Tgrp) H H
    (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _)
  refine ⟨U,R,E₀,hH,pr,p,hp,Y,π,hc,desc,hd,E,G,B,fev,eq,fib,hE,hG,ea,eb,hB,eψ,proj,
    (he p eq).1,hr,iso,?_,fun i j => (he p eq).2 _⟩
  exact fun i j => stackFiniteLocallyFree_pullback_rank fev.left _ _
    (stackFiniteLocallyFree_pullback_rank _ _ _ (hr j))
end HodgeAtoms
