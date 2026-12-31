module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Curves.Node.Conductor
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For a prestable curve `X` over `Spec K`, with `K` an algebraically closed field:
`X` is Noetherian, reduced, connected and nonempty, of Krull dimension at most one, and
the blowup along the singular subscheme is a finite scheme-theoretically dominant
modification. -/
@[blueprint "prestable_blowup_instances_general"]
theorem prestableBlowupInstances {K : Type u} [Field K] [IsAlgClosed K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] :
    let f := (X.singularLocus K).blowupToBase
    AlgebraicGeometry.IsNoetherian X ∧ AlgebraicGeometry.IsReduced X ∧ ConnectedSpace X ∧ Nonempty X ∧
      topologicalKrullDim X ≤ 1 ∧ IsFinite f ∧ IsModification f ∧
      IsSchemeTheoreticallyDominant f := by
  intro f
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have hNoethX : AlgebraicGeometry.IsNoetherian X := {
    __ := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    __ := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of K)) }
  have hredX : AlgebraicGeometry.IsReduced X := hnodal.isReduced
  have hconnX : ConnectedSpace X :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X ↘ Spec (.of K))
  have hneX : Nonempty X := (X ↘ Spec (.of K)).surjective.nonempty
  have hdimX : topologicalKrullDim X ≤ 1 :=
    ((familyOfCurves_iff_of_field (X ↘ Spec (.of K))).mp inferInstance).2
  have hfin : IsFinite f := X.isFinite_blowupToBase_singularLocus hnodal
  have hint : interior ((X.singularLocus K).support : Set X) = ∅ := by
    have hd : Dense ((X ↘ Spec (.of K)).smoothLocus : Set X) :=
      have := hnodal.geometricallyReduced
      (X ↘ Spec (.of K)).dense_smoothLocus_of_geometricallyReduced
    rw [X.support_singularLocus_eq_compl_smoothLocus, interior_compl, hd.closure_eq, Set.compl_univ]
  have hmod : IsModification f := (X.singularLocus K).isModification_blowupToBase
    (fun U ↦ have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
      IsNoetherian.noetherian _) hint
  have hdom : IsSchemeTheoreticallyDominant f := .of_isDominant f
  exact ⟨hNoethX, hredX, hconnX, hneX, hdimX, hfin, hmod, hdom⟩

/-- For a prestable curve `X` over `Spec K`, with `K` an algebraically closed field,
the number of edges of the dual graph is at most the dimension over `K` of the global
sections of the cokernel `𝒬` of `𝒪_X → f_*𝒪_B`, where `f` is the blowup along the
singular subscheme. -/
@[blueprint "prestable_cokernel_finrank_ge_card_edges"]
theorem prestableCokernelFinrankGeCardEdges {K : Type u} [Field K] [IsAlgClosed K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] {n : ℕ}
    (p : Fin n → (X ↘ Spec (.of K)).smoothLocus) :
    let G := X.dualGraph p
    let f := (X.singularLocus K).blowupToBase
    let Q : X.Modules := cokernel (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
    Fintype.card G.Edge ≤ Module.finrank K Γ(Q, ⊤) := by
  intro G f Q
  have hnodal : AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  obtain ⟨hNoethX, hredX, hconnX, hneX, hdimX, hfin, hmod, hdom⟩ :=
    prestableBlowupInstances (K := K) X
  let S := f.conductor.subscheme
  let i : S ⟶ X := f.conductor.subschemeι
  have _ : IsArtinianScheme S := f.isArtinianScheme_conductor_subscheme hdimX
  have _ : DiscreteTopology S := inferInstance
  have _ : Fintype S := Fintype.ofFinite S
  let _ : S.Over (Spec (.of K)) := ⟨i ≫ X ↘ Spec (.of K)⟩
  have _ : i.IsOver (Spec (.of K)) := ⟨rfl⟩
  let GS : S.Modules := (Scheme.Modules.pullback i).obj Q
  have _ : Q.IsQuasicoherent := f.isQuasicoherent_cokernel_unitToPushforwardObjUnit
  have hQ_fin_aff : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(Q, U) := fun U ↦
    Scheme.Modules.finite_sections_of_isAffineOpen Q U.val U.property
  have hQ_fin_glob : FiniteDimensional K Γ(Q, ⊤) :=
    f.moduleFinite_globalSections_cokernel_unitToPushforwardObjUnit K hdimX
  let eQG : Scheme.Modules.Cohomology Q 0 ≃ₗ[K] Scheme.Modules.Cohomology GS 0 :=
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso K f.cokernelUnitToPushforwardIsoPushforward 0).trans
      (i.cohomologyPushforwardBaseLinearEquiv K GS 0)
  let US : S → S.Opens := fun s ↦ ⟨{s}, isOpen_discrete _⟩
  have hcoverS : ⨆ s : S, US s = ⊤ := by
    rw [eq_top_iff]
    intro s _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨s, Set.mem_singleton s⟩
  have hdisjS : Pairwise (Function.onFun Disjoint US) := by
    intro s t hst
    dsimp only [Function.onFun]
    rw [disjoint_iff]
    ext x
    refine ⟨fun ⟨hs, ht⟩ ↦ False.elim ?_, fun h ↦ h.elim⟩
    exact hst (hs.symm.trans ht)
  let eSplit := (Scheme.Modules.cohomologyZeroBaseLinearEquiv K X Q).symm.trans
    (eQG.trans (Scheme.Modules.cohomologyClopenCoverLinearEquiv US K hcoverS hdisjS GS 0))
  have hfin_prod : FiniteDimensional K (∀ s : S,
      Scheme.Modules.Cohomology ((Scheme.Modules.restrictFunctor (US s).ι).obj GS) 0) :=
    Module.Finite.equiv eSplit
  have hfin_pt (s : S) : FiniteDimensional K
      (Scheme.Modules.Cohomology ((Scheme.Modules.restrictFunctor (US s).ι).obj GS) 0) := by
    let proj : (∀ t : S, Scheme.Modules.Cohomology
        ((Scheme.Modules.restrictFunctor (US t).ι).obj GS) 0) →ₗ[K]
        Scheme.Modules.Cohomology ((Scheme.Modules.restrictFunctor (US s).ι).obj GS) 0 :=
      LinearMap.proj s
    exact Module.Finite.of_surjective proj (Function.surjective_eval s)
  have hpos_pt (s : S) : 1 ≤ Module.finrank K
      (Scheme.Modules.Cohomology ((Scheme.Modules.restrictFunctor (US s).ι).obj GS) 0) := by
    suffices Nontrivial (Scheme.Modules.Cohomology
        ((Scheme.Modules.restrictFunctor (US s).ι).obj GS) 0) from Module.finrank_pos
    have he1 : Nontrivial (Scheme.Modules.Cohomology
          ((Scheme.Modules.restrictFunctor (US s).ι).obj GS) 0) ↔
        Nontrivial Γ(GS.restrict (US s).ι, ⊤) :=
      (Scheme.Modules.cohomologyZeroBaseLinearEquiv K (US s).toScheme
        (GS.restrict (US s).ι)).toEquiv.nontrivial_congr
    have he2 : Nontrivial Γ(GS.restrict (US s).ι, ⊤) ↔ Nontrivial Γ(GS, US s) :=
      ((GS.restrictAppTopIso (US s)).addCommGroupIsoToAddEquiv).toEquiv.nontrivial_congr
    rw [he1, he2]
    by_contra hnot
    have hsub : Subsingleton Γ(GS, US s) := not_nontrivial_iff_subsingleton.mp hnot
    have hclosed : IsClosed (i '' ({s} : Set S)ᶜ) :=
      i.isClosedEmbedding.isClosedMap _ (isClosed_discrete _)
    let Us : X.Opens := ⟨(i '' ({s} : Set S)ᶜ)ᶜ, hclosed.isOpen_compl⟩
    have hisUs : i s ∈ Us := by
      rintro ⟨t, ht, hts⟩
      exact ht (i.isClosedEmbedding.injective hts)
    have hstalk_sub : Subsingleton (Q.presheaf.stalk (i s)) := by
      refine subsingleton_iff_forall_eq 0 |>.mpr fun germ ↦ ?_
      obtain ⟨V, hV, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq Q.presheaf germ
      let W : X.Opens := V ⊓ Us
      have hW : i s ∈ W := ⟨hV, hisUs⟩
      have hpreW : i ⁻¹ᵁ W = US s := by
        ext t
        constructor
        · intro ht
          by_contra hts
          exact ht.2 ⟨t, hts, rfl⟩
        · rintro rfl
          exact hW
      have hsubW : Subsingleton Γ(Q, W) := by
        let eW : Γ(Q, W) ≃ Γ(GS, i ⁻¹ᵁ W) :=
          (AlgebraicGeometry.Scheme.Modules.sectionsLinearEquiv
            f.cokernelUnitToPushforwardIsoPushforward W).toEquiv
        let eW' : Γ(GS, i ⁻¹ᵁ W) ≃ Γ(GS, US s) :=
          (GS.presheaf.mapIso (eqToIso hpreW.symm).op).addCommGroupIsoToAddEquiv.toEquiv
        exact (eW.trans eW').subsingleton_congr.mpr hsub
      have hres : Q.presheaf.map (homOfLE (inf_le_left : W ≤ V)).op a = 0 :=
        hsubW.elim _ _
      rw [← TopCat.Presheaf.germ_res_apply Q.presheaf (homOfLE (inf_le_left : W ≤ V)) (i s) hW a,
        hres, map_zero]
    have hmem_supp : i s ∈ (Q.annihilator hQ_fin_aff).support := by
      rw [f.annihilator_cokernel_unitToPushforwardObjUnit hQ_fin_aff]
      exact (Scheme.IdealSheafData.range_subschemeι f.conductor).le ⟨s, rfl⟩
    exact not_nontrivial_iff_subsingleton.mpr hstalk_sub
      ((Q.mem_support_annihilator_iff_nontrivial_stalk hQ_fin_aff).mp hmem_supp)
  have hcard_le : Fintype.card S ≤ Module.finrank K Γ(Q, ⊤) := by
    rw [eSplit.finrank_eq, Module.finrank_pi_fintype K]
    calc Fintype.card S = ∑ _s : S, 1 := by simp
      _ ≤ ∑ s : S, Module.finrank K (Scheme.Modules.Cohomology
            ((Scheme.Modules.restrictFunctor (US s).ι).obj GS) 0) :=
          Finset.sum_le_sum fun s _ ↦ hpos_pt s
  have hcard_eq : Fintype.card G.Edge = Fintype.card S := by
    have hcond : f.conductor = X.singularLocus K := X.conductor_blowupToBase_singularLocus hnodal
    have hrange : Set.range i = ((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ := by
      rw [Scheme.IdealSheafData.range_subschemeι, hcond, X.support_singularLocus_eq_compl_smoothLocus]
    let e1 : S ≃ Set.range i := Equiv.ofInjective i i.isClosedEmbedding.injective
    let e2 : Set.range i ≃ ↥(((X ↘ Spec (.of K)).smoothLocus : Set X)ᶜ) :=
      { toFun x := ⟨x.1, hrange ▸ x.2⟩
        invFun x := ⟨x.1, hrange.symm ▸ x.2⟩
        left_inv _ := rfl
        right_inv _ := rfl }
    exact Fintype.card_congr ((X.dualGraphEdgeEquiv p).trans (e1.trans e2).symm)
  omega

end HodgeAtoms
