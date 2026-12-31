module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map
import TauCeti.AlgebraicGeometry.ResidueField
import StacksFrontier.Deformation.Examples.Geometric.SchemeMorphismSourceLift
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Vertex
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
import StacksFrontier.Topology.Dimension.Krull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization_seminormal

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry HodgeAtoms.StableMapContraction

namespace HodgeAtoms.Stack

universe u

/-- Pulling a prestable map back along `g` and then forgetting the last marking is the same
as forgetting the last marking and then pulling back. -/
theorem pullback_reindex_castSuccEmb {S V T : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (g : T ⟶ S) :
    (F.pullback g).reindex Fin.castSuccEmb = (F.reindex Fin.castSuccEmb).pullback g :=
  rfl

/-- On a stable geometric fibre, a contracted vertex whose log-canonical degree becomes
nonpositive after forgetting the last marking is the vertex carrying the last marking; its
degree in the un-forgotten fibre is `1`, and after forgetting it is `0`. Every other
contracted vertex keeps positive degree after forgetting, by stability of the fibre. -/
theorem eq_lastMarking_of_reindex_logCanonicalDegree_nonpos {K : Type u} [Field K]
    [IsAlgClosed K] {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)} {n : ℕ}
    (G : PrestableMap qK (n + 1)) (hG : G.IsStableFiber) (v : G.curve.dualGraph.Vertex)
    (hv : G.IsContractedVertex v)
    (hle : (G.curve.dualGraph.reindex Fin.castSuccEmb).logCanonicalDegree v ≤ 0) :
    G.curve.dualGraph.marking (Fin.last n) = v ∧
      G.curve.dualGraph.logCanonicalDegree v = 1 ∧
      (G.curve.dualGraph.reindex Fin.castSuccEmb).logCanonicalDegree v = 0 := by
  have hpos : 0 < G.curve.dualGraph.logCanonicalDegree v :=
    (PrestableMap.isStableFiber_iff G).mp hG v hv
  have hmarkrw : (G.curve.dualGraph.reindex Fin.castSuccEmb).marking =
      G.curve.dualGraph.marking ∘ Fin.castSuccEmb := rfl
  have hnum : G.curve.dualGraph.numMarkings v =
      (G.curve.dualGraph.reindex Fin.castSuccEmb).numMarkings v +
        (if G.curve.dualGraph.marking (Fin.last n) = v then 1 else 0) := by
    rw [TauCeti.DualGraph.numMarkings_def, TauCeti.DualGraph.numMarkings_def, hmarkrw,
      Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Function.comp_apply, Fin.castSuccEmb_apply]
    rfl
  have hgenv : ∀ w : G.curve.dualGraph.Vertex,
      (G.curve.dualGraph.reindex Fin.castSuccEmb).genus w = G.curve.dualGraph.genus w :=
    fun _ => rfl
  have hvalv : ∀ w : G.curve.dualGraph.Vertex,
      (G.curve.dualGraph.reindex Fin.castSuccEmb).valence w = G.curve.dualGraph.valence w :=
    fun w => G.curve.dualGraph.valence_reindex (⇑Fin.castSuccEmb) w
  simp only [TauCeti.DualGraph.logCanonicalDegree_def, hgenv, hvalv, hnum] at hle hpos ⊢
  by_cases hmark : G.curve.dualGraph.marking (Fin.last n) = v
  · rw [if_pos hmark] at hpos
    refine ⟨hmark, ?_, ?_⟩
    · rw [if_pos hmark]; omega
    · omega
  · rw [if_neg hmark] at hpos
    exfalso; omega

/-- The log-canonical degree of a vertex of the dual graph of the forgotten fibre equals
that of the corresponding vertex of the reindexed dual graph. -/
theorem logCanonicalDegree_reindex_castSuccEmb_eq {K : Type u} [Field K] [IsAlgClosed K]
    {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)} {n : ℕ} (G : PrestableMap qK (n + 1)) :
    ∀ vR : (G.reindex Fin.castSuccEmb).curve.dualGraph.Vertex,
      (G.reindex Fin.castSuccEmb).curve.dualGraph.logCanonicalDegree vR =
        (G.curve.dualGraph.reindex Fin.castSuccEmb).logCanonicalDegree
          (cast (congrArg (fun Γ : TauCeti.DualGraph (Fin n) => Γ.Vertex)
            (PointedPrestableFamily.dualGraph_reindex G.curve Fin.castSuccEmb)) vR) := by
  intro vR
  exact (PointedPrestableFamily.dualGraph_reindex G.curve Fin.castSuccEmb).symm.rec
    (motive := fun Γ h => ∀ w : Γ.Vertex, Γ.logCanonicalDegree w =
      (G.curve.dualGraph.reindex Fin.castSuccEmb).logCanonicalDegree
        (cast (congrArg (fun Γ' : TauCeti.DualGraph (Fin n) => Γ'.Vertex) h).symm w))
    (fun w => rfl) vR

/-- The target of a forgotten-mark fibre contraction of a genus-zero prestable map has genus
zero: on each geometric fibre the contraction is an isomorphism or contracts one component with
three special points to a point, so it does not change the arithmetic genus. -/
theorem genusZero_target_of_stableMapFamilyContraction_reindex {S V : Scheme.{u}}
    {q : V ⟶ S} {n m : ℕ} {F : PrestableMap q n} {G : PrestableMap q m} {x : Fin n}
    {ρ : F.curve.total ⟶ G.curve.total} {hρ : ρ ≫ G.curve.toBase = F.curve.toBase}
    (hfiber : IsForgottenMarkFiberContraction F G x ρ hρ)
    (hg : GenusZero F.curve.toBase) :
    GenusZero G.curve.toBase := by
  intro K _ _ t
  set X := (F.pullback t).curve.total with hXdef
  set Y := (G.pullback t).curve.total with hYdef
  set r : X ⟶ Y := Limits.pullback.map F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
    (by simpa using hρ.symm) (by simp) with hrdef
  have hcomp : r ≫ (G.pullback t).curve.toBase = (F.pullback t).curve.toBase :=
    (Stacks.CategoryTheory.Limits.pullback.map_snd F.curve.toBase t G.curve.toBase t ρ (𝟙 _) (𝟙 _)
      (by simpa using hρ.symm) (by simp)).trans (Category.comp_id _)
  haveI : IsProper r := by
    haveI : IsProper (r ≫ (G.pullback t).curve.toBase) := by
      rw [hcomp]; infer_instance
    exact IsProper.of_comp r (G.pullback t).curve.toBase
  haveI : IsLocallyNoetherian Y :=
    Stacks.AlgebraicGeometry.CurveEulerBridge.isLocallyNoetherian_of_isProper_over_field K
      (G.pullback t).curve.toBase
  haveI hSemi : Stacks.AlgebraicGeometry.IsSeminormal Y :=
    isSeminormal_of_prestableFamily_field (G.pullback t).curve.toBase
  have hX : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit X.ringCatSheaf) 1) := by
    change Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit (Limits.pullback F.curve.toBase t).ringCatSheaf) 1)
    exact hg.cohomology_fiber K t
  obtain ⟨hcases, -, hthird⟩ := (isForgottenMarkFiberContraction_iff F G x ρ hρ).1 hfiber K t
  rcases hcases with hriso | hexc
  · haveI : IsIso r := hriso
    let v : X ≅ Y := asIso r
    have hzero : ∀ z : CategoryTheory.Sheaf.H.{u}
        ((SheafOfModules.toSheaf Y.ringCatSheaf).obj
          (SheafOfModules.unit Y.ringCatSheaf)) 1, z = 0 := fun z =>
      Stacks.Cohomology.SchemeIso.eq_zero_sheafH_of_iso v 1
        (fun a => Subsingleton.elim a 0) z
    exact ⟨fun a b => by rw [hzero a, hzero b]⟩
  · obtain ⟨E, hE, hmark, hsp⟩ := hexc
    haveI hO : IsIso (SheafOfModules.unitToPushforwardObjUnit r.toRingCatSheafHom) := by
      obtain ⟨p, hp, hpre, hsubimg, hisoU₀⟩ := hthird E hE hmark hsp
      set U : Y.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩ with hUdef
      haveI : IsIso (Limits.pullback.snd r U.ι) := hisoU₀
      haveI hrisoU : IsIso (r ∣_ U) := by
        show IsIso ((pullbackRestrictIsoRestrict r U).inv ≫ Limits.pullback.snd r U.ι)
        infer_instance
      have hinjU : Function.Injective (r ∣_ U) := by
        intro u v huv
        have hinv : ∀ w : (r ⁻¹ᵁ U).toScheme,
            (CategoryTheory.inv (r ∣_ U)) ((r ∣_ U) w) = w := by
          intro w
          rw [← Scheme.Hom.comp_apply, CategoryTheory.IsIso.hom_inv_id]
          rfl
        exact (hinv u).symm.trans
          ((congrArg (⇑(CategoryTheory.inv (r ∣_ U))) huv).trans (hinv v))
      have hrsurj : Function.Surjective r :=
        HodgeAtoms.IsForgottenMarkFiberContraction.pullback_surjective F G x ρ hρ hfiber K t
      have hconn : ∀ y : Y, _root_.IsConnected (r ⁻¹' {y}) := by
        intro y
        by_cases hyp : y = p
        · subst hyp
          rw [hpre]
          exact hE.mem_irreducibleComponents.1.isConnected
        · obtain ⟨x₀, hx₀⟩ := hrsurj y
          have hset : r ⁻¹' {y} = {x₀} := by
            ext z
            constructor
            · intro hz
              have hzy : r z = y := hz
              have hzU : r z ∈ U := by
                show r z ∈ ({p}ᶜ : Set Y)
                rw [Set.mem_compl_singleton_iff, hzy]
                exact hyp
              have hxU : r x₀ ∈ U := by
                show r x₀ ∈ ({p}ᶜ : Set Y)
                rw [Set.mem_compl_singleton_iff, hx₀]
                exact hyp
              have heq : (r ∣_ U) ⟨z, hzU⟩ = (r ∣_ U) ⟨x₀, hxU⟩ := by
                apply Subtype.ext
                exact (morphismRestrict_base_coe r U ⟨z, hzU⟩).trans
                  ((hzy.trans hx₀.symm).trans
                    (morphismRestrict_base_coe r U ⟨x₀, hxU⟩).symm)
              have := hinjU heq
              exact Set.mem_singleton_iff.mpr (congrArg Subtype.val this)
            · intro hz
              rw [Set.mem_singleton_iff] at hz
              subst hz
              simpa using hx₀
          rw [hset]
          exact isIrreducible_singleton.isConnected
      haveI : IsFinite r.fromNormalization := inferInstance
      haveI : LocallyQuasiFinite r.fromNormalization := inferInstance
      let qOf : Y → r.normalization := fun y =>
        Classical.choose (r.exists_preimage_fromNormalization_eq_singleton (hconn y))
      have hqOf : ∀ y : Y, r.fromNormalization ⁻¹' {y} = {qOf y} := fun y =>
        Classical.choose_spec (r.exists_preimage_fromNormalization_eq_singleton (hconn y))
      have hinjN : Function.Injective r.fromNormalization := by
        intro a b hab
        have ha : a ∈ r.fromNormalization ⁻¹' {r.fromNormalization b} := by
          simp [hab]
        have hb : b ∈ r.fromNormalization ⁻¹' {r.fromNormalization b} := by simp
        rw [hqOf] at ha hb
        exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
      have hsurjN : Function.Surjective r.fromNormalization := by
        intro y
        refine ⟨qOf y, ?_⟩
        have hmem : qOf y ∈ r.fromNormalization ⁻¹' {y} := by
          rw [hqOf y]; rfl
        simpa using hmem
      have hres : ∀ q₀ : r.normalization,
          IsIso (r.fromNormalization.residueFieldMap q₀) := by
        intro q₀
        by_cases hyc : IsClosed ({r.fromNormalization q₀} : Set Y)
        · have hqclosed : IsClosed ({q₀} : Set r.normalization) := by
            have hmem : q₀ ∈ r.fromNormalization ⁻¹' {r.fromNormalization q₀} := by simp
            have hqeq : q₀ = qOf (r.fromNormalization q₀) := by
              rw [hqOf] at hmem
              exact Set.mem_singleton_iff.mp hmem
            have hpre_eq : r.fromNormalization ⁻¹' {r.fromNormalization q₀} = {q₀} := by
              calc r.fromNormalization ⁻¹' {r.fromNormalization q₀}
                  = {qOf (r.fromNormalization q₀)} := hqOf _
                _ = {q₀} := by rw [← hqeq]
            rw [← hpre_eq]
            exact hyc.preimage r.fromNormalization.continuous
          haveI : LocallyOfFiniteType (r.fromNormalization ≫ (G.pullback t).curve.toBase) := by
            infer_instance
          exact Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isClosed
            (f := r.fromNormalization) (q := (G.pullback t).curve.toBase) q₀ hqclosed
        · have hyU : r.fromNormalization q₀ ∈ U := by
            show r.fromNormalization q₀ ∈ ({p}ᶜ : Set Y)
            rw [Set.mem_compl_singleton_iff]
            intro hyp
            apply hyc
            rw [hyp]
            exact hp
          obtain ⟨x₀, hx₀⟩ := (Stacks.SteinFactorization.surjective_toNormalization r).surj q₀
          have hrx : r x₀ = r.fromNormalization q₀ := by
            have hpt' : (r.toNormalization ≫ r.fromNormalization) x₀ = r x₀ :=
              congrArg (fun g : X ⟶ Y => g x₀)
                (AlgebraicGeometry.Scheme.Hom.toNormalization_fromNormalization r)
            rw [Scheme.Hom.comp_apply, hx₀] at hpt'
            exact hpt'.symm
          have hyUx : r x₀ ∈ U := by rw [hrx]; exact hyU
          have hiso_rx : IsIso (r.residueFieldMap x₀) :=
            Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_mem_isIso_morphismRestrict
              r U x₀ hyUx
          have hcomp_iso : IsIso ((r.toNormalization ≫ r.fromNormalization).residueFieldMap x₀) := by
            rw [AlgebraicGeometry.Scheme.Hom.toNormalization_fromNormalization r]
            exact hiso_rx
          have hcancel := Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isIso_comp
            r.toNormalization r.fromNormalization x₀ hcomp_iso
          rwa [hx₀] at hcancel
      have hinjRes := AlgebraicGeometry.UniversallyInjective.of_injective_of_isIso_residueFieldMap
        r.fromNormalization hinjN hres
      have hUH : Stacks.AlgebraicGeometry.UniversalHomeomorphism r.fromNormalization := by
        rw [Stacks.AlgebraicGeometry.universalHomeomorphism_iff_integral_universallyInjective_surjective]
        refine ⟨?_, hinjRes, ⟨hsurjN⟩⟩
        infer_instance
      haveI hredX : AlgebraicGeometry.IsReduced X :=
        TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne.isReduced
          (inferInstance : PrestableFamily (F.pullback t).curve.toBase).atWorstNodalOfRelativeDimensionOne
      have hredN : AlgebraicGeometry.IsReduced r.normalization := inferInstance
      haveI hfromIso : IsIso r.fromNormalization :=
        Stacks.AlgebraicGeometry.isIso_of_isSeminormal_target_of_universalHomeomorphism
          r.fromNormalization hredN hSemi hUH hres
      haveI hc : IsIso r.c := by
        have hcomp_c : IsIso (r.toNormalization ≫ r.fromNormalization).c :=
          Stacks.AlgebraicGeometry.ProperFlatStructureSheafSplitting.isIso_c_comp_isIso
            r.toNormalization r.fromNormalization
            (Stacks.SteinFactorization.isIso_c_toNormalization_of_isProper r)
        rwa [AlgebraicGeometry.Scheme.Hom.toNormalization_fromNormalization r] at hcomp_c
      exact Stacks.AlgebraicGeometry.isIso_unitToPushforwardObjUnit_of_isIso_c r hc
    have hR1' : IsZero (Stacks.AlgebraicGeometry.TopDegreeBaseChange.firstDirectImageStructureSheaf r) := by
      have h := isZero_firstDirectImage_pullback_of_isForgottenMarkFiberContraction hfiber hg K t
      exact h
    have hR1 : IsZero (((Scheme.Modules.pushforward r).rightDerived 1).obj
        (SheafOfModules.unit X.ringCatSheaf)) :=
      (Stacks.Models.SpecialFibreIso.isZero_firstDirectImageStructureSheaf_iff r).mp hR1'
    haveI : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (F.pullback t).curve.toBase := by
      have hnd := PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := (F.pullback t).curve.toBase)
      haveI : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (F.pullback t).curve.toBase := hnd.syntomic
      infer_instance
    have hdimr : ∀ y : Y, topologicalKrullDim (r.fiber y) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
      intro y
      have hle : topologicalKrullDim
          ((F.pullback t).curve.toBase ⁻¹'
            ({(G.pullback t).curve.toBase y} : Set (Spec (.of K)))) ≤
          ((1 : ℕ) : WithBot ℕ∞) :=
        TauCeti.AlgebraicGeometry.RelativeDimensionLE.topologicalKrullDim_preimage_le _ _
      have hsub : r ⁻¹' ({y} : Set Y) ⊆
          (F.pullback t).curve.toBase ⁻¹'
            ({(G.pullback t).curve.toBase y} : Set (Spec (.of K))) := by
        intro a ha
        have hay : r a = y := ha
        show (F.pullback t).curve.toBase a ∈
          ({(G.pullback t).curve.toBase y} : Set (Spec (.of K)))
        rw [Set.mem_singleton_iff]
        have h := congrArg (fun g : X ⟶ Spec (.of K) => g a) hcomp
        simp only [Scheme.Hom.comp_apply] at h
        rw [← h, hay]
      rw [(r.fiberHomeo y).isHomeomorph.topologicalKrullDim_eq]
      exact (Stacks.topologicalKrullDim_le_of_subset hsub).trans hle
    have hR : ∀ m : ℕ, 0 < m → IsZero (((Scheme.Modules.pushforward r).rightDerived m).obj
        (SheafOfModules.unit X.ringCatSheaf)) := by
      intro m hm
      by_cases hm1 : m = 1
      · subst m
        exact hR1
      · have hm2 : 1 < m := by omega
        exact Stacks.Models.SpecialFibreIso.isZero_rightDerived_unit_of_fiber_dim_le_one
          r hdimr m hm2
    exact subsingleton_cohomology_one_of_isIso_unitToPushforwardObjUnit r hO hR hX
