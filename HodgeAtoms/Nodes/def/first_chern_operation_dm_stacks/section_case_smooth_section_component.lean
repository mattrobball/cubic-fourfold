module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Sober
public import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Scheme
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.SurjectiveComponents
public import StacksFrontier.AlgebraicGeometry.NormalizationBirational.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericPoint
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Normalization
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.FlatPoint
public import StacksFrontier.AlgebraicGeometry.Flatness.RelativelyPure.ImpurityAscent
public import StacksFrontier.AlgebraicGeometry.Flatness.PureModules.PurityLimitStageBaseChange
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.ResidueFieldMap
public import StacksFrontier.AlgebraicGeometry.FibreStalk.RationalPointClosedFibre
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.Henselization
public import StacksFrontier.AlgebraicGeometry.Morphisms.SingularLocus.IrreducibleComponents
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.QuasiFiniteFibreStalk
public import StacksFrontier.AlgebraicGeometry.Curves.Models.ReducedFibreGenusEquality
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.UnibranchLocallyIrreducible
public import StacksFrontier.AlgebraicGeometry.Curves.Models.ContractExceptionalComponentFibre
public import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Embedded
public import StacksFrontier.RingTheory.ApproximationProperty.RegularLocalSupport
public import StacksFrontier.RingTheory.NormalCrossingsChart.NagataNormalShrink
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.Restrict

public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Topology AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- For a smooth morphism `q : P → W` over an integral locally finite type scheme `W` over a
field, and a section `s` of `q`, the inverse image over the section has exactly one irreducible
component meeting `s(W)`; that component contains `s(η)`, and `q` is integral near `s(W)`. -/
theorem scheme_smooth_section_component
    {K : Type u} [Field K]
    {P W : Scheme.{u}} (pW : W ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pW]
    [IsIntegral W]
    (q : P ⟶ W) [Smooth q]
    (s : W ⟶ P) (hs : s ≫ q = 𝟙 W) :
    ∃ V0 : Set P, V0 ∈ irreducibleComponents P ∧
      s (genericPoint W) ∈ V0 ∧
      (∀ Z ∈ irreducibleComponents P, (∃ w : W, s w ∈ Z) → Z = V0) ∧
      (∀ w : W, ∃ U : P.Opens, s w ∈ U ∧ IsIntegral U.toScheme) := by
  classical
  let hfin : ∀ U : W.Opens, IsCompact (U : Set W) → (irreducibleComponents U).Finite :=
    Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_locallyOfFiniteType K pW
  let W' := Stacks.AlgebraicGeometry.Scheme.normalizationScheme W hfin
  let ν : W' ⟶ W := Stacks.AlgebraicGeometry.Scheme.normalization W hfin
  haveI : IsIntegral W' := Stacks.AlgebraicGeometry.Scheme.isIntegral_normalizationScheme W hfin
  haveI : Stacks.AlgebraicGeometry.IsNormal W' :=
    Stacks.AlgebraicGeometry.Scheme.isNormal_normalizationScheme_of_isReduced W hfin
  have hν_bir : Stacks.AlgebraicGeometry.IsBirational ν :=
    Stacks.AlgebraicGeometry.Scheme.isBirational_normalization W hfin
  have hν_surj : Surjective ν :=
    (Stacks.AlgebraicGeometry.Scheme.isIntegralHom_surjective_bijOn_irreducibleComponents_normalization
      W hfin).2.1
  have hν_fin : IsFinite ν := Stacks.AlgebraicGeometry.isFinite_normalizationOverField K pW
  haveI : IsProper ν := (AlgebraicGeometry.IsFinite.iff_isProper_and_isAffineHom (f := ν)).mp hν_fin |>.1
  haveI : AlgebraicGeometry.UniversallyClosed ν := inferInstance
  let P' := pullback q ν
  let π : P' ⟶ P := pullback.fst q ν
  let q' : P' ⟶ W' := pullback.snd q ν
  haveI : Smooth q' := by
    exact MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback q ν)
      (inferInstance : Smooth q)
  haveI : AlgebraicGeometry.UniversallyClosed π := inferInstance
  have hP'norm : Stacks.AlgebraicGeometry.IsNormal P' :=
    Stacks.AlgebraicGeometry.isNormal_of_smooth q'
  let s' : W' ⟶ P' :=
    pullback.lift (ν ≫ s) (𝟙 W') (by simp [Category.assoc, hs])
  have hs'_fst : s' ≫ π = ν ≫ s := pullback.lift_fst _ _ _
  have hs'_snd : s' ≫ q' = 𝟙 W' := pullback.lift_snd _ _ _
  have hrange_irred : IsIrreducible (Set.range s') := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ W').image s' s'.continuous.continuousOn
  obtain ⟨V', hV'comp, hV'range⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (Set.range s') hrange_irred
  let η : W := genericPoint W
  have hmain : ∀ Z ∈ irreducibleComponents P, (∃ w : W, s w ∈ Z) → s η ∈ Z := by
    intro Z hZ hmeet
    obtain ⟨w, hxZ⟩ := hmeet
    let ζ := hZ.1.genericPoint
    have hZclosed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
    have hζgen : IsGenericPoint ζ Z := hZ.1.isGenericPoint_genericPoint hZclosed
    have hζZ : ζ ∈ Z := by
      rw [← hζgen.def]
      exact subset_closure rfl
    have hqζ : q ζ = η := by
      have hflat_at : Stacks.AlgebraicGeometry.IsFlatAt
          (LocallyRingedSpace.Hom.toShHom (Scheme.Hom.toLRSHom q)) ζ :=
        (Stacks.AlgebraicGeometry.flat_iff_forall_isFlatAt q).mp inferInstance ζ
      have hgenY : η ⤳ q ζ := genericPoint_specializes (q ζ)
      obtain ⟨ζ0, hζ0ζ, hqζ0⟩ :=
        Stacks.AlgebraicGeometry.exists_specializes_of_isFlatAt q ζ hflat_at hgenY
      have hζ0Z : ζ0 ∈ Z := by
        obtain ⟨Z0, hZ0, hζ0Z0⟩ :=
          exists_mem_irreducibleComponents_subset_of_isIrreducible ({ζ0} : Set P)
            isIrreducible_singleton
        have hζinZ0 : ζ ∈ Z0 := by
          have hmemclos : ζ ∈ closure ({ζ0} : Set P) :=
            specializes_iff_mem_closure.mp hζ0ζ
          exact (closure_minimal hζ0Z0
            (isClosed_of_mem_irreducibleComponents Z0 hZ0)) hmemclos
        have hZsub : Z ⊆ Z0 := by
          rw [← hζgen.def]
          exact closure_minimal (Set.singleton_subset_iff.mpr hζinZ0)
            (isClosed_of_mem_irreducibleComponents Z0 hZ0)
        have hZ0eq : Z0 = Z := Set.Subset.antisymm (hZ.2 hZ0.1 hZsub) hZsub
        have hζ0inZ0 : ζ0 ∈ Z0 := hζ0Z0 rfl
        rwa [hZ0eq] at hζ0inZ0
      have hζ0eq : ζ0 = ζ :=
        Stacks.Topology.eq_of_specializes_isGenericPoint hZ hζgen hζ0ζ
      rw [← hζ0eq, hqζ0]
    have hη'gen : (genericPoint W') ∈ genericPoints W' := by
      rw [genericPoints_eq_singleton]
      exact Set.mem_singleton _
    have hνη' : ν (genericPoint W') = η :=
      Stacks.AlgebraicGeometry.IsBirational.genericPoint_eq ν hν_bir
    have hνres : IsIso (ν.residueFieldMap (genericPoint W')) := by
      have hst : IsIso (ν.stalkMap (genericPoint W')) :=
        hν_bir.isIso_stalkMap (genericPoint W') hη'gen
      exact @Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isIso_stalkMap W' W ν
        (genericPoint W') hst
    have ht : q ζ = ν (genericPoint W') := hqζ.trans hνη'.symm
    obtain ⟨ζ', hζ'π, hζ'q, _⟩ :=
      Stacks.AlgebraicGeometry.exists_point_pullback_isIso_residueFieldMap ν q
        (genericPoint W') ζ ht hνres
    obtain ⟨Z', hZ'comp, hZ'range⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible ({ζ'} : Set P')
        isIrreducible_singleton
    have hζ'Z' : ζ' ∈ Z' := hZ'range rfl
    have hπclosed : IsClosedMap π.base := Scheme.Hom.isClosedMap π
    have himage_closed : IsClosed (π.base '' Z') :=
      hπclosed Z' (isClosed_of_mem_irreducibleComponents Z' hZ'comp)
    have himage_irred : IsIrreducible (π.base '' Z') :=
      hZ'comp.1.image π.base π.continuous.continuousOn
    have hζ_in_image : ζ ∈ π.base '' Z' := ⟨ζ', hζ'Z', hζ'π⟩
    have hZsub_image : Z ⊆ π.base '' Z' := by
      rw [← hζgen.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hζ_in_image) himage_closed
    have hZ_eq_image : π.base '' Z' = Z :=
      Set.Subset.antisymm (hZ.2 himage_irred hZsub_image) hZsub_image
    have hprod_cond : ∀ y : P', q (π y) = ν (q' y) := by
      intro y
      have h := congrArg (fun f : P' ⟶ W => f.base y) (pullback.condition (f := q) (g := ν))
      simpa [AlgebraicGeometry.Scheme.Hom.comp_apply] using h
    obtain ⟨y, hyZ', hyπ⟩ := by
      have hx_img : s w ∈ π.base '' Z' := by rwa [hZ_eq_image]
      exact hx_img
    let w' : W' := q' y
    have hνw' : ν w' = w := by
      have hqπ : q (π y) = w := by
        rw [hyπ]
        change (s ≫ q) w = w
        rw [hs]
        rfl
      have hpc := hprod_cond y
      rw [hqπ] at hpc
      exact hpc.symm
    have hπ_sw' : π (s' w') = s w := by
      have h := congrArg (fun f : W' ⟶ P => f.base w') hs'_fst
      rw [AlgebraicGeometry.Scheme.Hom.comp_apply,
        AlgebraicGeometry.Scheme.Hom.comp_apply] at h
      rw [h, hνw']
    have hq'_sw' : q' (s' w') = w' := by
      have h := congrArg (fun f : W' ⟶ W' => f.base w') hs'_snd
      rw [AlgebraicGeometry.Scheme.Hom.comp_apply] at h
      exact h
    have hresq : IsIso (q.residueFieldMap (s w)) := by
      have hcomp_iso : IsIso ((s ≫ q).residueFieldMap w) := by
        rw [hs, Scheme.residueFieldMap_id]
        exact CategoryTheory.IsIso.id _
      exact Stacks.AlgebraicGeometry.residueFieldMap_isIso_of_comp s q w hcomp_iso
    let e := pullbackSymmetry q ν
    have hfst_e : ∀ z : P', pullback.fst ν q (e.hom z) = q' z := by
      intro z
      change ((e.hom ≫ pullback.fst ν q) z) = q' z
      rw [CategoryTheory.Limits.pullbackSymmetry_hom_comp_fst]
    have hsnd_e : ∀ z : P', pullback.snd ν q (e.hom z) = π z := by
      intro z
      change ((e.hom ≫ pullback.snd ν q) z) = π z
      rw [CategoryTheory.Limits.pullbackSymmetry_hom_comp_snd]
    have heeq : e.hom y = e.hom (s' w') := by
      refine Stacks.AlgebraicGeometry.pullback_point_ext_of_isIso_residueFieldMap ν q
        (e.hom y) (e.hom (s' w')) ?_ ?_ ?_
      · rw [hfst_e, hfst_e, hq'_sw']
      · rw [hsnd_e, hsnd_e, hyπ, hπ_sw']
      · rw [hsnd_e, hπ_sw']
        exact hresq
    have hy_eq : y = s' w' := by
      have hinv : ∀ z : P', e.inv.base (e.hom.base z) = z := by
        intro z
        change ((e.hom ≫ e.inv) z) = z
        rw [e.hom_inv_id]
        rfl
      calc y = e.inv.base (e.hom.base y) := (hinv y).symm
        _ = e.inv.base (e.hom.base (s' w')) := by rw [heeq]
        _ = s' w' := hinv (s' w')
    have hyV' : y ∈ V' := by
      rw [hy_eq]
      exact hV'range ⟨w', rfl⟩
    haveI : IsDomain (P'.presheaf.stalk y) := hP'norm.stalk_isDomain y
    have hZ'V' : Z' = V' := by
      have := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk y
        (Z₁ := ⟨Z', hZ'comp⟩) (Z₂ := ⟨V', hV'comp⟩) hyZ' hyV'
      exact congrArg Subtype.val this
    have hZV' : Z = π.base '' V' := by
      rw [← hZ_eq_image, ← hZ'V']
    have hsηV' : s η ∈ π.base '' V' := by
      refine ⟨s' (genericPoint W'), hV'range ⟨genericPoint W', rfl⟩, ?_⟩
      have h := congrArg (fun f : W' ⟶ P => f.base (genericPoint W')) hs'_fst
      rw [AlgebraicGeometry.Scheme.Hom.comp_apply,
        AlgebraicGeometry.Scheme.Hom.comp_apply] at h
      rw [h, hνη']
    rw [hZV']
    exact hsηV'
  have hdomain : IsDomain (P.presheaf.stalk (s η)) := by
    have hqs : q (s η) = η := by
      change (s ≫ q) η = η
      rw [hs]
      rfl
    let yq : W := q (s η)
    let z : q.fiber yq := q.asFiber (s η)
    have hz : q.fiberι yq z = s η := Scheme.Hom.fiberι_asFiber q (s η)
    have hreg : IsRegularLocalRing ((q.fiber yq).presheaf.stalk z) :=
      Stacks.AlgebraicGeometry.isRegularLocalRing_fiberStalk_of_smooth q (s η)
    haveI hdomfib : IsDomain ((q.fiber yq).presheaf.stalk z) :=
      Stacks.ApproximationProperty.isDomain_of_isRegularLocalRing
    obtain ⟨E, _hE⟩ := Stacks.AlgebraicGeometry.exists_ringEquiv_quotient_stalk_fiberι q yq z
    have hfieldW : IsField (W.presheaf.stalk η) := by
      refine AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents W η ?_
      rw [genericPoint_closure, irreducibleComponents_eq_singleton]
      exact Set.mem_singleton _
    have hmaxbot : IsLocalRing.maximalIdeal (W.presheaf.stalk η) = ⊥ :=
      (IsLocalRing.isField_iff_maximalIdeal_eq).mp hfieldW
    rw [← hz]
    let R := P.presheaf.stalk ((q.fiberι yq) z)
    let I : Ideal R := Ideal.map (q.stalkMap ((q.fiberι yq) z)).hom
      (IsLocalRing.maximalIdeal (W.presheaf.stalk (q ((q.fiberι yq) z))))
    have hmaxAt : IsLocalRing.maximalIdeal
        (W.presheaf.stalk (q ((q.fiberι yq) z))) = ⊥ := by
      have hqpt : q ((q.fiberι yq) z) = η := by rw [hz]; exact hqs
      rw [hqpt]
      exact hmaxbot
    have hI : I = ⊥ := by
      dsimp [I]
      rw [hmaxAt, Ideal.map_bot]
    have hdomQuot : IsDomain (R ⧸ I) := by
      exact Stacks.NagataNormalShrink.isDomain_of_ringEquiv E
    have hdomQuot' : IsDomain (R ⧸ (⊥ : Ideal R)) := by
      rwa [hI] at hdomQuot
    change IsDomain R
    exact Stacks.NagataNormalShrink.isDomain_of_ringEquiv (RingEquiv.quotientBot R).symm
  have huniq_comp : ∀ Z1 ∈ irreducibleComponents P, (∃ w1, s w1 ∈ Z1) →
      ∀ Z2 ∈ irreducibleComponents P, (∃ w2, s w2 ∈ Z2) → Z1 = Z2 := by
    intro Z1 hZ1 h1 Z2 hZ2 h2
    have hmem1 : s η ∈ Z1 := hmain Z1 hZ1 h1
    have hmem2 : s η ∈ Z2 := hmain Z2 hZ2 h2
    have := Stacks.AlgebraicGeometry.eq_of_mem_irreducibleComponents_of_isDomain_stalk
      (s η) (Z₁ := ⟨Z1, hZ1⟩) (Z₂ := ⟨Z2, hZ2⟩) hmem1 hmem2
    exact congrArg Subtype.val this
  obtain ⟨V0, hV0comp, hsηV0⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible ({s η} : Set P)
      isIrreducible_singleton
  have hsηV0' : s η ∈ V0 := hsηV0 rfl
  refine ⟨V0, hV0comp, hsηV0', ?_, ?_⟩
  · intro Z hZ hmeet
    exact huniq_comp Z hZ hmeet V0 hV0comp ⟨η, hsηV0'⟩
  · intro w
    have hswV0 : s w ∈ V0 := by
      obtain ⟨Z, hZcomp, hZrange⟩ :=
        exists_mem_irreducibleComponents_subset_of_isIrreducible ({s w} : Set P)
          isIrreducible_singleton
      have hZmem : s w ∈ Z := hZrange rfl
      have hZeq : Z = V0 := huniq_comp Z hZcomp ⟨w, hZmem⟩ V0 hV0comp ⟨η, hsηV0'⟩
      rwa [hZeq] at hZmem
    let i := P.affineOpenCover.idx (s w)
    let U0 : P.Opens := (P.affineOpenCover.f i).opensRange
    have hswU0 : s w ∈ U0 := P.affineOpenCover.covers (s w)
    have hU0aff : IsAffineOpen U0 :=
      AlgebraicGeometry.isAffineOpen_opensRange (P.affineOpenCover.f i)
    have hU0compact : IsCompact (U0 : Set P) := hU0aff.isCompact
    have hU0fin : (irreducibleComponents U0).Finite :=
      Stacks.AlgebraicGeometry.finite_irreducibleComponents_of_smooth q hfin U0 hU0compact
    let y : U0 := ⟨s w, hswU0⟩
    let e := Stacks.AlgebraicGeometry.irreducibleComponentsThrough_equiv_of_isOpenEmbedding
      (TopologicalSpace.Opens.isOpenEmbedding U0) y
    haveI hsubP : Subsingleton
        {Z : irreducibleComponents P //
          (TopologicalSpace.Opens.inclusion' U0) y ∈ (Z : Set P)} := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      have ha : s w ∈ (a.1 : Set P) := by simpa [y] using a.2
      have hb : s w ∈ (b.1 : Set P) := by simpa [y] using b.2
      exact huniq_comp (a.1 : Set P) a.1.2 ⟨w, ha⟩ (b.1 : Set P) b.1.2 ⟨w, hb⟩
    have huniqueU0 : ∀ Z1 Z2 : irreducibleComponents U0,
        y ∈ (Z1 : Set U0) → y ∈ (Z2 : Set U0) → Z1 = Z2 := by
      intro Z1 Z2 h1 h2
      have ha := Subsingleton.elim (e.symm ⟨Z1, h1⟩) (e.symm ⟨Z2, h2⟩)
      have hb := e.symm.injective ha
      exact congrArg Subtype.val hb
    have hexU0 : ∃ Z : irreducibleComponents U0, y ∈ (Z : Set U0) :=
      ⟨⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩,
        mem_irreducibleComponent⟩
    have huniqueUnique : ∃! Z : irreducibleComponents U0, y ∈ (Z : Set U0) := by
      obtain ⟨Z, hZ⟩ := hexU0
      exact ⟨Z, hZ, fun Z' hZ' => huniqueU0 Z' Z hZ' hZ⟩
    obtain ⟨V, hVopen, hyV, hVpre⟩ :=
      Stacks.Topology.exists_isOpen_subset_of_existsUnique_mem_irreducibleComponents
        hU0fin huniqueUnique
    have hUopen : IsOpen (Subtype.val '' V : Set P) :=
      (TopologicalSpace.Opens.isOpenEmbedding U0).isOpenMap V hVopen
    let U : P.Opens := ⟨Subtype.val '' V, hUopen⟩
    have hswU : s w ∈ U := ⟨y, hyV, rfl⟩
    have hUpre : IsPreirreducible (U : Set P) :=
      hVpre.image Subtype.val continuous_subtypeVal.continuousOn
    have hUirred : IsIrreducible (U : Set P) := ⟨⟨s w, hswU⟩, hUpre⟩
    haveI hPred : IsReduced P := AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth q
    haveI : IsReduced U.toScheme := AlgebraicGeometry.isReduced_of_isOpenImmersion U.ι
    haveI : IrreducibleSpace U.toScheme := by
      change IrreducibleSpace (U : Set P)
      exact (isIrreducible_iff_irreducibleSpace).mp hUirred
    exact ⟨U, hswU, AlgebraicGeometry.isIntegral_of_irreducibleSpace_of_isReduced U.toScheme⟩

/-- For a flat morphism `q : P → Y` locally of finite presentation, a section `s` whose image
lies in the smooth locus of `q`, and an integral closed subscheme `i : W → Y`, the scheme-theoretic
inverse image `q⁻¹(W) = P ×_Y W` has exactly one irreducible component meeting the induced section
over `W`; it contains the image of the generic point of `W`, and `q⁻¹(W)` is integral near every
point of the section. -/
theorem scheme_flat_lfp_section_component
    {K : Type u} [Field K]
    {P Y W : Scheme.{u}}
    (pW : W ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType pW] [IsIntegral W]
    (q : P ⟶ Y) [Flat q] [LocallyOfFinitePresentation q]
    (s : Y ⟶ P) (hs : s ≫ q = 𝟙 Y)
    (hsloc : ∀ y : Y, s y ∈ q.smoothLocus)
    (i : W ⟶ Y) [IsClosedImmersion i] :
    let P_W := pullback q i
    let sW : W ⟶ P_W := pullback.lift (i ≫ s) (𝟙 W) (by simp [Category.assoc, hs])
    ∃ V0 : Set P_W, V0 ∈ irreducibleComponents P_W ∧
      sW (genericPoint W) ∈ V0 ∧
      (∀ Z ∈ irreducibleComponents P_W, (∃ w : W, sW w ∈ Z) → Z = V0) ∧
      (∀ w : W, ∃ U : P_W.Opens, sW w ∈ U ∧ IsIntegral U.toScheme) := by
  classical
  let P_W := pullback q i
  let π : P_W ⟶ P := pullback.fst q i
  let qW : P_W ⟶ W := pullback.snd q i
  let sW : W ⟶ P_W := pullback.lift (i ≫ s) (𝟙 W) (by simp [Category.assoc, hs])
  change ∃ V0 : Set P_W, V0 ∈ irreducibleComponents P_W ∧
      sW (genericPoint W) ∈ V0 ∧
      (∀ Z ∈ irreducibleComponents P_W, (∃ w : W, sW w ∈ Z) → Z = V0) ∧
      (∀ w : W, ∃ U : P_W.Opens, sW w ∈ U ∧ IsIntegral U.toScheme)
  have hsW_fst : sW ≫ π = i ≫ s := pullback.lift_fst _ _ _
  have hsW_snd : sW ≫ qW = 𝟙 W := pullback.lift_snd _ _ _
  let U : P.Opens := q.smoothLocus
  let V : P_W.Opens := π ⁻¹ᵁ U
  let qV : V.toScheme ⟶ W := V.ι ≫ qW
  have hqV_smooth : Smooth qV := by
    have hSq := AlgebraicGeometry.Scheme.Hom.isPullback_pullback_fst_preimage q U i
    exact MorphismProperty.of_isPullback (P := @Smooth) hSq
      (inferInstance : Smooth (U.ι ≫ q))
  have hsW_range : Set.range sW ⊆ Set.range V.ι := by
    rintro x ⟨w, rfl⟩
    exact ⟨⟨sW w, by
      change π.base (sW w) ∈ U
      have h := congrArg (fun g : W ⟶ P => g.base w) hsW_fst
      rw [AlgebraicGeometry.Scheme.Hom.comp_apply,
        AlgebraicGeometry.Scheme.Hom.comp_apply] at h
      rw [h]
      exact hsloc (i w)⟩, rfl⟩
  let sV : W ⟶ V.toScheme := IsOpenImmersion.lift V.ι sW hsW_range
  have hsV_fac : sV ≫ V.ι = sW := IsOpenImmersion.lift_fac V.ι sW hsW_range
  have hsV_fac_apply : ∀ w : W, V.ι.base (sV w) = sW w := by
    intro w
    have h := congrArg (fun g : W ⟶ P_W => g.base w) hsV_fac
    rwa [AlgebraicGeometry.Scheme.Hom.comp_apply] at h
  have hsV_section : sV ≫ qV = 𝟙 W := by
    dsimp [qV]
    rw [← Category.assoc, hsV_fac, hsW_snd]
  obtain ⟨V0V, hV0Vcomp, hsηV0V, hV0Vuniq, hV0Vint⟩ :=
    scheme_smooth_section_component pW qV sV hsV_section
  let f : V.toScheme ⟶ P_W := V.ι
  let V0 : Set P_W := closure (f.base '' V0V)
  have hf_open : Topology.IsOpenEmbedding f.base := f.isOpenEmbedding
  have hV0comp : V0 ∈ irreducibleComponents P_W :=
    Stacks.closure_image_mem_irreducibleComponents_of_isOpenEmbedding hf_open hV0Vcomp
  have hsηV0 : sW (genericPoint W) ∈ V0 := by
    apply subset_closure
    exact ⟨sV (genericPoint W), hsηV0V, hsV_fac_apply (genericPoint W)⟩
  have hsWπ : ∀ w : W, π.base (sW w) = s (i w) := by
    intro w
    have h := congrArg (fun g : W ⟶ P => g.base w) hsW_fst
    rwa [AlgebraicGeometry.Scheme.Hom.comp_apply,
      AlgebraicGeometry.Scheme.Hom.comp_apply] at h
  have hsW_memV : ∀ w : W, sW w ∈ V := by
    intro w
    change π.base (sW w) ∈ U
    rw [hsWπ w]
    exact hsloc (i w)
  have huniq : ∀ Z ∈ irreducibleComponents P_W,
      (∃ w : W, sW w ∈ Z) → Z = V0 := by
    intro Z hZ hmeet
    obtain ⟨w, hZw⟩ := hmeet
    have hmeet' : (Z ∩ Set.range f.base).Nonempty := by
      refine ⟨sW w, hZw, ?_⟩
      exact ⟨⟨sW w, hsW_memV w⟩, rfl⟩
    have hpre_mem : f.base ⁻¹' Z ∈ irreducibleComponents V.toScheme :=
      preimage_mem_irreducibleComponents hZ hf_open hmeet'
    have hmem_pre : sV w ∈ f.base ⁻¹' Z := by
      change f.base (sV w) ∈ Z
      rw [hsV_fac_apply w]
      exact hZw
    have hpre_eq : f.base ⁻¹' Z = V0V :=
      hV0Vuniq (f.base ⁻¹' Z) hpre_mem ⟨w, hmem_pre⟩
    have hclosure : closure (f.base '' f.base ⁻¹' Z) = Z :=
      closure_image_preimage_of_isPreirreducible f.base hf_open.isOpenMap Z
        ⟨sV w, hmem_pre⟩ hZ.1.isPreirreducible
        (isClosed_of_mem_irreducibleComponents Z hZ)
    rw [hpre_eq] at hclosure
    exact hclosure.symm
  have hint : ∀ w : W, ∃ U : P_W.Opens, sW w ∈ U ∧ IsIntegral U.toScheme := by
    intro w
    obtain ⟨U', hsVU', hU'int⟩ := hV0Vint w
    let U : P_W.Opens := f ''ᵁ U'
    refine ⟨U, ?_, ?_⟩
    · change sW w ∈ f.base '' (U' : Set V.toScheme)
      exact ⟨sV w, hsVU', hsV_fac_apply w⟩
    · have hpre_image : f ⁻¹ᵁ U = U' :=
        AlgebraicGeometry.Scheme.Hom.preimage_image_eq f U'
      haveI : IsIntegral (f ⁻¹ᵁ U).toScheme := by rwa [hpre_image]
      haveI : IsIso (AlgebraicGeometry.morphismRestrict f U) :=
        AlgebraicGeometry.Scheme.Hom.isIso_morphismRestrict_of_le_opensRange f
          (AlgebraicGeometry.Scheme.Hom.image_le_opensRange f U')
      exact AlgebraicGeometry.IsIntegral.of_isIso (AlgebraicGeometry.morphismRestrict f U)
  exact ⟨V0, hV0comp, hsηV0, huniq, hint⟩

end HodgeAtoms.Stack
