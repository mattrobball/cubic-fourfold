module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Defs
public import Hironaka.Scheme.BlowUpSequence.RestrictDivisors
import Hironaka.Resolution.Algebraic.Hir64.SingleCenterTools
import Hironaka.Scheme.BlowUpSequence.StrictTransformIntegral
import Hironaka.Scheme.BlowUpSequence.Triple
import Hironaka.Scheme.IdealSheaf.Order.Semicontinuity
import Hironaka.Scheme.IdealSheaf.StalkIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain

public section

open AlgebraicGeometry CategoryTheory

/-- Reconstruct a finite smooth-center blow-up chain to the last stage of a principalized
sequence, with its prescribed total composite and centers over the ideal support. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.principalization_domination.principalization_output.principalization_sequence_chain_reconstruction"]
theorem principalization_sequence_chain_reconstruction
    (T : Triple ℂ)
    (V : T.X.left.Opens)
    (_hV : ∀ U : T.X.left.affineOpens, U.1 ≤ V.1 → T.I.ideal U = ⊤)
    (S : Scheme.BlowUpSequence T.X.left) (_hS : T.IsPrincipalizedBy S)
    (_hcenterSupport : ∀ j : Fin S.length, ∀ z : S.stage j.castSucc,
      z ∈ (S.center j).support → S.stageMap j.castSucc z ∈ T.I.support)
    (hprimeIntegral : IsIntegral S.last)
    (hprimeSeparated : Scheme.IsSeparated S.last)
    (hprimeFinite : FiniteType (S.composite ≫ T.X.hom))
    (hprimeSmooth : Smooth (S.composite ≫ T.X.hom)) :
    ∃ hXintegral : IsIntegral T.X.left,
      ∃ c : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
            T.X.left S.last T.X.hom (S.composite ≫ T.X.hom)
            hXintegral
            (by
              have : IsSeparated T.X.hom := T.X.prop.2
              have : Scheme.IsSeparated (Spec (CommRingCat.of ℂ)) := inferInstance
              have : IsSeparated (Limits.terminal.from (Spec (CommRingCat.of ℂ))) :=
                Scheme.IsSeparated.isSeparated_terminal_from
              have : IsSeparated (T.X.hom ≫ Limits.terminal.from (Spec (CommRingCat.of ℂ))) :=
                inferInstance
              have heq : T.X.hom ≫ Limits.terminal.from (Spec (CommRingCat.of ℂ)) = Limits.terminal.from T.X.left :=
                Limits.terminal.comp_from T.X.hom
              constructor
              rwa [← heq])
            T.X.prop.1
            (by
              rcases T.smoothOfRelativeDimension with ⟨n, hn⟩
              exact @SmoothOfRelativeDimension.smooth n T.X.left (Spec (CommRingCat.of ℂ))
                (T.X.left ↘ Spec (CommRingCat.of ℂ)) hn)
            hprimeIntegral hprimeSeparated hprimeFinite hprimeSmooth S.composite rfl V,
        ∀ j : Fin c.length,
          Disjoint (Set.range (c.center j).subschemeι.base)
            (Set.preimage (c.composite (Fin.castSucc j)).base
              ((T.I.support : Set T.X.left)ᶜ)) := by
  classical
  obtain ⟨d, hd⟩ := T.smoothOfRelativeDimension
  have hSmooth : Smooth T.X.hom :=
    @SmoothOfRelativeDimension.smooth d _ _ _ hd
  have hFinite : FiniteType T.X.hom := T.X.prop.1
  have hSep : IsSeparated T.X.hom := T.X.prop.2
  have hRed : IsReduced T.X.left :=
    @AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth T.X.left
      (Spec (CommRingCat.of ℂ)) T.X.hom hSmooth
      (inferInstanceAs (IsReduced (Spec (CommRingCat.of ℂ))))
  have hNoeth : IsLocallyNoetherian T.X.left := T.X.hom.isLocallyNoetherian_of_field
  -- A nonzero section of the ideal on any nonempty affine open cuts out
  -- a nonempty basic open away from its support, since the ambient is reduced.
  have denseOff : Dense ((T.I.support : Set T.X.left)ᶜ) := by
    refine dense_iff_inter_open.mpr ?_
    rintro W hW ⟨x, hx⟩
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAW⟩ :=
      T.X.left.isBasis_affineOpens.exists_subset_of_mem_open hx hW
    let U : T.X.left.affineOpens := ⟨A, hA⟩
    have hn : T.I.ideal U ≠ ⊥ := by
      intro hz
      apply T.isNonzeroEverywhere x
      rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ T.I U hxA, hz, Ideal.map_bot]
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    obtain ⟨y, hy⟩ := (T.X.left.basicOpen f).ne_bot_iff_nonempty.mp
      (fun h => hf0 ((basicOpen_eq_bot_iff f).mp h))
    have hyU : y ∈ U.1 := T.X.left.basicOpen_le f hy
    refine ⟨y, hAW hyU, fun hys => ?_⟩
    have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := T.I) hyU).mp hys
    exact (T.X.left.mem_zeroLocus_iff _ _).mp hz f hf hy
  have liftOff := Hironaka.Resolution.exists_stage_point_over_of_forall_center_mem
    S (T.I.support : Set T.X.left) _hcenterSupport
  have denseRange : DenseRange (S.composite : S.last → T.X.left) := by
    refine denseOff.mono ?_
    intro x hx
    exact liftOff x hx (Fin.last S.length)
  have irred : IrreducibleSpace T.X.left := by
    have hi := (IrreducibleSpace.isIrreducible_univ S.last).image S.composite
      S.composite.continuous.continuousOn
    rw [Set.image_univ] at hi
    have hi2 := hi.closure
    rw [denseRange.closure_range] at hi2
    exact (irreducibleSpace_def _).mpr hi2
  have baseIntegral : IsIntegral T.X.left := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨x, hx⟩ := denseOff.nonempty
  have properCenter (j : Fin S.length) : (S.center j).support ≠ ⊤ := by
    obtain ⟨z, hz⟩ := liftOff x hx j.castSucc
    intro h
    have hzC : z ∈ (S.center j).support := by rw [h]; trivial
    exact hx (hz ▸ _hcenterSupport j z hzC)
  have integralStage (i : Fin (S.length + 1)) : IsIntegral (S.stage i) := by
    have hbot : IsIntegral (⊥ : T.X.left.IdealSheafData).subscheme := by
      have : IsIso (⊥ : T.X.left.IdealSheafData).subschemeι :=
        (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
      exact IsIntegral.of_isIso (inv (⊥ : T.X.left.IdealSheafData).subschemeι)
    have hi : IsIntegral (S.strictTransformSeq ⊥ i).subscheme :=
      isIntegral_strictTransformSeq S ⊥ i fun j _ hle => by
        rw [Hironaka.Resolution.strictTransformSeq_bot, le_bot_iff] at hle
        exact properCenter j (by rw [hle, Scheme.IdealSheafData.support_bot])
    rw [Hironaka.Resolution.strictTransformSeq_bot] at hi
    have hiso : IsIso (⊥ : (S.stage i).IdealSheafData).subschemeι :=
      (Scheme.isIso_subschemeι_iff_eq_bot _).mpr rfl
    exact @IsIntegral.of_isIso _ _ hi (⊥ : (S.stage i).IdealSheafData).subschemeι hiso
  have hseq : S.IsSmooth T.X.hom := fun j => (_hS.hasSmoothSncCenters j).1
  have stageProper (i : Fin (S.length + 1)) : IsProper (S.stageMap i) :=
    isProper_stageMap S i
  have sepStage (i : Fin (S.length + 1)) : Scheme.IsSeparated (S.stage i) := by
    have : IsProper (S.stageMap i) := stageProper i
    have : IsSeparated (Limits.terminal.from (Spec (CommRingCat.of ℂ))) :=
      Scheme.IsSeparated.isSeparated_terminal_from
    constructor
    rw [show Limits.terminal.from (S.stage i) =
      (S.stageMap i ≫ T.X.hom) ≫ Limits.terminal.from (Spec (CommRingCat.of ℂ))
      from Limits.terminal.hom_ext _ _]
    have : IsSeparated (Limits.terminal.from (Spec (CommRingCat.of ℂ))) :=
      Scheme.IsSeparated.isSeparated_terminal_from
    infer_instance
  have finiteStage (i : Fin (S.length + 1)) : FiniteType (S.stageMap i ≫ T.X.hom) := by
    have : IsProper (S.stageMap i) := stageProper i
    exact {}
  have avoids (j : Fin S.length) (W : Set T.X.left)
      (hW : W ⊆ (T.I.support : Set T.X.left)ᶜ) :
      Disjoint (Set.range (S.center j).subschemeι.base)
        (Set.preimage (S.stageMap j.castSucc).base W) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hw
    change z ∈ Set.range (S.center j).subschemeι at hz
    rw [(S.center j).range_subschemeι] at hz
    exact hW hw (_hcenterSupport j z hz)
  have markedOff : (V : Set T.X.left) ⊆ (T.I.support : Set T.X.left)ᶜ := by
    intro y hy hys
    obtain ⟨_, ⟨A, hA, rfl⟩, hyA, hAV⟩ :=
      T.X.left.isBasis_affineOpens.exists_subset_of_mem_open hy V.isOpen
    let U : T.X.left.affineOpens := ⟨A, hA⟩
    have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := T.I) (U := U) hyA).mp hys
    have hunit : (1 : Γ(T.X.left, U.1)) ∈ T.I.ideal U := by rw [_hV U hAV]; trivial
    exact (T.X.left.mem_zeroLocus_iff _ _).mp hz 1 hunit (by simpa using hyA)
  have stepIso {X : Scheme.{0}} (P : Scheme.BlowUpSequence X) (i : Fin P.length) :
      ∃ e : P.stage i.succ ≅ (P.center i).blowUp, e.hom ≫ (P.center i).blowUpπ = P.step i := by
    induction P with
    | nil _ => exact i.elim0
    | cons X D rest ih =>
      obtain ⟨_ | j, h⟩ := i
      · exact ⟨eqToIso (AlgebraicGeometry.stage_zero rest),
          (AlgebraicGeometry.step_cons_zero D rest).symm⟩
      · exact ih ⟨j, Nat.lt_of_succ_lt_succ h⟩
  have startMap {X : Scheme.{0}} (P : Scheme.BlowUpSequence X) (s : X ⟶ Spec (CommRingCat.of ℂ)) :
      (AlgebraicGeometry.stage_zero P) ▸ (P.stageMap 0 ≫ s) = s := by
    cases P <;> exact Category.id_comp _
  have startComposite {X : Scheme.{0}} (P : Scheme.BlowUpSequence X) :
      P.stageMap 0 = (AlgebraicGeometry.stage_zero P).symm ▸ (𝟙 X) := by
    cases P <;> rfl
  refine ⟨baseIntegral, {
    length := S.length
    vertex := S.stage
    structureMap := fun i => S.stageMap i ≫ T.X.hom
    vertex_integral := integralStage
    vertex_separated := sepStage
    vertex_finite_type := finiteStage
    vertex_smooth := IsSmooth.smooth_stageMap' hseq
    start := AlgebraicGeometry.stage_zero S
    finish := rfl
    start_structure := startMap S T.X.hom
    finish_structure := rfl
    step := S.step
    step_over := fun j => by rw [AlgebraicGeometry.stageMap_succ, Category.assoc]
    center := S.center
    center_nonzero := fun j h => properCenter j (by rw [h]; exact Scheme.IdealSheafData.support_bot)
    center_closed_immersion := fun _ => inferInstance
    center_smooth := hseq
    blowup_iso := stepIso S
    composite := S.stageMap
    composite_start := startComposite S
    composite_step := AlgebraicGeometry.stageMap_succ S
    composite_finish := rfl
    centers_avoid_open := fun j => avoids j V markedOff }, ?_⟩
  exact fun j => avoids j _ le_rfl
