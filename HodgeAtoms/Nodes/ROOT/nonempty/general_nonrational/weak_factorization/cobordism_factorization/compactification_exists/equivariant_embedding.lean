module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import StacksFrontier.AlgebraicGeometry.RelativeAmple.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.pushforward_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.evaluation_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.evaluation_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_action_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.induced_projective_bundle_action_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_linearization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pic_hyperplane.chern_class_isomorphism.transition_class_injective.invertible_oka_coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective
import StacksFrontier.AlgebraicGeometry.VeryAmplePowersQuasiCompactBase.Basic
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType
import StacksFrontier.AlgebraicGeometry.Cohomology.Coherent.NoetherianCoherent
import StacksFrontier.AlgebraicGeometry.Chow.ChangeBaseScheme.ProperDirectImageCoherence
import TauCeti.AlgebraicGeometry.LineBundle.Power

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "𝐒[" K "]" => Spec (CommRingCat.of K)
local notation "𝐆[" K "]" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- The monoidal tensor power of a line bundle is its Stacks tensor power. -/
private theorem nonempty_tensorPow_iso_tensorPowModule {W : Scheme.{0}} (L : InvertibleSheaf W)
    [Stacks.Ample.IsInvertibleModule W L.obj] (n : ℕ) :
    Nonempty (TauCeti.tensorPow L.obj n ≅ Stacks.Ample.tensorPowModule W L.obj (n : ℤ)) := by
  obtain ⟨hK, h⟩ := HodgeAtoms.tensorPowModule_mk_eq_pow W L n
  rw [← LineBundleClass.mk_tensorPow, LineBundleClass.mk_eq_mk_iff] at h
  obtain ⟨e⟩ := h
  exact ⟨(eqToIso (InvertibleSheaf.tensorPow_obj L n)).symm ≪≫ e.symm⟩

/-- A linearized relatively ample line bundle has a linearized relatively very ample power. -/
private theorem exists_linearized_relativelyVeryAmple
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {W Y : Scheme.{0}} (w : W ⟶ S)
    [ModObj G (Over.mk w)] (π : W ⟶ Y) [LocallyOfFiniteType π] [CompactSpace Y]
    [IsLocallyNoetherian W]
    (L : InvertibleSheaf W) [Stacks.Ample.IsInvertibleModule W L.obj]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple π L.obj)
    (lin : CoherentLinearizationGeneral (G := G) w L.obj) :
    ∃ (M : InvertibleSheaf W) (_ : Stacks.Ample.IsInvertibleModule W M.obj)
      (_ : CoherentLinearizationGeneral (G := G) w M.obj),
      Stacks.Tag01VMVeryAmple.IsRelativelyVeryAmple π M.obj := by
  obtain ⟨d, -, h⟩ :=
    Stacks.VeryAmplePowersQuasiCompactBase.eventuallyVeryAmplePower_of_isRelativelyAmple π L.obj hL
  let M : InvertibleSheaf W := ⟨TauCeti.tensorPow L.obj d, by
    rw [← InvertibleSheaf.tensorPow_obj]
    exact (TauCeti.tensorPow L d).property⟩
  have hc : SheafOfModules.IsCoherent M.obj :=
    @HodgeAtoms.invertibleOkaCoherent W _ M.obj M.property
  obtain ⟨linM, -⟩ := tensorPowLinearization_exists (G := G) w L.obj lin d hc
  have hinv : Stacks.Ample.IsInvertibleModule W M.obj :=
    BlowupCoefficientRings.invertibleSheafStacksIsInvertible M
  obtain ⟨e⟩ := nonempty_tensorPow_iso_tensorPowModule L d
  have hinvL : Stacks.Ample.IsInvertibleModule W
      (Stacks.Ample.tensorPowModule W L.obj (d : ℤ)) := inferInstance
  have hv := @Stacks.Tag01VMVeryAmple.isRelativelyVeryAmple_of_isIso Y W W (𝟙 W) _ π
    (Stacks.Ample.tensorPowModule W L.obj (d : ℤ)) hinvL M.obj hinv
    (e ≪≫ ((Scheme.Modules.pullbackId W).app _).symm) (h d le_rfl)
  rw [Category.id_comp] at hv
  exact ⟨M, hinv, linM, hv⟩

/-- Direct images of coherent sheaves along proper morphisms of locally noetherian schemes are
coherent. -/
private theorem isCoherent_pushforward_of_isProper {W Y : Scheme.{0}} (π : W ⟶ Y) [IsProper π]
    [IsLocallyNoetherian W] [IsLocallyNoetherian Y] (M : W.Modules)
    (hM : SheafOfModules.IsCoherent M) :
    SheafOfModules.IsCoherent ((Scheme.Modules.pushforward π).obj M) := by
  have : M.IsQuasicoherent := by
    have := hM
    exact SheafOfModules.IsCoherent.isQuasicoherent M
  have : M.IsFiniteType := hM.isFiniteType
  have : Stacks.Root.SheafOfModules.IsCoherent M :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_isQuasicoherent_of_isFiniteType M
  have h := Stacks.Chow.properDirectImageIsCoherent π M
  obtain ⟨hq, hf⟩ :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_iff_isQuasicoherent_and_isFiniteType _).mp h
  exact HodgeAtoms.qc_finite_type_is_coherent_module _

/-- An invariant proper morphism `π : W ⟶ Y` over an algebraically closed field, together with a
linearized `π`-ample line bundle on `W`, gives an equivariant closed immersion of `W` into the
projective bundle of a linearized coherent sheaf on `Y`, with `Y` carrying the trivial action.
The conclusions are the embedding fields of `CompactifiedCobordism`. -/
@[blueprint "exists_equivariant_projective_embedding"]
theorem exists_equivariant_projective_embedding
    {K : Type} [Field K] [IsAlgClosed K] {W Y : Scheme.{0}}
    (w : W ⟶ 𝐒[K]) (y : Y ⟶ 𝐒[K])
    [IsProper w] [LocallyOfFiniteType y] [IsSeparated y] [QuasiCompact y]
    [ModObj 𝐆[K] (Over.mk w)]
    (π : W ⟶ Y) (hπ : π ≫ y = w)
    (hinv : (ModObj.smul (M := 𝐆[K]) (X := Over.mk w)).left ≫ π =
      (snd 𝐆[K] (Over.mk w)).left ≫ π)
    (L : InvertibleSheaf W) [Stacks.Ample.IsInvertibleModule W L.obj]
    (hL : Stacks.RelativeAmple.IsRelativelyAmple π L.obj)
    (lin : CoherentLinearizationGeneral (G := 𝐆[K]) w L.obj) :
    ∃ (actionX₂ : ModObj 𝐆[K] (Over.mk y)) (E : Y.Modules)
      (isCoherentE : SheafOfModules.IsCoherent E)
      (linearization :
        letI := actionX₂
        @CoherentLinearizationGeneral 𝐒[K] 𝐆[K] inferInstance Y y inferInstance E)
      (actionBundle :
        letI : E.IsQuasicoherent :=
          (by
          let : SheafOfModules.IsCoherent E := isCoherentE
          exact SheafOfModules.IsCoherent.isQuasicoherent E)
        ModObj 𝐆[K] (Over.mk (E.projectiveBundleπ ≫ y)))
      (projectiveEmbedding :
        letI : E.IsQuasicoherent :=
          (by
          let : SheafOfModules.IsCoherent E := isCoherentE
          exact SheafOfModules.IsCoherent.isQuasicoherent E)
        Over.mk w ⟶ Over.mk (E.projectiveBundleπ ≫ y)),
      letI : E.IsQuasicoherent :=
        (by
        let : SheafOfModules.IsCoherent E := isCoherentE
        exact SheafOfModules.IsCoherent.isQuasicoherent E)
      letI := actionX₂
      letI := actionBundle
      (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K]) (X := Over.mk y)) =
          (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk y)) ∧
        (Over.forget 𝐒[K]).map
              (ModObj.smul (M := 𝐆[K]) (X := Over.mk (E.projectiveBundleπ ≫ y))) ≫
            E.projectiveBundleπ =
          (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk (E.projectiveBundleπ ≫ y))) ≫
            E.projectiveBundleπ ∧
        (let q := (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk y))
          let P_over := Over.mk (E.projectiveBundleπ ≫ y)
          let π_over : P_over ⟶ Over.mk y := Over.homMk E.projectiveBundleπ rfl
          let p₁ := (Over.forget 𝐒[K]).map (snd 𝐆[K] P_over)
          let p₂ := (Over.forget 𝐒[K]).map (𝐆[K] ◁ π_over)
          have hpb : p₁ ≫ E.projectiveBundleπ = p₂ ≫ q := by
            change (snd 𝐆[K] P_over ≫ π_over).left =
              ((𝐆[K] ◁ π_over) ≫ snd 𝐆[K] (Over.mk y)).left
            rw [whiskerLeft_snd]
          (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K]) (X := P_over)) =
            pullback.lift p₁ p₂ hpb ≫ inducedProjectiveBundleAction y E linearization) ∧
        IsClosedImmersion projectiveEmbedding.left ∧
        IsGrothendieckProjective projectiveEmbedding.left ∧
        IsModHom 𝐆[K] projectiveEmbedding ∧
        IsGrothendieckProjective π ∧
        ModObj.smul (M := 𝐆[K]) (X := Over.mk w) ≫
            Over.homMk (U := Over.mk w) (V := Over.mk y) π hπ =
          snd 𝐆[K] (Over.mk w) ≫ Over.homMk (U := Over.mk w) (V := Over.mk y) π hπ ∧
        projectiveEmbedding.left ≫ E.projectiveBundleπ = π := by
  have : IsProper (π ≫ y) := by
    rw [hπ]
    infer_instance
  have : IsProper π := IsProper.of_comp π y
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace y
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian y
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian w
  obtain ⟨M, hMinv, linM, hM⟩ :=
    exists_linearized_relativelyVeryAmple (G := 𝐆[K]) w π L hL lin
  have hMc : SheafOfModules.IsCoherent M.obj := linM.isCoherent
  have : M.obj.IsQuasicoherent := by
    have := hMc
    exact SheafOfModules.IsCoherent.isQuasicoherent M.obj
  have hEc := isCoherent_pushforward_of_isProper π M.obj hMc
  have : ((Scheme.Modules.pushforward π).obj M.obj).IsQuasicoherent := by
    have := hEc
    exact SheafOfModules.IsCoherent.isQuasicoherent _
  have hEft : SheafOfModules.IsFiniteType.{0} ((Scheme.Modules.pushforward π).obj M.obj) :=
    hEc.isFiniteType
  let actY : ModObj 𝐆[K] (Over.mk y) := ModObj.trivialAction 𝐆[K] (Over.mk y)
  have hsmulY : ModObj.smul (M := 𝐆[K]) (X := Over.mk y) = snd 𝐆[K] (Over.mk y) := rfl
  let πW : Over.mk w ⟶ Over.mk y := Over.homMk π hπ
  let Gπ := (Over.forget 𝐒[K]).map (𝐆[K] ◁ πW)
  have hjQ : Gπ ≫ (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk y)) =
      (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk w)) ≫ π := by
    change ((𝐆[K] ◁ πW) ≫ snd 𝐆[K] (Over.mk y)).left = (snd 𝐆[K] (Over.mk w) ≫ πW).left
    rw [whiskerLeft_snd]
  have hjA : (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K]) (X := Over.mk w)) ≫ π =
      Gπ ≫ (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K]) (X := Over.mk y)) := by
    rw [hsmulY, hjQ]
    exact hinv
  have hjF : Gπ ≫ (fst 𝐆[K] (Over.mk y)).left = (fst 𝐆[K] (Over.mk w)).left := by
    change ((𝐆[K] ◁ πW) ≫ fst 𝐆[K] (Over.mk y)).left = _
    rw [whiskerLeft_fst]
  obtain ⟨linE, hlinE⟩ := exists_pushforward_linearization (G := 𝐆[K]) w y π hπ Gπ hjA hjQ hjF
    M.obj linM hEc
  obtain ⟨hepi, hiso, hci⟩ := isClosedImmersion_evaluation_of_isRelativelyVeryAmple π M hM hEft
  obtain ⟨actP, hactP⟩ := projectiveBundle_modObj_exists (G := 𝐆[K]) y
    ((Scheme.Modules.pushforward π).obj M.obj) linE
  let := actP
  have hpb : (Over.forget 𝐒[K]).map (snd 𝐆[K]
        (Over.mk (((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y))) ≫
        ((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ =
      (Over.forget 𝐒[K]).map (𝐆[K] ◁ (Over.homMk
        ((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ rfl :
          Over.mk (((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y) ⟶
            Over.mk y)) ≫
        (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk y)) := by
    change (snd 𝐆[K] _ ≫ (Over.homMk _ rfl :
          Over.mk (((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y) ⟶
            Over.mk y)).left = ((𝐆[K] ◁ _) ≫ snd 𝐆[K] (Over.mk y)).left
    rw [whiskerLeft_snd]
  have hact : (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K])
        (X := Over.mk (((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y))) =
      pullback.lift _ _ hpb ≫
        inducedProjectiveBundleActionGeneral y ((Scheme.Modules.pushforward π).obj M.obj) linE :=
    hactP
  let iL : W ⟶ ((Scheme.Modules.pushforward π).obj M.obj).projectiveBundle :=
    inv M.obj.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap π
      ((Scheme.Modules.pushforward π).obj M.obj) M.obj
      ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M.obj)
  have hiE : iL ≫ ((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ = π := by
    simp only [iL, Category.assoc,
      Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ, IsIso.inv_hom_id_assoc]
  have hiclosed : IsClosedImmersion iL := hci
  let i : Over.mk w ⟶
      Over.mk (((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y) :=
    Over.homMk iL (by
      change iL ≫ ((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y = w
      rw [← Category.assoc, hiE, hπ])
  have hover : (Over.forget 𝐒[K]).map (ModObj.smul (M := 𝐆[K])
          (X := Over.mk (((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y))) ≫
        ((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ =
      (Over.forget 𝐒[K]).map (snd 𝐆[K]
          (Over.mk (((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y))) ≫
        ((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ := by
    obtain ⟨_, _, _, _, _, hb, _⟩ := inducedProjectiveBundleActionSpec (G := 𝐆[K]) y
      ((Scheme.Modules.pushforward π).obj M.obj) hEc linE
    rw [hact, Category.assoc, hb, pullback.lift_snd_assoc, hsmulY]
    exact hpb.symm
  have hmod : IsModHom 𝐆[K] i := by
    refine ⟨?_⟩
    apply (Over.forget 𝐒[K]).map_injective
    rw [Functor.map_comp, Functor.map_comp]
    have hiπ : i ≫ (Over.homMk
        ((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ rfl :
          Over.mk (((Scheme.Modules.pushforward π).obj M.obj).projectiveBundleπ ≫ y) ⟶
            Over.mk y) = πW := by
      ext
      exact hiE
    let f := (Over.forget 𝐒[K]).map (𝐆[K] ◁ i) ≫ pullback.lift _ _ hpb
    have hf₁ : f ≫ pullback.fst _ _ =
        (Over.forget 𝐒[K]).map (snd 𝐆[K] (Over.mk w)) ≫ iL := by
      simp only [f, Category.assoc, pullback.lift_fst]
      change ((𝐆[K] ◁ i) ≫ snd 𝐆[K] _).left = (snd 𝐆[K] (Over.mk w) ≫ i).left
      rw [whiskerLeft_snd]
    have hf₂ : f ≫ pullback.snd _ _ = Gπ := by
      simp only [f, Category.assoc, pullback.lift_snd]
      rw [← Functor.map_comp, ← whiskerLeft_comp, hiπ]
    have h := evaluationMap_equivariant (G := 𝐆[K]) w y π Gπ hjA hjQ
      ((Scheme.Modules.pushforward π).obj M.obj) linE M.obj linM
      ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app M.obj) hlinE f hf₁ hf₂
    refine h.trans ?_
    rw [hact]
    simp only [f, Category.assoc]
    rfl
  refine ⟨actY, (Scheme.Modules.pushforward π).obj M.obj, hEc, linE, actP, i,
    congrArg (Over.forget 𝐒[K]).map hsmulY, hover, ?_, hiclosed,
    «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective»
      _ _ iL,
    hmod, ⟨⟨(Scheme.Modules.pushforward π).obj M.obj, inferInstance, hEft, iL, hiclosed, hiE⟩⟩,
    ?_, hiE⟩
  · intro q P_over π_over p₁ p₂ hpb'
    rw [inducedProjectiveBundleAction_eq_inducedProjectiveBundleActionGeneral]
    exact hact
  · ext
    exact hinv

end HodgeAtoms


