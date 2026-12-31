module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.split_generic_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model.base_change_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model.special_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model.nodal_component_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model.compose_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- **Prestable extension after finite base change.** Given a generic genus-zero stable map to a
smooth connected projective complex variety over the fraction field of a complex DVR, after a
finite extension with a chosen place its underlying marked map extends to a genus-zero prestable
map over the extended DVR. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model"]
theorem stableMap_prestable_model (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra ℂ R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] :
    let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let sK := j ≫ sR
    let G := markedMapSlicePseudofunctor Y.structureMap n
    let F := stableMapSlicePseudofunctor Y.structureMap n
    ∀ ξ : F.obj (.mk (op (Over.mk sK))),
      ∃ E : TauCeti.FiniteDVRExtension R K,
        let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
        let j' := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
        let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
        let sR' := r ≫ sR
        let sK' := k ≫ sK
        let a : Over.mk sK' ⟶ Over.mk sK := Over.homMk k rfl
        let b : Over.mk sK' ⟶ Over.mk sR' := Over.homMk j' (by
          dsimp [sK', sK, sR', k, j, j', r]
          simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq])
        ∃ ζ : G.obj (.mk (op (Over.mk sR'))),
          Nonempty ((G.map b.op.toLoc).toFunctor.obj ζ ≅
            (G.map a.op.toLoc).toFunctor.obj ξ.obj) := by
  open Limits TauCeti.AlgebraicGeometry in
    dsimp only
    intro ξ
    let sR := Spec.map (CommRingCat.ofHom (algebraMap ℂ R))
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    have : CharZero K := by
      have : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
      exact IsFractionRing.charZero_of_isFractionRing (K := K) R
    obtain ⟨E, m, ν₀, hν₀, hfin₀, hsurj₀, hinj₀, hopen₀, hbranch₀⟩ :=
      split_generic_normalization (R := R) (K := K) ξ.obj.of.obj.curve ξ.obj.of.property
    have : CharZero E.extensionField :=
      charZero_of_injective_algebraMap (algebraMap K E.extensionField).injective
    let : Algebra ℚ E.localRing :=
      ((algebraMap R E.localRing).comp ((algebraMap ℂ R).comp (algebraMap ℚ ℂ))).toAlgebra
    let k₀ := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
    let r₀ := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
    let jE := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
    have square : jE ≫ r₀ = k₀ ≫ j := by
      dsimp only [jE, r₀, k₀, j]
      simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    have hsL : k₀ ≫ j ≫ sR = jE ≫ r₀ ≫ sR := by
      rw [← Category.assoc, ← square, Category.assoc]
    let a₀ : Over.mk (k₀ ≫ j ≫ sR) ⟶ Over.mk (j ≫ sR) := Over.homMk k₀ rfl
    let η₀ : MarkedMapObject Y.structureMap (k₀ ≫ j ≫ sR) n :=
      (markedMapPull Y.structureMap n a₀).obj ξ.obj
    let c₀ : η₀.of.obj.curve.total ⟶ Spec (.of E.extensionField) := η₀.of.obj.curve.toBase
    have hν₀' : ∀ i, ν₀ i ≫ c₀ = projectiveLine E.extensionField ↘ Spec (.of E.extensionField) :=
      hν₀
    obtain ⟨s, p, hp, hpinj, hexh⟩ := exists_specialSections c₀
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne)
      (projectiveLine E.extensionField ↘ Spec (.of E.extensionField))
      η₀.of.obj.curve.marking ν₀ hfin₀
    obtain ⟨D, hmodels⟩ := exists_nodalComponentModels Y.structureMap (r₀ ≫ sR) (k₀ ≫ j ≫ sR)
      hsL η₀ ν₀ hν₀' p hp hpinj
    choose N hN hnod hg hsmooth hdisj using hmodels
    choose g hgbase hggen using hg
    let kD := Spec.map (CommRingCat.ofHom (algebraMap E.extensionField D.extensionField))
    let jD := Spec.map (CommRingCat.ofHom (algebraMap D.localRing D.extensionField))
    let r₂ := Spec.map (CommRingCat.ofHom (algebraMap E.localRing D.localRing))
    let sRD : Spec (.of D.localRing) ⟶ Spec (.of ℂ) := r₂ ≫ r₀ ≫ sR
    have squareD : kD ≫ jE = jD ≫ r₂ := by
      dsimp only [kD, jE, jD, r₂]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        ← IsScalarTower.algebraMap_eq E.localRing E.extensionField D.extensionField,
        ← IsScalarTower.algebraMap_eq E.localRing D.localRing D.extensionField]
    have hbase : kD ≫ k₀ ≫ j ≫ sR = jD ≫ sRD := by
      rw [hsL, ← Category.assoc, squareD, Category.assoc]
    let aD : Over.mk (jD ≫ sRD) ⟶ Over.mk (k₀ ≫ j ≫ sR) := Over.homMk kD hbase
    let ηD : MarkedMapObject Y.structureMap (jD ≫ sRD) n :=
      (markedMapPull Y.structureMap n aD).obj η₀
    let pi := projectiveLine.baseChangeProjection E.extensionField D.extensionField
    have hP : IsPullback pi (projectiveLine D.extensionField ↘ Spec (.of D.extensionField))
        (projectiveLine E.extensionField ↘ Spec (.of E.extensionField)) kD :=
      projectiveLine.isPullback_baseChangeProjection E.extensionField D.extensionField
    have : Flat kD :=
      ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
        (algebraMap E.extensionField D.extensionField))).2
          (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).1
    let r : pullback c₀ kD ⟶ η₀.of.obj.curve.total := pullback.fst c₀ kD
    let c₁ : pullback c₀ kD ⟶ Spec (.of D.extensionField) := pullback.snd c₀ kD
    have : LocallyOfFinitePresentation c₀ :=
      inferInstanceAs (LocallyOfFinitePresentation η₀.of.obj.curve.toBase)
    have hX : IsPullback r c₁ c₀ kD := IsPullback.of_hasPullback c₀ kD
    have hsm : c₁.smoothLocus = r ⁻¹ᵁ c₀.smoothLocus :=
      Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hX
        (Or.inr inferInstance)
    have w (i : Fin m) : (pi ≫ ν₀ i) ≫ c₀ =
        (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) ≫ kD :=
      (Category.assoc _ _ _).trans ((congrArg (pi ≫ ·) (hν₀' i)).trans hP.w)
    let ν' (i : Fin m) : projectiveLine D.extensionField ⟶ pullback c₀ kD :=
      pullback.lift (pi ≫ ν₀ i) (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) (w i)
    have hν'fst (i : Fin m) : ν' i ≫ r = pi ≫ ν₀ i := pullback.lift_fst _ _ _
    have hν'snd (i : Fin m) :
        ν' i ≫ c₁ = projectiveLine D.extensionField ↘ Spec (.of D.extensionField) :=
      pullback.lift_snd _ _ _
    have sq (i : Fin m) : IsPullback pi (ν' i) (ν₀ i) r :=
      comparison_isPullback hX hP (hν₀' i) (hν'snd i) (hν'fst i)
    have hfin' (i : Fin m) : IsFinite (ν' i) :=
      MorphismProperty.of_isPullback (P := @IsFinite) (sq i) (hfin₀ i)
    have hsurj' : ∀ x : ↥(pullback c₀ kD), ∃ i y, ν' i y = x :=
      comparison_surjective sq hsurj₀
    have hopen' (i : Fin m) : IsOpenImmersion (ν' i ∣_ c₁.smoothLocus) :=
      comparison_restrict_isOpenImmersion hX (sq i) (hopen₀ i)
    have hinj' : ∀ i i' y y', ν' i y = ν' i' y' → ν' i y ∈ c₁.smoothLocus → i = i' ∧ y = y' := by
      intro i i' y y' h hs
      rw [hsm] at hs
      have hopen₁ (i : Fin m) : IsOpenImmersion (ν' i ∣_ (r ⁻¹ᵁ c₀.smoothLocus)) := by
        rw [← hsm]
        exact hopen' i
      exact comparison_injective hν'fst c₀.smoothLocus hinj₀ hopen₁ i i' y y' h hs
    have hbranch' : ∀ i y, ν' i y ∉ c₁.smoothLocus →
        ∃ q : Spec (.of D.extensionField) ⟶ projectiveLine D.extensionField,
          q ≫ (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) = 𝟙 _ ∧
            y ∈ Set.range q := by
      intro i y hy
      have hn : ν₀ i (pi y) ∉ c₀.smoothLocus := by
        intro h
        apply hy
        rw [hsm]
        have e : r (ν' i y) = ν₀ i (pi y) :=
          congrArg (fun f : projectiveLine D.extensionField ⟶ η₀.of.obj.curve.total => f y)
            (hν'fst i)
        change r (ν' i y) ∈ c₀.smoothLocus
        exact e.symm ▸ h
      obtain ⟨q₀, hq₀, hyq⟩ := hbranch₀ i (pi y) hn
      obtain ⟨q₁, h1, -, h2⟩ := exists_section_through hP q₀ hq₀ y hyq
      exact ⟨q₁, h1, h2⟩
    have hgen' (i : Fin m) : (N i).genericι ≫ g i =
        ν' i ≫ ηD.of.obj.map ≫ pullback.fst Y.structureMap (jD ≫ sRD) := by
      have h1 : ηD.of.obj.map ≫ pullback.fst Y.structureMap (jD ≫ sRD) =
          r ≫ η₀.of.obj.map ≫ pullback.fst Y.structureMap (k₀ ≫ j ≫ sR) :=
        HodgeAtoms.HilbertGraph.markedMapPull_map_fst Y.structureMap n aD η₀
      exact (hggen i).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ η₀.of.obj.map ≫ pullback.fst Y.structureMap (k₀ ≫ j ≫ sR))
          (hν'fst i).symm).trans ((Category.assoc _ _ _).trans (congrArg (ν' i ≫ ·) h1.symm))))
    have descend (i : Fin m)
        (q' : Spec (.of D.extensionField) ⟶ projectiveLine D.extensionField)
        (hq' : q' ≫ (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) = 𝟙 _)
        (hs : ¬ Set.range (q' ≫ ν' i) ⊆ c₁.smoothLocus ∨
          ∃ l, q' ≫ ν' i = ηD.of.obj.curve.marking l) :
        ∃ jj : Fin s, q' ≫ pi = kD ≫ p jj := by
      rw [hsm] at hs
      obtain ⟨q, hq, hqq, hqs⟩ := special_section_descends hP (hν₀' i) (hν'fst i) c₀.smoothLocus
        (fun y y' h h' => (hinj₀ i i y y' h h').2) (hopen₀ i) (hbranch₀ i)
        η₀.of.obj.curve.marking (fun l => η₀.of.obj.curve.marking_comp_toBase l)
        (fun l => η₀.of.obj.curve.range_marking_subset_smoothLocus l)
        ηD.of.obj.curve.marking
        (fun l => TauCeti.AlgebraicGeometry.PointedPrestableFamily.pullback_marking_fst
          η₀.of.obj.curve kD l)
        q' hq' hs
      obtain ⟨jj, hjj⟩ := hexh q hq ⟨i, hqs⟩
      exact ⟨jj, by rw [hjj]; exact hqq⟩
    have : ∀ i, (N i).IsProper := hN
    obtain ⟨ζ, ⟨iso⟩⟩ := reglue_componentModels Y.structureMap n sRD ηD ν' hν'snd hfin' hsurj'
      hinj' hopen' hbranch' N hnod g hgbase hgen' (by
        intro i q' q'' hq' hq'' hs' hs''
        obtain ⟨j', hj'⟩ := descend i q' hq' hs'
        obtain ⟨j'', hj''⟩ := descend i q'' hq'' hs''
        refine ⟨hsmooth i j' q' hq' hj', fun hne => hdisj i j' j'' q' q'' hq' hq'' ?_ hj' hj''⟩
        rintro rfl
        exact hne (hP.hom_ext (hj'.trans hj''.symm) (hq'.trans hq''.symm)))
    exact exists_extension_of_tower Y.structureMap n R K sR ξ.obj E D ζ hbase ⟨iso⟩

end HodgeAtoms.Stack
