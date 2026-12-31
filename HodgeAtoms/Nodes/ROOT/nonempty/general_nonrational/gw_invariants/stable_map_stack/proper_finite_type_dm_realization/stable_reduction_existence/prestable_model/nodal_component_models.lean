module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.CommonRefinement
import TauCeti.AlgebraicGeometry.BaseChangeSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model.component_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.prestable_model.refine_component

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Finitely many chosen finite DVR extensions admit a common refinement. -/
theorem exists_commonRefinement_fin {A L : Type} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field L] [Algebra A L] [IsFractionRing A L] :
    ∀ (m : ℕ) (E : Fin m → TauCeti.FiniteDVRExtension A L),
      ∃ D : TauCeti.FiniteDVRExtension A L, ∀ i, Nonempty (E i ⟶ D) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨Classical.arbitrary _, fun i => Fin.elim0 i⟩
  | succ m ih =>
      intro E
      obtain ⟨D, hD⟩ := ih (fun i => E i.succ)
      obtain ⟨C⟩ := TauCeti.FiniteDVRExtension.nonempty_binaryCofan D (E 0)
      exact ⟨C.pt, fun i => Fin.cases ⟨C.inr⟩ (fun j => (hD j).elim fun T => ⟨T ≫ C.inl⟩) i⟩

/-- **Nodal component models of a split generic curve over one chosen extension.** -/
theorem exists_nodalComponentModels {S Y : Scheme.{0}} (sY : Y ⟶ S) [IsProper sY] {n : ℕ}
    {A L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra ℚ A]
    [Field L] [CharZero L] [Algebra A L] [IsFractionRing A L]
    (sA : Spec (.of A) ⟶ S) (sL : Spec (.of L) ⟶ S)
    (hsL : sL = Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ sA)
    (η : MarkedMapObject sY sL n) {m s : ℕ}
    (ν : Fin m → (projectiveLine L ⟶ η.of.obj.curve.total))
    (hν : ∀ i, ν i ≫ η.of.obj.curve.toBase = projectiveLine L ↘ Spec (.of L))
    (p : Fin s → (Spec (.of L) ⟶ projectiveLine L))
    (hp : ∀ j, p j ≫ (projectiveLine L ↘ Spec (.of L)) = 𝟙 _)
    (hinj : Function.Injective p) :
    ∃ D : TauCeti.FiniteDVRExtension A L,
      ∀ i : Fin m, ∃ (N : TauCeti.Model D.localRing D.extensionField
          (projectiveLine D.extensionField)
          (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)))
        (_ : N.IsProper),
        AtWorstNodalOfRelativeDimensionOne N.toBase ∧
        (∃ g : N.total ⟶ Y,
          g ≫ sY = N.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap A D.localRing)) ≫ sA ∧
          N.genericι ≫ g = projectiveLine.baseChangeProjection L D.extensionField ≫
            ν i ≫ η.of.obj.map ≫ pullback.fst sY sL) ∧
        (∀ (j : Fin s) (p' : Spec (.of D.extensionField) ⟶ projectiveLine D.extensionField)
          (hp' : p' ≫ (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) = 𝟙 _),
          p' ≫ projectiveLine.baseChangeProjection L D.extensionField =
            Spec.map (CommRingCat.ofHom (algebraMap L D.extensionField)) ≫ p j →
          Set.range (N.extendSection p' hp') ⊆ N.toBase.smoothLocus) ∧
        ∀ (j j' : Fin s)
          (p' p'' : Spec (.of D.extensionField) ⟶ projectiveLine D.extensionField)
          (hp' : p' ≫ (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) = 𝟙 _)
          (hp'' : p'' ≫ (projectiveLine D.extensionField ↘ Spec (.of D.extensionField)) = 𝟙 _),
          j ≠ j' →
          p' ≫ projectiveLine.baseChangeProjection L D.extensionField =
            Spec.map (CommRingCat.ofHom (algebraMap L D.extensionField)) ≫ p j →
          p'' ≫ projectiveLine.baseChangeProjection L D.extensionField =
            Spec.map (CommRingCat.ofHom (algebraMap L D.extensionField)) ≫ p j' →
          Disjoint (Set.range (N.extendSection p' hp'))
            (Set.range (N.extendSection p'' hp'')) := by
  choose M hMproper hMsnc hMg hMdisj using
    fun i => exists_componentModels sY sA sL hsL η ν hν p hp hinj i
  choose gM hgMbase hgMgen using hMg
  let toL := projectiveLine L ↘ Spec (.of L)
  let kE (E : TauCeti.FiniteDVRExtension A L) :=
    Spec.map (CommRingCat.ofHom (algebraMap L E.extensionField))
  let pE (E : TauCeti.FiniteDVRExtension A L) (j : Fin s) :
      Spec (.of E.extensionField) ⟶ pullback toL (kE E) :=
    TauCeti.AlgebraicGeometry.baseChangeSection toL (p j) (hp j) (Over.mk (kE E)) ≫
      (pullbackSymmetry (kE E) toL).hom
  have hpE (E : TauCeti.FiniteDVRExtension A L) (j : Fin s) :
      pE E j ≫ pullback.snd toL (kE E) = 𝟙 _ := by
    dsimp only [pE]
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact TauCeti.AlgebraicGeometry.baseChangeSection_fst _ _ _ _
  have hpEfst (E : TauCeti.FiniteDVRExtension A L) (j : Fin s) :
      pE E j ≫ pullback.fst toL (kE E) = kE E ≫ p j := by
    dsimp only [pE]
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst]
    exact TauCeti.AlgebraicGeometry.baseChangeSection_snd _ _ _ _
  have key : ∀ i, ∃ (E : TauCeti.FiniteDVRExtension A L)
      (N : TauCeti.Model E.localRing E.extensionField (pullback toL (kE E)) (pullback.snd _ _))
      (_ : N.IsProper),
      AtWorstNodalOfRelativeDimensionOne N.toBase ∧
      ∃ h : N.total ⟶ (M i).total,
        h ≫ (M i).toBase =
          N.toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap A E.localRing)) ∧
        N.genericι ≫ h = pullback.fst toL (kE E) ≫ (M i).genericι ∧
        (∀ j, Set.range (N.extendSection (pE E j) (hpE E j)) ⊆ N.toBase.smoothLocus) ∧
        Pairwise (fun j j' => Disjoint (Set.range (N.extendSection (pE E j) (hpE E j)))
          (Set.range (N.extendSection (pE E j') (hpE E j')))) := by
    intro i
    have : (M i).IsProper := hMproper i
    obtain ⟨E, N, hN, hnod, h, hbase, hgen, hsm, hdisj⟩ :=
      tame_nodalDomination (M i) (hMsnc i) p hp (hMdisj i)
    exact ⟨E, N, hN, hnod, h, hbase, hgen, hsm, hdisj⟩
  choose E N hN hnod h hbase hgen hsm hdisj using key
  obtain ⟨D, hD⟩ := exists_commonRefinement_fin m E
  refine ⟨D, fun i => ?_⟩
  obtain ⟨T⟩ := hD i
  have : (N i).IsProper := hN i
  have hgN : (h i ≫ gM i) ≫ sY =
      (N i).toBase ≫ Spec.map (CommRingCat.ofHom (algebraMap A (E i).localRing)) ≫ sA := by
    rw [Category.assoc, hgMbase, ← Category.assoc, hbase, Category.assoc]
  have hgφ : (N i).genericι ≫ h i ≫ gM i =
      pullback.fst toL (kE (E i)) ≫ ν i ≫ η.of.obj.map ≫ pullback.fst sY sL := by
    rw [← Category.assoc, hgen, Category.assoc, hgMgen]
  exact exists_refinedModel (E i) D T sY sA (N i) (hnod i) (h i ≫ gM i)
    (ν i ≫ η.of.obj.map ≫ pullback.fst sY sL) hgN hgφ p (pE (E i)) (hpE (E i)) (hpEfst (E i))
    (hsm i) (hdisj i)

end HodgeAtoms.Stack
