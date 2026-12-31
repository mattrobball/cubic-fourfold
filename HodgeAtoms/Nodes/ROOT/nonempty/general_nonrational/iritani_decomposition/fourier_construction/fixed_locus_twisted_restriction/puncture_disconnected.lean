module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_components
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import TauCeti.AlgebraicGeometry.Fibers.Specialization
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.Topology.ConnectedComponents
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedPoint
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.LocalTriviality

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A rational point of the punctured fibre prevents its two geometric
components from becoming one over the residue field. -/
theorem bigJFixed_puncture_disconnected {D C S : Scheme.{0}}
    (π : C ⟶ S) [PrestableFamily π] (hg : Stack.GenusZero π)
    (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S) (sing : ∀ y : S, σ y ∉ π.smoothLocus)
    (j : D ⟶ C) [IsOpenImmersion j] (hj : Set.range j = (Set.range σ)ᶜ)
    (r : S ⟶ D) (hr : r ≫ j ≫ π = 𝟙 S) (y : S) :
    ¬ Subsingleton (_root_.ConnectedComponents ((j ≫ π).fiber y)) := by
  intro hsub
  classical
  -- The geometric fibre over an algebraic closure of the residue field at `y`.
  set e : Spec (CommRingCat.of (AlgebraicClosure ↥(S.residueField y))) ⟶
      Spec (S.residueField y) :=
    Spec.map (CommRingCat.ofHom (algebraMap ↥(S.residueField y)
      (AlgebraicClosure ↥(S.residueField y)))) with he
  set a : Spec (CommRingCat.of (AlgebraicClosure ↥(S.residueField y))) ⟶ S :=
    e ≫ S.fromSpecResidueField y with ha
  obtain ⟨sK⟩ : Nonempty (Spec (CommRingCat.of (AlgebraicClosure ↥(S.residueField y)))) :=
    inferInstance
  haveI : Subsingleton (Spec (CommRingCat.of (AlgebraicClosure ↥(S.residueField y)))) :=
    inferInstance
  have hy : a sK = y := by
    rw [ha]
    simp
  -- Step 1: the punctured fibre over the residue field is geometrically connected.
  haveI : PreconnectedSpace ((j ≫ π).fiber y) :=
    TauCeti.preconnectedSpace_iff_subsingleton_connectedComponents.mpr hsub
  haveI : Nonempty ((j ≫ π).fiber y) :=
    ⟨(j ≫ π).fiberPointOfSection hr y (Classical.choice inferInstance)⟩
  haveI : ConnectedSpace ((j ≫ π).fiber y) := ⟨inferInstance⟩
  have hgcf : GeometricallyConnected ((j ≫ π).fiberToSpecResidueField y) :=
    Stacks.AlgebraicGeometry.geometricallyConnected_of_connectedSpace_of_section _
      ((j ≫ π).fiberPointOfSection hr y)
      ((j ≫ π).fiberPointOfSection_fiberToSpecResidueField hr y)
  -- Step 2: the geometric punctured fibre is the pullback of the residue-field fibre.
  have hlift : pullback.snd (pullback.snd a π) j ≫ (j ≫ π) =
      ((pullback.fst (pullback.snd a π) j ≫ pullback.fst a π) ≫ e) ≫
        S.fromSpecResidueField y := by
    simp only [Category.assoc, ← ha]
    rw [pullback.condition (f := a) (g := π),
      ← Category.assoc (pullback.fst (pullback.snd a π) j) (pullback.snd a π) π,
      pullback.condition (f := pullback.snd a π) (g := j), Category.assoc]
  obtain ⟨g', hg'ι, hg'κ⟩ : ∃ g' :
      pullback (pullback.snd a π) j ⟶ (j ≫ π).fiber y,
      g' ≫ (j ≫ π).fiberι y = pullback.snd (pullback.snd a π) j ∧
      g' ≫ (j ≫ π).fiberToSpecResidueField y =
        (pullback.fst (pullback.snd a π) j ≫ pullback.fst a π) ≫ e :=
    ⟨pullback.lift _ _ hlift, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have houter : IsPullback (pullback.snd (pullback.snd a π) j)
      (pullback.fst (pullback.snd a π) j ≫ pullback.fst a π) (j ≫ π) a :=
    (IsPullback.of_hasPullback (pullback.snd a π) j).flip.paste_vert
      (IsPullback.of_hasPullback a π).flip
  have hα : IsPullback g' (pullback.fst (pullback.snd a π) j ≫ pullback.fst a π)
      ((j ≫ π).fiberToSpecResidueField y) e :=
    IsPullback.of_right (by rw [← hg'ι] at houter; exact houter) hg'κ
      (IsPullback.of_hasPullback (j ≫ π) (S.fromSpecResidueField y))
  haveI : GeometricallyConnected
      (pullback.fst (pullback.snd a π) j ≫ pullback.fst a π) :=
    MorphismProperty.of_isPullback hα hgcf
  haveI : ConnectedSpace (pullback (pullback.snd a π) j : Scheme) :=
    GeometricallyConnected.connectedSpace_of_subsingleton
      (pullback.fst (pullback.snd a π) j ≫ pullback.fst a π)
  -- Step 3: the projection to the geometric fibre misses exactly one point, and it is singular.
  set z : (pullback a π : Scheme) := Stacks.AlgebraicGeometry.sectionLift a π σ hs sK with hz_def
  have hz_snd : pullback.snd a π z = σ y := by
    have h1 : (Stacks.AlgebraicGeometry.sectionLift a π σ hs ≫ pullback.snd a π) sK =
        (a ≫ σ) sK := by
      rw [Stacks.AlgebraicGeometry.sectionLift_snd]
    simp only [Scheme.Hom.comp_apply] at h1
    rw [hy] at h1
    rw [hz_def]
    exact h1
  have hpre : (pullback.snd a π) ⁻¹' Set.range σ = {z} := by
    have hr := AlgebraicGeometry.Scheme.Pullback.range_fst_of_isPullback
      (Stacks.AlgebraicGeometry.isPullback_sectionLift a π σ hs)
    rw [← hr]
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have hp : p = sK := Subsingleton.elim _ _
      rw [hp, Set.mem_singleton_iff, hz_def]
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨sK, by rw [← hz_def]; exact hx.symm⟩
  have hrange : Set.range (pullback.fst (pullback.snd a π) j) =
      ({z} : Set (pullback a π : Scheme))ᶜ := by
    rw [AlgebraicGeometry.Scheme.Pullback.range_fst_of_isPullback
      (IsPullback.of_hasPullback (pullback.snd a π) j), hj, Set.preimage_compl, hpre]
  have hzsing : z ∉ (pullback.fst a π).smoothLocus := by
    have hsm := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback a π).flip (.inl inferInstance)
    intro hzmem
    rw [hsm] at hzmem
    exact sing y (hz_snd ▸ hzmem)
  -- Step 4: separated points of the geometric fibre contradict connectedness.
  haveI : PrestableFamily (pullback.fst a π) :=
    PrestableFamily.of_isPullback (IsPullback.of_hasPullback a π).flip
  have hgenus : Stack.GenusZero (pullback.fst a π) :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback a π).flip hg
  obtain ⟨x, y', hx, hy', hsep, -⟩ := bigJFixed_punctured_components
    (C := { total := pullback a π, toBase := pullback.fst a π,
            marking := fun i => Fin.elim0 i,
            marking_comp_toBase := fun i => Fin.elim0 i,
            pairwise_disjoint_range := fun i => Fin.elim0 i,
            range_marking_subset_smoothLocus := fun i => Fin.elim0 i })
    hgenus hzsing
  have hpreconn : _root_.IsPreconnected (Set.range (pullback.fst (pullback.snd a π) j)) :=
    isPreconnected_range (pullback.fst (pullback.snd a π) j).continuous
  have hsub2 : Set.range (pullback.fst (pullback.snd a π) j) ⊆
      connectedComponentIn ({z}ᶜ : Set (pullback a π : Scheme)) x := by
    rw [hrange] at hpreconn ⊢
    exact hpreconn.subset_connectedComponentIn (Set.mem_compl_singleton_iff.mpr hx) (le_refl _)
  exact hsep (hsub2 (by rw [hrange]; exact Set.mem_compl_singleton_iff.mpr hy'))

end HodgeAtoms
