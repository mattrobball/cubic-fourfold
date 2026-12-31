module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.module_pullback_transport

public section
open CategoryTheory Limits AlgebraicGeometry
namespace HodgeAtoms

/-- Identify the closure on the cut side with the pullback of a smooth model
branch by comparing the two open traces on a common étale neighbourhood. -/
theorem bigJFixed_cut_neighbourhood {C X N L B S : Scheme.{0}} (π : C ⟶ S) (q : N ⟶ S)
    (i : X ⟶ C) [IsClosedImmersion i] (l : L ⟶ N) [IsClosedImmersion l]
    [SmoothOfRelativeDimension 1 (l ≫ q)]
    (U : C.Opens) [QuasiCompact U.ι] (hi : i.ker = U.ι.ker)
    {D : Scheme.{0}} (d : D ⟶ N) [IsOpenImmersion d] [QuasiCompact d] (hl : l.ker = d.ker)
    (f : B ⟶ C) (g : B ⟶ N) [Etale f] [Etale g] (h : f ≫ π = g ≫ q)
    (hd : f ⁻¹' Set.range U.ι = g ⁻¹' Set.range d) (x : X) (hx : i x ∈ Set.range f) :
    ∃ (W : Scheme.{0}) (k : W ⟶ X), Etale k ∧ x ∈ Set.range k ∧
      SmoothOfRelativeDimension 1 (k ≫ i ≫ π) := by
  have e : Set.range (pullback.snd U.ι f) = Set.range (pullback.snd d g) := by
    rw [Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback U.ι f).flip,
      Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback d g).flip,hd]
  have ker : (pullback.snd i f).ker = l.ker.comap g := by
    rw [i.ker_eq_comap_of_isPullback_of_flat (IsPullback.of_hasPullback i f),hi,hl,
      ← U.ι.ker_eq_comap_of_isPullback_of_flat (IsPullback.of_hasPullback U.ι f),
      ← d.ker_eq_comap_of_isPullback_of_flat (IsPullback.of_hasPullback d g),
      ← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ e, Scheme.Hom.ker_comp_of_isIso]
  obtain ⟨b,pb⟩ := Stack.exists_isPullback_of_ker_eq_comap _ _ _ ker
  have : Etale b := MorphismProperty.of_isPullback (P := @Etale) pb inferInstance
  refine ⟨_,pullback.fst i f,inferInstance,?_,?_⟩
  · rw [Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback i f)]
    exact hx
  rw [← Category.assoc,pullback.condition,Category.assoc,h,← Category.assoc,pb.w,Category.assoc]
  exact Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp _ _ _

/-- An étale chart smooth over the base places its image in the smooth locus. -/
theorem bigJFixed_cut_smooth {W X S : Scheme.{0}} (k : W ⟶ X) [Etale k] (p : X ⟶ S)
    [LocallyOfFinitePresentation p] [Smooth (k ≫ p)] : Set.range k ⊆ p.smoothLocus := by
  let U : X.Opens := ⟨Set.range k,k.isOpenMap.isOpen_range⟩
  let a := IsOpenImmersion.lift U.ι k (by rw [U.range_ι]; exact le_rfl)
  have fac : a ≫ U.ι = k := IsOpenImmersion.lift_fac ..
  have fl : Flat (a ≫ U.ι) := by rw [fac]; infer_instance
  have : Flat a := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_id_snd_comp_mono a U.ι).flip fl
  have : Surjective a := by
    refine ⟨fun x => ?_⟩
    obtain ⟨y,hy⟩ := x.property
    refine ⟨y, Subtype.ext ?_⟩
    change U.ι (a y) = _
    rw [← Scheme.Hom.comp_apply,fac]; exact hy
  have : Smooth (a ≫ U.ι ≫ p) := by rw [← Category.assoc,fac]; infer_instance
  have : Smooth (U.ι ≫ p) := Smooth.of_comp_surjective a _
  intro x hx
  have eq := Scheme.Hom.preimage_smoothLocus_eq U.ι p
  rw [Scheme.Hom.smoothLocus_eq_top (U.ι ≫ p)] at eq
  change (⟨x,hx⟩ : U) ∈ (U.ι ⁻¹ᵁ p.smoothLocus)
  rw [eq]
  trivial

end HodgeAtoms
