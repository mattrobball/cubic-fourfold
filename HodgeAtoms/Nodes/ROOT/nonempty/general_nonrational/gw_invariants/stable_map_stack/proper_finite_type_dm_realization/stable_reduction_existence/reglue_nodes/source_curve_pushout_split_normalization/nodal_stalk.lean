module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import StacksFrontier.AlgebraicGeometry.Curves.Node.Algebra
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import HodgeAtoms.Nodes.def.chow.reduced_stalk_eq_zero_of_components
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.nodal_bridge»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Smooth
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
import StacksFrontier.AlgebraicGeometry.Curves.NodalDichotomy
import StacksFrontier.AlgebraicGeometry.Curves.NodeBaseChangeFibre
import StacksFrontier.AlgebraicGeometry.Curves.GenusCurve.BaseChange
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeFour.ClosedImmersionBaseChangeOffImage
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale
import TauCeti.AlgebraicGeometry.Curves.Node.Ordinary
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import StacksFrontier.AlgebraicGeometry.Curves.NodeResidueFieldSeparable
import StacksFrontier.AlgebraicGeometry.Curves.NodeNormalizationExactSequence
import StacksFrontier.AlgebraicGeometry.Curves.NodeFieldExtension

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The local ring of a prestable curve over a field at a point where it is not smooth is a
nodal algebra over the field. -/
theorem isNodalAlgebra_stalk_of_notMem_smoothLocus {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] {x : X}
    (hx : x ∉ (X ↘ Spec (.of K)).smoothLocus) :
    letI : Algebra K (X.presheaf.stalk x) :=
      (((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop ≫
        X.presheaf.germ ⊤ x trivial).hom).toAlgebra
    Stacks.Curves.IsNodalAlgebra K (X.presheaf.stalk x) := by
  classical
  have hdimY : topologicalKrullDim
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u}) = 1 :=
    (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily
      (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))).1
  have hdimX : topologicalKrullDim X = 1 := by
    rw [← hdimY]
    exact (Stacks.AlgebraicGeometry.topologicalKrullDim_baseChange K (AlgebraicClosure K)
      (pullback.fst (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
      (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
      (X ↘ Spec (.of K))
      (IsPullback.of_hasPullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))).symm
  haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) :=
    ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  have hsurjY : Function.Surjective (pullback.fst (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) :=
    (pullback.fst (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).surjective
  obtain ⟨xbar, hxbar⟩ := hsurjY x
  have hxbar_ns : xbar ∉ (pullback.snd (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))).smoothLocus := by
    haveI : SyntomicOfRelativeDimension 1 (X ↘ Spec (.of K)) :=
      (inferInstance : PrestableFamily (X ↘ Spec (.of K))).syntomic
    haveI : SyntomicOfRelativeDimension 1 (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) :=
      (inferInstance : PrestableFamily (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
        |>.syntomic
    haveI : SyntomicOfRelativeDimension 1
        ((pullback (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u})
          ↘ Spec (.of (AlgebraicClosure K))) :=
      (inferInstance : PrestableFamily (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
        |>.syntomic
    have hxsupp : x ∈ (X.singularLocus K).support :=
      (X.mem_support_singularLocus_iff_notMem_smoothLocus x).mpr hx
    have H := @Scheme.singularLocus_eq_comap_of_isPullback K (AlgebraicClosure K) _ _ _
      X (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u})
      _ ⟨pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))⟩
      (pullback.fst (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) _ _ _ _ _ _
      (IsPullback.of_hasPullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))
    have hsupp : xbar ∈ ((X.singularLocus K).comap (pullback.fst (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))).support := by
      rw [Scheme.IdealSheafData.support_comap]
      refine Set.mem_preimage.mpr ?_
      rw [hxbar]
      exact hxsupp
    rw [← H] at hsupp
    have hpoint : xbar ∈ ((pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u})
        |>.singularLocus (AlgebraicClosure K)).support := hsupp
    exact (@Scheme.mem_support_singularLocus_iff_notMem_smoothLocus (AlgebraicClosure K) _
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u})
      ⟨pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))⟩ _
      xbar).mp hpoint
  have hxbar_closed : IsClosed ({xbar} : Set _) := by
    have h := (inferInstance : PrestableFamily (pullback.snd (X ↘ Spec (.of K))
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
      |>.atWorstNodalOfRelativeDimensionOne
    exact @Scheme.isClosed_singleton_of_mem_compl_smoothLocus _ _
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u})
      ⟨pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))⟩
      (inferInstance : LocallyOfFinitePresentation (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))) h xbar hxbar_ns
  have hx_closed : IsClosed ({x} : Set X) := by
    have h := (inferInstance : PrestableFamily (X ↘ Spec (.of K)))
      |>.atWorstNodalOfRelativeDimensionOne
    haveI := h.syntomic
    exact Scheme.isClosed_singleton_of_mem_compl_smoothLocus X h hx
  have hnodeY : Stacks.Curves.IsNode (AlgebraicClosure K)
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) xbar := by
    have hnodalY : Stacks.Curves.HasAtWorstNodalSingularities (AlgebraicClosure K)
        (pullback (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) :=
      @hasAtWorstNodalSingularities_of_tauCetiAtWorstNodal _ _ _
        (pullback (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u})
        ⟨pullback.snd (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))⟩
        (inferInstance : LocallyOfFiniteType (pullback.snd (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))))) hdimY
        ((inferInstance : PrestableFamily (pullback.snd (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
        |>.atWorstNodalOfRelativeDimensionOne)
    rcases @Stacks.Curves.isRegularLocalRing_stalk_or_isNode_of_hasAtWorstNodalSingularities
        _ _ _ _ (isReduced_of_prestableFamily_field (AlgebraicClosure K)
          (pullback.snd (X ↘ Spec (.of K))
            (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
        ⟨pullback.snd (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))⟩
        (inferInstance : LocallyOfFiniteType (pullback.snd (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
        hdimY hnodalY xbar with hreg | hnode
    · exfalso
      haveI := hreg
      exact hxbar_ns (Scheme.Hom.mem_smoothLocus_of_isRegularLocalRing_stalk
        (pullback.snd (X ↘ Spec (.of K))
          (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
    · exact hnode
  have hord : Stacks.Curves.IsOrdinaryDoublePoint (AlgebraicClosure K)
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))) xbar := by
    have hnodalY2 := (@Stacks.Curves.isNode_iff_isNodalAlgebra_stalk _ _
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u})
      ⟨pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))⟩
      (inferInstance : LocallyOfFiniteType (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
      hdimY xbar).mp hnodeY
    exact (@Stacks.Curves.isOrdinaryDoublePoint_iff_isNodalAlgebra_stalk _ _ _
      (pullback (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) : Scheme.{u})
      ⟨pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))⟩
      (inferInstance : LocallyOfFiniteType (pullback.snd (X ↘ Spec (.of K))
        (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))))
      xbar).mpr ⟨hxbar_closed, hnodalY2⟩
  have hnodeX : Stacks.Curves.IsNode K X x := by
    refine ⟨hx_closed, xbar, ?_, hord⟩
    exact hxbar
  exact (Stacks.Curves.isNode_iff_isNodalAlgebra_stalk K X hdimX x).mp hnodeX

end HodgeAtoms.Stack
