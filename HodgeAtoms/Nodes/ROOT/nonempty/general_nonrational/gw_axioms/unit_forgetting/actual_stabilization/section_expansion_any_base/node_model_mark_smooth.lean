module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.RingTheory.Node.Basic
public import StacksFrontier.AlgebraicGeometry.Smooth.SmoothAtSpec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_charts_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_second_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.two_generator_node
import TauCeti.Data.Fin.Tuple.Basic
import StacksFrontier.RingTheory.Smoothing.ElkikSingularIdeal
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothAtPoint

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

open TauCeti Stacks.InfinitesimalLifting

/-- A point of the spectrum of the node algebra where a coordinate is not zero is smooth. -/
theorem nodeAlgebra_smoothAt_of_coord {A : Type u} [CommRing A] (c : A) (i : Fin 2)
    (y : Spec (CommRingCat.of (NodeAlgebra A c))) (h : NodeAlgebra.coord c i ∉ y.asIdeal) :
    SmoothAt (Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A c)))) y :=
  (smoothAt_specMap_iff (R := A) y).mpr
    ((Stacks.Smoothing.mem_smoothLocus_iff_smoothAt (R := A) y).mp
      (NodeAlgebra.basicOpen_coord_subset_smoothLocus c i h))

/-- In the expansion of the node model, a point where the tautological quotient vanishes on the
second summand is smooth over the base. -/
theorem expansionSheaf_nodeModel_mark_smooth (A : Type u) [CommRing A] (a b : A)
    (I J : (Spec (CommRingCat.of (NodeAlgebra A (a * b)))).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hI : (I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (NodeAlgebra A (a * b)))).inv.hom =
      Ideal.span {NodeAlgebra.coord (a * b) 0 - algebraMap A (NodeAlgebra A (a * b)) a,
        NodeAlgebra.coord (a * b) 1 - algebraMap A (NodeAlgebra A (a * b)) b})
    (hJ : (J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of (NodeAlgebra A (a * b)))).inv.hom =
      ⊤) {T : Scheme.{u}}
    (z : T ⟶ projectiveBundle _ (expansionSheaf (Spec (CommRingCat.of (NodeAlgebra A (a * b)))) I J))
    (hz : (Scheme.Modules.pullback (z)).map ((Scheme.Modules.pullback
          (projectiveBundle.projection _ (expansionSheaf _ I J))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap _ I J) ≫
          eqToHom (expansionSheaf_def _ I J).symm) ≫
        projectiveBundle.universalQuotient _ (expansionSheaf _ I J)) = 0) (x : T) :
    SmoothAt (projectiveBundle.projection _
        (expansionSheaf (Spec (CommRingCat.of (NodeAlgebra A (a * b)))) I J) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (NodeAlgebra A (a * b))))) (z x) := by
  let R := NodeAlgebra A (a * b)
  let L := nodeRelationSubmodule A a b
  obtain ⟨c, hc⟩ := nodeExpansionModule_secondGenerator A a b _ _ hI hJ
  obtain ⟨j, hj, hp, hcov, hv⟩ := expansionSheaf_specCharts_vanishing I J c
  have h := congrArg (Submodule.map L.mkQ) (Pi.basisFun R (Fin 2)).span_eq
  rw [Fin.range_fin_two, Pi.basisFun_apply, Pi.basisFun_apply, Submodule.map_span,
    Set.image_pair, Submodule.map_top, Submodule.range_mkQ] at h
  have key (s : (Fin 2 → R) ⧸ L) (d : A)
      (e : (SymmetricAlgebra R ((Fin 2 → R) ⧸ L) ⧸
        Ideal.span {SymmetricAlgebra.ι R _ s - 1}) ≃ₐ[A] NodeAlgebra A d)
      (he : e (Ideal.Quotient.mk _ (SymmetricAlgebra.ι R _
        (L.mkQ (Pi.single 0 1) + L.mkQ (Pi.single 1 1)))) = 1 - NodeAlgebra.coord d 1)
      (hx : z x ∈ Set.range (j s)) :
      SmoothAt (projectiveBundle.projection _ (expansionSheaf _ I J) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A R))) (z x) := by
    obtain ⟨y, hy⟩ := hx
    have h1 := hv z hz x s y hy (Submodule.subtype _)
    rw [hc, map_neg, map_neg, neg_mem_iff] at h1
    have := hj s
    rw [← hy]
    apply (smoothAt_comp_iff_of_etale (j s) _ y).mp
    rw [← Category.assoc, hp, ← Spec.map_comp]
    let E := Spec.map (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom)
    have hE : IsIso E := by
      have : IsIso (CommRingCat.ofHom e.symm.toRingEquiv.toRingHom) :=
        e.symm.toRingEquiv.toCommRingCatIso.isIso_hom
      infer_instance
    have hw : CommRingCat.ofHom (algebraMap A R) ≫ CommRingCat.ofHom (algebraMap R
        (SymmetricAlgebra R ((Fin 2 → R) ⧸ L) ⧸ Ideal.span {SymmetricAlgebra.ι R _ s - 1})) =
        CommRingCat.ofHom (algebraMap A (NodeAlgebra A d)) ≫
          CommRingCat.ofHom e.symm.toRingEquiv.toRingHom := by
      ext r
      exact ((e.symm.commutes r).trans (IsScalarTower.algebraMap_apply A R _ r)).symm
    rw [hw, Spec.map_comp]
    apply smoothAt_comp_of_etale
    apply nodeAlgebra_smoothAt_of_coord d 1
    intro h2
    have h3 : e.symm (NodeAlgebra.coord d 1) ∈ y.asIdeal := h2
    have h4 : e.symm (1 - NodeAlgebra.coord d 1) ∈ y.asIdeal := by
      rw [← he, e.symm_apply_apply]
      exact h1
    apply y.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have h5 := add_mem h4 h3
    rwa [← map_add, sub_add_cancel, map_one] at h5
  obtain ⟨e, _, _, h0, h1⟩ := twoGeneratorNode_chartZero A a b
  obtain ⟨f, _, _, h0', h1'⟩ := twoGeneratorNode_chartOne A a b
  rcases hcov _ _ h (z x) with hx | hx
  · refine key _ a e ?_ hx
    rw [map_add, map_add, map_add]
    refine (congrArg₂ (· + ·) h0 h1).trans ?_
    rw [sub_eq_add_neg]
  · refine key _ b f ?_ hx
    rw [map_add, map_add, map_add]
    refine (congrArg₂ (· + ·) h0' h1').trans ?_
    rw [sub_eq_add_neg, add_comm]

end HodgeAtoms.Stack
