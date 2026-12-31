module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.smooth_curve_class_constancy
public import TauCeti.Topology.NoetherianSpace.ConnectedComponents
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Noetherian

@[expose] public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack

namespace HodgeAtoms

/-- The integral fiber class of a genus-zero marked map is constant on the complex points of
each Zariski connected component of a finite-type base. These components are finite in number
and clopen, and the class is locally constant in the analytic topology on the complex points. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.finite_type_class_constancy"]
theorem finiteTypeClassConstancy
    (Y T : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom]
    [IsProjective Y.hom] [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
    (n : ℕ) (ξ : MarkedMapObject Y.hom T.hom n) :
    Finite (ConnectedComponents T.left) ∧
      (∀ z : T.left, IsClopen (connectedComponent z)) ∧
      (∀ t t' : ComplexPoint T,
        connectedComponent t.underlying = connectedComponent t'.underlying →
          complexFiberClass Y T n ξ t = complexFiberClass Y T n ξ t') ∧
      IsLocallyConstant (complexFiberClass Y T n ξ) := by
  haveI : IsLocallyNoetherian T.left :=
    LocallyOfFiniteType.isLocallyNoetherian T.hom
  haveI : CompactSpace T.left :=
    QuasiCompact.compactSpace_of_compactSpace T.hom
  haveI : AlgebraicGeometry.IsNoetherian T.left := {}
  have hfinite : Finite (ConnectedComponents T.left) :=
    TauCeti.finite_connectedComponents_of_noetherianSpace
  have hclopen : ∀ z : T.left, IsClopen (connectedComponent z) :=
    fun z => isClopen_connectedComponent
  have hconst : ∀ t t' : ComplexPoint T,
      connectedComponent t.underlying = connectedComponent t'.underlying →
        complexFiberClass Y T n ξ t = complexFiberClass Y T n ξ t' := by
    have hunder : ∀ (A : Over (Spec (CommRingCat.of ℂ))) (z : ComplexPoint A),
        z.underlying = z.left (⊥ : PrimeSpectrum ℂ) := by
      intro A z
      have hclosed : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) :=
        Subsingleton.elim _ _
      change z.left (IsLocalRing.closedPoint ℂ) = z.left (⊥ : PrimeSpectrum ℂ)
      rw [hclosed]
    haveI : IrreducibleSpace Y.left :=
      ((isIntegral_iff_irreducibleSpace_and_isReduced Y.left).mp inferInstance).1
    haveI : ConnectedSpace Y.left := inferInstance
    have hstep : ∀ (B : Over (Spec (CommRingCat.of ℂ)))
        [LocallyOfFiniteType B.hom] [QuasiCompact B.hom] [AlgebraicGeometry.IsIntegral B.left]
        [SmoothOfRelativeDimension 1 B.hom] (h : B ⟶ T)
        (a b : ComplexPoint B),
        complexFiberClass Y T n ξ (a ≫ h) = complexFiberClass Y T n ξ (b ≫ h) := by
      intro B _ _ _ _ h a b
      have hpull_a := complexFiberClass_pullback Y T B n h ξ a
      have hpull_b := complexFiberClass_pullback Y T B n h ξ b
      have hsmooth :=
        (smooth_curve_class_constancy Y B n ((markedMapPull Y.hom n h).obj ξ)).2 a b
      rw [← hpull_a, hsmooth, hpull_b]
    have hpoint_ext {A : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType A.hom]
        (u v : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ A)
        (huv : u.left (⊥ : PrimeSpectrum ℂ) = v.left (⊥ : PrimeSpectrum ℂ)) : u = v := by
      apply Over.OverMorphism.ext
      exact AlgebraicGeometry.ext_of_apply_closedPoint_eq A.hom
        (by exact u.w) (by exact v.w) (by
          have hcp : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) :=
            Subsingleton.elim _ _
          simpa only [hcp] using huv)
    have hchain : ∀ {p q : T.left}, ConnectedCurveChain.CurveChain T p q →
        ∀ (x : ComplexPoint T), x.underlying = p →
          ∃ (z : ComplexPoint T), z.underlying = q ∧
            complexFiberClass Y T n ξ x = complexFiberClass Y T n ξ z := by
      intro p q hc
      induction hc with
      | curve B locallyFiniteType quasiCompact integral smooth map first last =>
          intro x hx
          haveI : LocallyOfFiniteType B.hom := locallyFiniteType
          haveI : QuasiCompact B.hom := quasiCompact
          haveI : AlgebraicGeometry.IsIntegral B.left := integral
          haveI : SmoothOfRelativeDimension 1 B.hom := smooth
          have hcomp_first : Point.underlying (first ≫ map) =
              map.left (first.left (⊥ : PrimeSpectrum ℂ)) := by
            rw [show Point.underlying (first ≫ map) = map.left (Point.underlying first) from
              Point.underlying_map map first, hunder B first]
          have hcomp_last : Point.underlying (last ≫ map) =
              map.left (last.left (⊥ : PrimeSpectrum ℂ)) := by
            rw [show Point.underlying (last ≫ map) = map.left (Point.underlying last) from
              Point.underlying_map map last, hunder B last]
          have hleft : x.left (⊥ : PrimeSpectrum ℂ) =
              (first ≫ map).left (⊥ : PrimeSpectrum ℂ) := by
            rw [← hunder T x, ← hunder T (first ≫ map)]
            exact hx.trans hcomp_first.symm
          have hxe : x = first ≫ map := hpoint_ext x (first ≫ map) hleft
          refine ⟨last ≫ map, hcomp_last, ?_⟩
          rw [hxe]
          exact hstep B map first last
      | trans _ _ ih1 ih2 =>
          intro x hx
          obtain ⟨z, hz, h1⟩ := ih1 x hx
          obtain ⟨w, hw, h2⟩ := ih2 z hz
          exact ⟨w, hw, h1.trans h2⟩
    intro t t' hcomp
    have hconn : connectedComponent (t.left (⊥ : PrimeSpectrum ℂ)) =
        connectedComponent (t'.left (⊥ : PrimeSpectrum ℂ)) := by
      rw [← hunder T t, ← hunder T t']
      exact hcomp
    have hc := ConnectedCurveChain.curveChain_of_connectedComponent T t t' hconn
    obtain ⟨z, hz, hze⟩ := hchain hc t (hunder T t)
    have hz_eq : z = t' := hpoint_ext z t' ((hunder T z).symm.trans hz)
    rw [hz_eq] at hze
    exact hze
  have hlocal : IsLocallyConstant (complexFiberClass Y T n ξ) := by
    rw [IsLocallyConstant.iff_exists_open]
    intro t
    refine ⟨Point.overOpen ⟨connectedComponent t.underlying, (hclopen t.underlying).isOpen⟩,
      Point.isOpen_overOpen _, ?_, ?_⟩
    · exact mem_connectedComponent
    · intro t' ht'
      exact hconst t' t (connectedComponent_eq_iff_mem.mpr ht')
  exact ⟨hfinite, hclopen, hconst, hlocal⟩

end HodgeAtoms
