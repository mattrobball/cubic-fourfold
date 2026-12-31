module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.frameExists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.regularChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- A regular closed immersion with conormal module locally free of rank `c` has, through every
point, an affine chart on which it is cut out by a weakly regular sequence of length `c`, with the
ordered frame of the conormal determinant and a frame of a given line bundle on the target. -/
theorem IsRegularClosedImmersion.exists_orderedChart
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i] (hr : IsRegularClosedImmersion i) (c : ℕ)
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (T : P.Modules) [TauCeti.SheafOfModules.IsInvertible (R := P.ringCatSheaf) T] (x : C) :
    ∃
          (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ P)
          (_ : IsOpenImmersion a)
          (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
          (_ : Flat k) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
          (eI : (pullback a).obj i.ker.sheaf
            ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
          (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj)
            ≅ 𝟙_ _)
          (t : (pullback a).obj T ≅ tilde (ModuleCat.of A A)),
          RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) ∧
          IsOrderedConormalDeterminant i r a k sq eI eE ∧
          ∃ y, k y = x := by
  classical
  obtain ⟨A, r, a, ha, k, hk, sq, t, hwr, y, hy⟩ :=
    IsRegularClosedImmersion.exists_regularChart i hr c rank T x
  obtain ⟨eI, eE, hdet⟩ :=
    HodgeAtoms.IsOrderedConormalDeterminant.exists_frame i (A := A) r a k sq hwr
  exact ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hwr, hdet, y, hy⟩

end HodgeAtoms
