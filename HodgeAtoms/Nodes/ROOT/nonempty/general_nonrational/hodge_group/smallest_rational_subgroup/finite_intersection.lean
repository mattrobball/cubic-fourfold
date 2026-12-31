module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme
public import Mathlib.Basic.Real.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.finite_intersection.rational_subgroup_intersection.closed_subgroup_pullback
public import Mathlib.CategoryTheory.Monoidal.Cartesian.GrpLimits
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.finite_intersection"]
theorem finite_intersection
    (H : Type*) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (P Q : TauCeti.ClosedSubgroupScheme
      (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)))
    (C : Set ((Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)).X))
    (hP : ∀ c ∈ C,
      ∃ p : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj P.val),
        p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow P.val) = c)
    (hQ : ∀ c ∈ C,
      ∃ q : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj Q.val),
        q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow Q.val) = c) :
    ∃ R : TauCeti.ClosedSubgroupScheme
        (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)),
      R.1 = Subobject.mk
        (pullback.fst P.1.arrow Q.1.arrow ≫ P.1.arrow) ∧
      ∀ c ∈ C,
        ∃ r : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
            (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
              (Subobject.underlying.obj R.val),
          r ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (Subobject.arrow R.val) = c := by
  haveI : IsClosedImmersion
      ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
        Over.forget (Spec (CommRingCat.of ℚ))).map P.1.arrow) :=
    (TauCeti.closedSubgroupMorphismProperty_iff _ P.1.arrow).1 P.property
  haveI : IsClosedImmersion
      ((Grp.forget (Over (Spec (CommRingCat.of ℚ))) ⋙
        Over.forget (Spec (CommRingCat.of ℚ))).map Q.1.arrow) :=
    (TauCeti.closedSubgroupMorphismProperty_iff _ Q.1.arrow).1 Q.property
  have hPB :=
    closed_subgroup_pullback
      (G := TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H))
      P.1.arrow Q.1.arrow
  haveI : IsClosedImmersion
      (pullback.fst P.1.arrow Q.1.arrow ≫ P.1.arrow).hom.hom.left := hPB.2.1
  let R := TauCeti.ClosedSubgroupScheme.mk
    (pullback.fst P.1.arrow Q.1.arrow ≫ P.1.arrow)
  refine ⟨R, TauCeti.ClosedSubgroupScheme.coe_mk _, ?_⟩
  intro c hc
  obtain ⟨p, hp⟩ := hP c hc
  obtain ⟨q, hq⟩ := hQ c hc
  have heq : p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map P.1.arrow
      = q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map Q.1.arrow := by
    rw [hp, hq]
  have hsq : IsPullback
      ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
        (pullback.fst P.1.arrow Q.1.arrow))
      ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
        (pullback.snd P.1.arrow Q.1.arrow))
      ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map P.1.arrow)
      ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map Q.1.arrow) :=
    (IsPullback.of_hasPullback P.1.arrow Q.1.arrow).map _
  let r₀ := hsq.lift p q heq
  have hr₀_fst : r₀ ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
      (pullback.fst P.1.arrow Q.1.arrow) = p := hsq.lift_fst p q heq
  have hr₀_arrowP : r₀ ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
      (pullback.fst P.1.arrow Q.1.arrow ≫ P.1.arrow) = c := by
    rw [Functor.map_comp, ← Category.assoc, hr₀_fst]
    exact hp
  refine ⟨r₀ ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
    (TauCeti.ClosedSubgroupScheme.mkIso
      (pullback.fst P.1.arrow Q.1.arrow ≫ P.1.arrow)).inv, ?_⟩
  rw [Category.assoc, ← Functor.map_comp,
    TauCeti.ClosedSubgroupScheme.mkIso_inv_comp_arrow]
  exact hr₀_arrowP
