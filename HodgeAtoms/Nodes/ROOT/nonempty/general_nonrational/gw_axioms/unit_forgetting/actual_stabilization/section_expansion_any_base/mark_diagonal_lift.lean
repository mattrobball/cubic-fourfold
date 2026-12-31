module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_dual_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.bundle_lift_killing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_zero_iso

public section

open CategoryTheory Limits MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- On a chart where the two divisors coincide, the difference quotient lifts
the chart away from the two coordinate sections. -/
theorem expansionSheaf_diagonalLift {X U T : Scheme.{u}} (a : T ⟶ U) (b : U ⟶ X) [Flat b]
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hI : (I.comap b).IsEffectiveCartier) (hJ : (J.comap b).IsEffectiveCartier)
    (M : T.IdealSheafData) (hM : M.IsEffectiveCartier)
    (hi : I.comap (a ≫ b) = M) (hj : J.comap (a ≫ b) = M) :
    let p := projectiveBundle.projection X (expansionSheaf X I J)
    let q := cokernel.π (expansionSheafMap X I J) ≫ eqToHom (expansionSheaf_def X I J).symm
    let u := projectiveBundle.universalQuotient X (expansionSheaf X I J)
    ∃ l : T ⟶ projectiveBundle X (expansionSheaf X I J), l ≫ p = a ≫ b ∧
      ∀ {Z : Scheme.{u}} (t : Z ⟶ projectiveBundle X (expansionSheaf X I J)),
        ((Scheme.Modules.pullback t).map ((Scheme.Modules.pullback p).map (biprod.inl ≫ q) ≫ u) = 0 ∨
          (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback p).map (biprod.inr ≫ q) ≫ u) = 0) →
        Disjoint (Set.range t) (Set.range l) := by
  obtain ⟨e, he⟩ := idealDualSection_composite a b I hI M hM hi
  obtain ⟨d, hd⟩ := idealDualSection_composite a b J hJ M hM hj
  let L := hM.toInvertibleSheaf.dual
  have heq : (ihom (C := T.Modules) M.sheaf).obj (Scheme.Modules.unit T) = L.obj := by
    dsimp only [L]
    rw [InvertibleSheaf.dual_obj, hM.toInvertibleSheaf_obj]
    rfl
  obtain ⟨q, hq, hl, hr⟩ := expansionSheaf_diagonalQuotient (a ≫ b) I J L
    (e ≪≫ eqToIso heq) (d ≪≫ eqToIso heq) (by
      rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← Category.assoc, he, hd])
  let F : QuasicoherentSheaf X := ⟨expansionSheaf X I J, inferInstance⟩
  have : F.obj.IsQuasicoherent := F.property
  obtain ⟨l, hp, h⟩ := projectiveBundle_lift_killing (a ≫ b) F L q
  let c := cokernel.π (expansionSheafMap X I J) ≫ eqToHom (expansionSheaf_def X I J).symm
  refine ⟨l, hp, ?_⟩
  intro Z t ht
  rcases ht with ht | ht
  · exact disjoint_of_zero_isIso_pullbacks (projectiveBundle.twistingSheaf X F.obj 1) _
      t l ht ((h (biprod.inl ≫ c)).2 hl)
  · exact disjoint_of_zero_isIso_pullbacks (projectiveBundle.twistingSheaf X F.obj 1) _
      t l ht ((h (biprod.inr ≫ c)).2 hr)

end HodgeAtoms.Stack
