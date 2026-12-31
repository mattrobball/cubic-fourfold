module
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import StacksFrontier.AlgebraicGeometry.KerDetected.IdealComap

public section
open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Transport the local generators through the top section isomorphism. -/
theorem regularSpecialization_generatorOpen {X Y : Scheme.{0}} (i : X ⟶ Y)
    [IsClosedImmersion i] (U : Y.affineOpens) (rs : List Γ(Y, U))
    {c : ℕ} (hc : rs.length = c) (h : Ideal.ofList rs = i.ker.ideal U) :
    let V := (U : Y.Opens)
    letI : IsAffine V.toScheme := U.property
    ∃ v : Fin c → Γ(V.toScheme, ⊤), (i ∣_ V).ker.ideal ⟨⊤, isAffineOpen_top V.toScheme⟩ =
      Ideal.span (Set.range v) := by
  subst c
  intro V
  have : IsAffine V.toScheme := U.property
  let a := fun j : Fin rs.length => rs[j]
  refine ⟨V.topIso.inv.hom ∘ a, ?_⟩
  rw [← Scheme.Hom.ker_appTop_eq_ideal_ker,
    ← Stacks.AlgebraicGeometry.GoodDiagramKer.ker_morphismRestrict_appTop i U,
    ← h, Ideal.ofList_eq_span_range_getElem, Ideal.map_span, Set.range_comp]

end HodgeAtoms.Stack
