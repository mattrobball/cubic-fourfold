module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_cap_operator
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_unit
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

/-! The first Chern cap operator of the trivial invertible sheaf is zero. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.Chow

/-- The trivial invertible sheaf has zero `ChowGroup.chernCap`. -/
@[blueprint "first_chern_cap_operator.trivial"]
lemma ChowGroup.chernCap_trivial (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]
    [X.Over (Spec (CommRingCat.of k))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    {n : ℤ} (β : ChowGroup X (n + 1)) :
    haveI := (InvertibleSheaf.trivial X).property
    HodgeAtoms.Chow.ChowGroup.chernCap k (InvertibleSheaf.trivial X).obj (n := n) β = 0 := by
  classical
  haveI := (InvertibleSheaf.trivial X).property
  haveI : SheafOfModules.isInvertible X (𝟙_ X.Modules) := inferInstance
  rw [HodgeAtoms.Chow.ChowGroup.chernCap_iso k (InvertibleSheaf.trivial X).obj
        (𝟙_ X.Modules) (InvertibleSheaf.trivialObjIsoUnit X)]
  obtain ⟨γ, rfl⟩ := cycleClass_surjective β
  rw [HodgeAtoms.Chow.ChowGroup.chernCap_cycleClass]
  have h : HodgeAtoms.Chow.cyclesChernCap k (𝟙_ X.Modules) (n := n) = 0 :=
    HodgeAtoms.Chow.cyclesChernCap_unit k (n := n)
  rw [h]
  rfl

end HodgeAtoms.Chow
