module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.iso
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.trivial
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.tensor_product
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap

/-! The first Chern cap operator of the a-th tensor power is a times that of the sheaf. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

universe u

namespace HodgeAtoms.Chow

/-- `ChowGroup.chernCap` of an `a`-th tensor power multiplies by `a`. -/
@[blueprint "first_chern_cap_operator.tensor_pow"]
lemma ChowGroup.chernCap_tensorPow (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    [X.Over (Spec (CommRingCat.of k))] [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k))]
    (M : InvertibleSheaf X) (a : ℕ) {n : ℤ} (β : ChowGroup X (n + 1)) :
    haveI := (TauCeti.tensorPow M a).property
    haveI := M.property
    HodgeAtoms.Chow.ChowGroup.chernCap k (TauCeti.tensorPow M a).obj (n := n) β =
      a • HodgeAtoms.Chow.ChowGroup.chernCap k M.obj (n := n) β := by
  induction a with
  | zero =>
    haveI := (InvertibleSheaf.trivial X).property
    haveI := (TauCeti.tensorPow M 0).property
    rw [← ChowGroup.chernCap_iso k (InvertibleSheaf.trivial X).obj (TauCeti.tensorPow M 0).obj
        ((SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.trivialIsoTensorUnit X)),
      zero_smul]
    exact ChowGroup.chernCap_trivial k β
  | succ m ih =>
    have : SheafOfModules.isInvertible X (TauCeti.tensorPow M m).obj := (TauCeti.tensorPow M m).property
    have : SheafOfModules.isInvertible X M.obj := M.property
    have : SheafOfModules.isInvertible X (InvertibleSheaf.tensorProduct M (TauCeti.tensorPow M m)).obj :=
      (InvertibleSheaf.tensorProduct M (TauCeti.tensorPow M m)).property
    rw [ChowGroup.chernCap_iso k (TauCeti.tensorPow M (m + 1)).obj (InvertibleSheaf.tensorProduct M (TauCeti.tensorPow M m)).obj
        ((SheafOfModules.isInvertible X).ι.mapIso (InvertibleSheaf.tensorProductIsoTensor M (TauCeti.tensorPow M m)).symm),
      ChowGroup.chernCap_tensorProduct k M (TauCeti.tensorPow M m) β, ih, succ_nsmul']

end HodgeAtoms.Chow
