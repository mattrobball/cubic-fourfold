module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Sheaves.Cech.Basic

@[expose] public section
open CategoryTheory TopologicalSpace CategoryTheory.Limits
universe u v w
namespace HodgeAtoms
/-- For a sheaf and an open cover, the Čech augmentation is a quasi-isomorphism in degree zero. -/
@[blueprint "sheaf_cech_augmentation_degree_zero"]
theorem sheafCechAugmentationDegreeZero
    (X : TopCat.{u}) (A : Type v) (U : A → Opens X) (hU : IsOpenCover U)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{max v w}) :
    QuasiIsoAt (TauCeti.CategoryTheory.cechAugmentation U isTerminalTop F.obj) 0 := by
  exact TauCeti.Topology.quasiIsoAt_cechAugmentation_zero_of_iSup_eq_top U
    (by simpa [IsOpenCover] using hU) F
end HodgeAtoms
