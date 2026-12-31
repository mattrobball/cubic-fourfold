module

public import TauCeti.AlgebraicGeometry.NormalCone.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import StacksFrontier.AlgebraicGeometry.DeRham.Gysin.GysinConormalRankZero
import StacksFrontier.AlgebraicGeometry.Perfect.GenericFreeCohomology

public section
open CategoryTheory Limits AlgebraicGeometry
open Stacks.RingedSpaceModuleAdjunction

namespace HodgeAtoms

/-- A closed immersion of finite presentation with zero TauCeti conormal
is open. Identify the two ideal sheaves by their kernel property. -/
theorem bigJFixed_conormal_open {F Z : Scheme.{0}} (k : F ⟶ Z)
    [IsClosedImmersion k] [LocallyOfFinitePresentation k]
    (h : IsZero k.conormal.obj) : IsOpenImmersion k := by
  let j := k.liftCoborder
  let a : Scheme.Modules.unit (k.coborderRange : Scheme) ⟶
      (Scheme.Modules.pushforward j).obj (SheafOfModules.unit F.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  have hz : j.ker.sheafι ≫ a = 0 := by
    refine Scheme.Modules.hom_ext _ _ fun U => ConcreteCategory.hom_ext _ _ fun t => ?_
    exact (Scheme.Hom.mem_ker_sections_iff j).mp (j.ker.sheafι_app_mem U t)
  have hi : IsLimit (KernelFork.ofι j.ker.sheafι hz) :=
    KernelFork.IsLimit.ofι _ _
      (fun φ hφ => j.ker.sheafLift φ fun U s =>
        (Scheme.Hom.mem_ker_sections_iff j).mpr
          (ConcreteCategory.congr_hom (congrArg (fun η => Scheme.Modules.Hom.app η U) hφ) s))
      (fun φ hφ => j.ker.sheafLift_ι _ _)
      (fun φ hφ m hm => by
        rw [← cancel_mono j.ker.sheafι, Scheme.IdealSheafData.sheafLift_ι]
        exact hm)
  let e : j.ker.sheaf ≅ Stacks.ClosedImmersion.idealSheaf j.toLRSHom.toShHom :=
    hi.conePointUniqueUpToIso (limit.isLimit (parallelPair a 0))
  rw [Scheme.Hom.conormal_obj] at h
  have hc : IsZero (Stacks.Conormal.conormalSheaf k) :=
    h.of_iso ((Scheme.Modules.pullback j).mapIso e).symm
  exact Stacks.Gysin.isOpenImmersion_of_conormalRank_zero k
    (Stacks.AlgebraicGeometry.isFiniteLocallyFreeOfRank_zero_of_isZero (Y := F) hc)

end HodgeAtoms
