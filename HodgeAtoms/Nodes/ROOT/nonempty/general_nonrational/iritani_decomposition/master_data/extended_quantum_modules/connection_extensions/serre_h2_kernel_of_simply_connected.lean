module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Homotopy.SerreFibration.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Absolute
import TauCeti.Topology.Homotopy.SerreFibration.TotalSpace

public section

open AlgebraicTopology CategoryTheory

namespace HodgeAtoms

/-- In degree two the homology of a simply connected fibre surjects onto the
kernel of projection for a Serre fibration with simply connected base. -/
@[blueprint "serre_h2_kernel_of_simply_connected"]
theorem serreH2KernelOfSimplyConnected {E B : TopCat.{0}} {p : E ⟶ B}
    (hp : TauCeti.TopCat.serreFibrations p) (b : B)
    [SimplyConnectedSpace B] [SimplyConnectedSpace (p.fiber b)]
    (z : ↑(AlgebraicTopology.Singular.Homology ℤ E 2))
    (hz : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).map p).hom z = 0) :
    ∃ w : ↑(AlgebraicTopology.Singular.Homology ℤ (p.fiber b) 2),
      z = (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).map (p.fiberι b)).hom w := by
  haveI := TauCeti.TopCat.simplyConnectedSpace_of_mem_serreFibrations hp b
  obtain ⟨e⟩ := (inferInstance : Nonempty (p.fiber b))
  have hF : ∀ k < 0 + 2, Subsingleton (HomotopyGroup (Fin k) (p.fiber b) e) :=
    fun _ => TauCeti.subsingleton_homotopyGroup_of_lt_two e
  have hE : ∀ k < 0 + 2, Subsingleton (HomotopyGroup (Fin k) E e.val) :=
    fun _ => TauCeti.subsingleton_homotopyGroup_of_lt_two e.val
  have hB : ∀ k < 0 + 2, Subsingleton (HomotopyGroup (Fin k) B b) :=
    fun _ => TauCeti.subsingleton_homotopyGroup_of_lt_two b
  obtain ⟨a, rfl⟩ := (HomotopyGroup.hurewiczAddEquiv hE).surjective z
  have hbase := HomotopyGroup.hurewiczAddEquiv_naturality hE hB p.hom
    (Set.mem_singleton_iff.mp e.property) a
  have ha := (HomotopyGroup.hurewiczAddEquiv hB).injective
    (hbase.symm.trans (hz.trans (map_zero _).symm))
  obtain ⟨c, hc⟩ := (TauCeti.TopCat.mem_range_homotopyGroupMap_fiberι_iff
    (e := e) (a := a.toMul) hp).2 (congrArg Additive.toMul ha)
  refine ⟨HomotopyGroup.hurewiczAddEquiv hF (Additive.ofMul c), ?_⟩
  have hinc := HomotopyGroup.hurewiczAddEquiv_naturality hF hE (p.fiberι b).hom
    (TopCat.Hom.fiberι_apply p b e) (Additive.ofMul c)
  exact (hinc.trans (congrArg (fun d => HomotopyGroup.hurewiczAddEquiv hE
    (Additive.ofMul d)) hc)).symm

end HodgeAtoms
