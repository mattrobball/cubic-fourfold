module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  {F : Sheaf J AddCommGrpCat.{w}} {ι : Type w}

/-- The degree-one Čech class is the homology image of the cycle represented by the
section-difference cocycle. -/
theorem sectionDifferenceCechClass_apply
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    let K := (cechComplexFunctor U).obj F.obj
    let δ := P.sectionDifferenceCechCochain U s
    let z := (AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm δ
    let hz : z ≫ K.d 1 2 = 0 := by
      apply ConcreteCategory.hom_ext
      intro x
      change K.d 1 2 (z.hom x) = 0
      have hδ : K.d 1 2 δ = 0 := (P.sectionDifferenceCechCochain_laws U s).1
      have hx : z.hom x = x.down • δ :=
        AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply (K.X 1) δ x
      rw [hx, map_zsmul, hδ, zsmul_zero]
    P.sectionDifferenceCechClass U s =
      AddCommGrpCat.uliftZMultiplesAddEquiv _
        (K.liftCycles' z 2 (by rfl) hz ≫ K.homologyπ 1) := by
  rfl

end HodgeAtoms.PseudoTorsor
