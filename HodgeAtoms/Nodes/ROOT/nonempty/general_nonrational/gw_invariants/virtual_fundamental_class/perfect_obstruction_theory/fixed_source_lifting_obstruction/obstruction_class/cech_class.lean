module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_cochain_laws

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  {F : Sheaf J AddCommGrpCat.{w}} {ι : Type w}

/-- The class of the cocycle of local section differences in degree-one Čech cohomology. -/
@[blueprint "pseudo_torsor_cech_class"]
def sectionDifferenceCechClass
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    ((cechComplexFunctor U).obj F.obj).homology 1 :=
  let K := (cechComplexFunctor U).obj F.obj
  let δ := P.sectionDifferenceCechCochain U s
  let z := (AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm δ
  have hz : z ≫ K.d 1 2 = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    change K.d 1 2 (z.hom x) = 0
    have hδ : K.d 1 2 δ = 0 := (P.sectionDifferenceCechCochain_laws U s).1
    have hx : z.hom x = x.down • δ :=
      AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply (K.X 1) δ x
    rw [hx, map_zsmul, hδ, zsmul_zero]
  AddCommGrpCat.uliftZMultiplesAddEquiv _
    (K.liftCycles' z 2 (by rfl) hz ≫ K.homologyπ 1)

end HodgeAtoms.PseudoTorsor
