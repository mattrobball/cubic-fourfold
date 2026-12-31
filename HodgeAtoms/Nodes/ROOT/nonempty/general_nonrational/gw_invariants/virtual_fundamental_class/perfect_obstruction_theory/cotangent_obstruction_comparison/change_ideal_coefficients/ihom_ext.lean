module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.ihom_sections

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u

/-- Two morphisms of abelian sheaves into the internal Hom sheaf of `M` and `N` are equal if
their values on every section of `A` over every object, evaluated at the identity object of the
slice on every section of `M`, agree. -/
theorem ihomMap_ext_of_evaluation
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {R : Sheaf J CommRingCat.{u}}
    (M N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (A : Sheaf J AddCommGrpCat.{u})
    (f g : A ⟶ (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R)).obj
      ((ihom M).obj N))
    (h : ∀ (V : C) (D : A.obj.obj (op V)) (x : M.val.obj (op V)),
      ((SheafOfModules.ihomObjEquiv (R := R) M N V
          (f.hom.app (op V) D)).val.app (op (Over.mk (𝟙 V)))) x =
      ((SheafOfModules.ihomObjEquiv (R := R) M N V
          (g.hom.app (op V) D)).val.app (op (Over.mk (𝟙 V)))) x) :
    f = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext X
  obtain ⟨V⟩ := X
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro D
  apply ihomSection_ext_of_restrictions (R := R) M N (U := V)
  intro W g0 x
  have hf : ((ihom M).obj N).val.map g0.op (f.hom.app (op V) D) =
      f.hom.app (op W) (A.obj.map g0.op D) := by
    have hnat := (f.hom.naturality g0.op).symm
    exact congrArg (fun k => k D) hnat
  have hg : ((ihom M).obj N).val.map g0.op (g.hom.app (op V) D) =
      g.hom.app (op W) (A.obj.map g0.op D) := by
    have hnat := (g.hom.naturality g0.op).symm
    exact congrArg (fun k => k D) hnat
  rw [hf, hg]
  exact h W (A.obj.map g0.op D) x

end HodgeAtoms.Stack

