module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.module_path
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

theorem seidelModulePoint {W X G M Y : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hX : IsDeligneMumford X) (hG : IsDeligneMumford G)
    (hM : IsDeligneMumford M) (hY : IsDeligneMumford Y)
    (x : StackInGroupoids.Hom W X) (w : StackInGroupoids.Hom X G)
    (inc : StackInGroupoids.Hom G M) (f : StackInGroupoids.Hom M Y)
    {i : StackInGroupoids.Hom X Y} {j : StackInGroupoids.Hom W Y}
    (hi : w.vcomp (inc.vcomp f) = i) (hj : j = x.vcomp i)
    (e : j = (x.vcomp (w.vcomp inc)).vcomp f)
    {A : DifferentialStackModules Y} {B : DifferentialStackModules M}
    (d : (dmModulePullback f hY hM).obj A ⟶ B) :
    let H := dmModulePullback w hG hX
    let V := dmModulePullback x hX hW
    let ρ := ((dmModulePullbackComp w (inc.vcomp f) hX hG hY).app A ≪≫
      (dmModulePullbackCongr hY hX hi).app A).inv
    let δ := H.map ((dmModulePullbackComp inc f hG hM hY).inv.app A ≫
          (dmModulePullback inc hM hG).map d)
    (dmModulePullbackCongr hY hW hj).hom.app A ≫
      (dmModulePullbackComp x i hW hX hY).inv.app A ≫ V.map (ρ ≫ δ) ≫
      V.map ((dmModulePullbackComp w inc hX hG hM).hom.app B) ≫
      (dmModulePullbackComp x (w.vcomp inc) hW hX hM).hom.app B =
    (dmModulePullbackCongr hY hW e).hom.app A ≫
      (dmModulePullbackComp (x.vcomp (w.vcomp inc)) f hW hM hY).inv.app A ≫
      (dmModulePullback (x.vcomp (w.vcomp inc)) hM hW).map d := by
  intro H V ρ δ
  have hi' : i = (w.vcomp inc).vcomp f :=
    hi.symm.trans (strongTrans_vcomp_assoc w inc f).symm
  have h₁ := seidelModulePath hX hG hM hY w inc f rfl hi.symm hi' d
  have h₂ := seidelModulePath hW hX hM hY x (w.vcomp inc) f hi' hj e d
  have aux {i j : StackInGroupoids.Hom X Y} (h : i = j) :
      dmModulePullbackCongr hY hX h.symm = (dmModulePullbackCongr hY hX h).symm := by
    subst j
    rw [dmModulePullbackCongr_def]
    rfl
  have hid : (dmModulePullbackCongr hY hG (rfl : inc.vcomp f = inc.vcomp f)).hom.app A =
      𝟙 _ := by rw [dmModulePullbackCongr_def]; rfl
  rw [hid, Category.id_comp, aux hi, Iso.symm_hom] at h₁
  dsimp only [ρ, δ, Iso.trans_inv, Iso.app_inv]
  rw [← Category.assoc (V.map _), ← V.map_comp, Category.assoc, Category.assoc, h₁]
  exact h₂
end HodgeAtoms
