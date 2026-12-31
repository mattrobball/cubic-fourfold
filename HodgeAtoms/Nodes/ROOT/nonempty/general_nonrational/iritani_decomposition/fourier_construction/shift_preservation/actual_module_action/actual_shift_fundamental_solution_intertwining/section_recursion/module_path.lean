module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.test_square
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

theorem seidelModulePath {X G M Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hG : IsDeligneMumford G)
    (hM : IsDeligneMumford M) (hY : IsDeligneMumford Y)
    (a : StackInGroupoids.Hom X G) (b : StackInGroupoids.Hom G M) (f : StackInGroupoids.Hom M Y)
    {i : StackInGroupoids.Hom G Y} {j : StackInGroupoids.Hom X Y}
    (hi : i = b.vcomp f) (hj : j = a.vcomp i) (e : j = (a.vcomp b).vcomp f)
    {A : DifferentialStackModules Y} {B : DifferentialStackModules M}
    (d : (dmModulePullback f hY hM).obj A ⟶ B) :
    (dmModulePullbackCongr hY hX hj).hom.app A ≫
      (dmModulePullbackComp a i hX hG hY).inv.app A ≫
      (dmModulePullback a hG hX).map ((dmModulePullbackCongr hY hG hi).hom.app A ≫
        (dmModulePullbackComp b f hG hM hY).inv.app A ≫ (dmModulePullback b hM hG).map d) ≫
      (dmModulePullbackComp a b hX hG hM).hom.app B =
    (dmModulePullbackCongr hY hX e).hom.app A ≫
      (dmModulePullbackComp (a.vcomp b) f hX hM hY).inv.app A ≫
      (dmModulePullback (a.vcomp b) hM hX).map d := by
  subst hi
  subst hj
  let P := dmModulePullback a hG hX
  let Q := dmModulePullback b hM hG
  let U := dmModulePullbackComp a b hX hG hM
  let V := dmModulePullbackComp b f hG hM hY
  let W := dmModulePullbackComp a (b.vcomp f) hX hG hY
  let J := dmModulePullbackComp (a.vcomp b) f hX hM hY
  let K := dmModulePullbackCongr hY hX e.symm
  have he : dmModulePullbackCongr hY hX e = K.symm := by
    have aux {i j : StackInGroupoids.Hom X Y} (h : i = j) :
        dmModulePullbackCongr hY hX h = (dmModulePullbackCongr hY hX h.symm).symm := by
      subst j
      rw [dmModulePullbackCongr_def]
      rfl
    exact aux e
  have hh := dmModulePullbackComp_assoc a b f hX hG hM hY e.symm A
  have hn : P.map (Q.map d) ≫ U.hom.app B =
      U.hom.app _ ≫ (dmModulePullback (a.vcomp b) hM hX).map d := U.hom.naturality d
  rw [he, dmModulePullbackCongr_def, dmModulePullbackCongr_def]
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  apply (cancel_epi (P.map (V.hom.app A) ≫ W.hom.app A)).mp
  rw [Category.assoc, Iso.hom_inv_id_app_assoc W, ← Category.assoc (P.map (V.hom.app A)),
    ← P.map_comp, Iso.hom_inv_id_app_assoc V, hn, hh]
  rw [Category.assoc, Category.assoc, Iso.symm_hom, Iso.hom_inv_id_app_assoc K, Iso.hom_inv_id_app_assoc J]
end HodgeAtoms
