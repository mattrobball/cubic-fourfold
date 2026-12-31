module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso.api

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false


private theorem restrictIso_naturality {C D E F : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F]
    (i : C ⥤ D) (h : E ⥤ F) (p a : C ⥤ E) (p' a' : D ⥤ F)
    (s : i ⋙ p' ≅ p ⋙ h) (t : i ⋙ a' ≅ a ⋙ h)
    {M N : C} (d : M ⟶ N) (x : p.obj M ≅ a.obj M) (y : p.obj N ≅ a.obj N)
    (hd : p.map d ≫ y.hom = x.hom ≫ a.map d) :
    p'.map (i.map d) ≫ (s.app N ≪≫ h.mapIso y ≪≫ (t.app N).symm).hom =
      (s.app M ≪≫ h.mapIso x ≪≫ (t.app M).symm).hom ≫ a'.map (i.map d) := by
  have hs : p'.map (i.map d) ≫ s.hom.app N = s.hom.app M ≫ h.map (p.map d) :=
    s.hom.naturality d
  have ht : h.map (a.map d) ≫ t.inv.app N = t.inv.app M ≫ a'.map (i.map d) :=
    t.inv.naturality d
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Category.assoc]
  have hh := congrArg (fun f => h.map f) hd
  rw [Functor.map_comp, Functor.map_comp] at hh
  rw [reassoc_of% hs, reassoc_of% hh, ht]

/-- Restricting the two endpoint linearizations preserves equivariance of a module map. -/
theorem fixedModuleDescentIso_naturality
    {F X TF TX : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (h : StackInGroupoids.Hom TF TX)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    {M N : DifferentialStackModules X} (d : M ⟶ N)
    (x : (dmModulePullback p hX hTX).obj M ≅ (dmModulePullback a hX hTX).obj M)
    (y : (dmModulePullback p hX hTX).obj N ≅ (dmModulePullback a hX hTX).obj N)
    (hd : (dmModulePullback p hX hTX).map d ≫ y.hom =
      x.hom ≫ (dmModulePullback a hX hTX).map d) :
    (dmModulePullback p' hF hTF).map ((dmModulePullback i hX hF).map d) ≫
        (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF N y).hom =
      (fixedModuleDescentIso i h p a p' a' before after hX hF hTX hTF M x).hom ≫
        (dmModulePullback a' hF hTF).map ((dmModulePullback i hX hF).map d) := by
  rw [fixedModuleDescentIso_def, fixedModuleDescentIso_def]
  exact restrictIso_naturality (dmModulePullback i hX hF) (dmModulePullback h hTX hTF)
    (dmModulePullback p hX hTX) (dmModulePullback a hX hTX)
    (dmModulePullback p' hF hTF) (dmModulePullback a' hF hTF) _ _ d x y hd

end HodgeAtoms
