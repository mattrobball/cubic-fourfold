module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
namespace HodgeAtoms
universe u

/-- Cancel the comparison at each end of the expanded cocycle. -/
theorem orbitCocycleComponent {Z : Type*} [Category Z]
    {B C D E F G H I J K L N : Z}
    (s : B ≅ C) (t : D ≅ E) (m : B ⟶ D)
    (p : F ≅ G) (q : H ≅ I) (d : F ⟶ H)
    (y : J ≅ K) (z : L ≅ N) (r : J ⟶ L)
    (α : C ⟶ G) (β : I ⟶ K) (γ : E ⟶ N)
    (h : s.inv ≫ m ≫ t.hom ≫ γ =
      (α ≫ p.inv ≫ d ≫ q.hom) ≫ β ≫ y.inv ≫ r ≫ z.hom) :
    m ≫ (t.hom ≫ γ ≫ z.inv) = (s.hom ≫ α ≫ p.inv) ≫ d ≫ (q.hom ≫ β ≫ y.inv) ≫ r := by
  apply (cancel_epi s.inv).mp
  apply (cancel_mono z.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  simpa only [Category.assoc] using h

set_option backward.isDefEq.respectTransparency false in
/-- Express the cocycle of one linearization directly in terms of
the comparison isomorphisms for the action faces. -/
theorem orbitCocycleFaces
    {X P R : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hR : IsDeligneMumford R)
    (a q : StackInGroupoids.Hom P X) (m b rr : StackInGroupoids.Hom R P)
    (hmq : Pseudofunctor.StrongTrans.vcomp m q = Pseudofunctor.StrongTrans.vcomp rr q)
    (hmul : Pseudofunctor.StrongTrans.vcomp m a = Pseudofunctor.StrongTrans.vcomp b a)
    (hba : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr a)
    (H : SheafOfModules.{u+1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (lin : (dmModulePullback q hX hP).obj H ≅ (dmModulePullback a hX hP).obj H)
    (hexp :
      (dmModulePullbackComp m a hR hP hX).inv.app H ≫
        (dmModulePullback m hP hR).map lin.inv ≫
        (dmModulePullbackComp m q hR hP hX).hom.app H ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hmq) =
      (eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hmul) ≫
          (dmModulePullbackComp b a hR hP hX).inv.app H ≫
          (dmModulePullback b hP hR).map lin.inv ≫
          (dmModulePullbackComp b q hR hP hX).hom.app H) ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX hR).obj H) hba) ≫
        ((dmModulePullbackComp rr a hR hP hX).inv.app H ≫
          (dmModulePullback rr hP hR).map lin.inv ≫
          (dmModulePullbackComp rr q hR hP hX).hom.app H)) :
    let M := dmModulePullback m hP hR
    let D := dmModulePullback b hP hR
    let R' := dmModulePullback rr hP hR
    let γ := dmModulePullbackComp m q hR hP hX ≪≫
      dmModulePullbackCongr hX hR hmq ≪≫ (dmModulePullbackComp rr q hR hP hX).symm
    let δ := dmModulePullbackComp b q hR hP hX ≪≫
      dmModulePullbackCongr hX hR hba ≪≫ (dmModulePullbackComp rr a hR hP hX).symm
    let e := dmModulePullbackComp m a hR hP hX ≪≫
      dmModulePullbackCongr hX hR hmul ≪≫ (dmModulePullbackComp b a hR hP hX).symm
    M.map lin.inv ≫ γ.hom.app H =
      e.hom.app H ≫ D.map lin.inv ≫ δ.hom.app H ≫ R'.map lin.inv := by
  intro M D R' γ δ e
  dsimp only [γ, δ, e, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom]
  simp only [dmModulePullbackCongr_hom_app]
  exact orbitCocycleComponent
    ((dmModulePullbackComp m a hR hP hX).app H)
    ((dmModulePullbackComp m q hR hP hX).app H) (M.map lin.inv)
    ((dmModulePullbackComp b a hR hP hX).app H)
    ((dmModulePullbackComp b q hR hP hX).app H) (D.map lin.inv)
    ((dmModulePullbackComp rr a hR hP hX).app H)
    ((dmModulePullbackComp rr q hR hP hX).app H) (R'.map lin.inv)
    _ _ _ hexp

end HodgeAtoms
