module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.changePoints

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- A map of quasi-coherent arrows over a map of charts gives the commuting square
of its underlying module maps. -/
theorem conormalChange_comm {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (f : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
    (k : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    (w : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d')
    (hf : w.left.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ f)
    (hk : w.right.hom = (QuasicoherentSheaf.pullbackCompιIso h).hom.app H ≫ k) :
    (Scheme.Modules.pullback h).map d.hom ≫ k = f ≫ d'.hom := by
  have b : ((QuasicoherentSheaf.pullback h).map d).hom ≫ w.right.hom =
      w.left.hom ≫ d'.hom := congrArg (fun z => z.hom) w.w.symm
  rw [hk, hf] at b
  have n : ((QuasicoherentSheaf.pullback h).map d).hom ≫
      (QuasicoherentSheaf.pullbackCompιIso h).hom.app H =
      (QuasicoherentSheaf.pullbackCompιIso h).hom.app E ≫ (Scheme.Modules.pullback h).map d.hom :=
    (QuasicoherentSheaf.pullbackCompιIso h).hom.naturality d
  rw [← Category.assoc, n, Category.assoc, Category.assoc] at b
  exact (cancel_epi ((QuasicoherentSheaf.pullbackCompιIso h).hom.app E)).mp b

end HodgeAtoms.Stack.CotangentLocal
