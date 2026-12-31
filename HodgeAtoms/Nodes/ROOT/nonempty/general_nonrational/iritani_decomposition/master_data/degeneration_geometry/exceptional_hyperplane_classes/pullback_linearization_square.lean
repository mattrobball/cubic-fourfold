module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.pullback_transports
public section

open AlgebraicGeometry CategoryTheory Scheme.Modules

namespace HodgeAtoms

/-- Compare a pushed morphism with the pullback of its rebracketing on the
other side of a commuting square. -/
theorem pullbackLinearizationSquare {X Y P V W : Scheme}
    (j : Y ⟶ X) (k : W ⟶ V) (f : V ⟶ P) (a q : P ⟶ X)
    (s t : W ⟶ Y) (g : W ⟶ P) (hg : g = k ≫ f)
    (ha : s ≫ j = g ≫ a) (hq : g ≫ q = t ≫ j)
    (sa : CommSq s k j (f ≫ a)) (sq : CommSq t k j (f ≫ q))
    (E : X.Modules) (φ : (pullback a).obj E ⟶ (pullback q).obj E)
    (ψ : (pullback s).obj ((pullback j).obj E) ⟶ (pullback t).obj ((pullback j).obj E))
    (hψ : ψ = (pullbackComp s j).hom.app E ≫
      (pullbackCongr ha).hom.app E ≫ (pullbackComp g a).inv.app E ≫
      (pullback g).map φ ≫ (pullbackComp g q).hom.app E ≫
      (pullbackCongr hq).hom.app E ≫ (pullbackComp t j).inv.app E) :
    ψ ≫ (pullbackCompIsoOfCommSq sq).hom.app E =
      (pullbackCompIsoOfCommSq sa).hom.app E ≫
        (pullback k).map ((pullbackComp f a).inv.app E ≫
          (pullback f).map φ ≫ (pullbackComp f q).hom.app E) := by
  subst g
  rw [hψ, reassoc_of% pullbackMidRebracket k f a q E φ]
  simp only [pullbackCompIsoOfCommSq_hom_app, Category.assoc,
    Iso.inv_hom_id_app_assoc, pullbackCongr, eqToIso.hom, eqToHom_app,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
    Iso.hom_inv_id_app, Functor.comp_obj]

end HodgeAtoms
