module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A morphism of finite locally free sheaves whose dual is an epimorphism (as a morphism of
modules) is a monomorphism of modules. -/
theorem mono_of_dual_epi {S : Scheme.{u}} {X Y : FiniteLocallyFreeSheaf S}
    (f : X ⟶ Y) [Epi (FiniteLocallyFreeSheaf.dualFunctor.map f.op).hom] :
    Mono f.hom := by
  have hpre : Mono ((MonoidalClosed.pre (FiniteLocallyFreeSheaf.dualFunctor.map f.op).hom).app
      (𝟙_ S.Modules)) := inferInstance
  have hnat : f.hom ≫ (FiniteLocallyFreeSheaf.evalIso Y).hom.hom =
      (FiniteLocallyFreeSheaf.evalIso X).hom.hom ≫
        (MonoidalClosed.pre (FiniteLocallyFreeSheaf.dualFunctor.map f.op).hom).app
          (𝟙_ S.Modules) := by
    rw [FiniteLocallyFreeSheaf.evalIso_hom_hom, FiniteLocallyFreeSheaf.evalIso_hom_hom,
      FiniteLocallyFreeSheaf.dualFunctor_map_hom]
    exact TauCeti.doubleDualMap_naturality f.hom
  have hcomp : Mono (f.hom ≫ (FiniteLocallyFreeSheaf.evalIso Y).hom.hom) := by
    rw [hnat]
    exact mono_comp' (IsIso.mono_of_iso _) hpre
  exact mono_of_mono f.hom (FiniteLocallyFreeSheaf.evalIso Y).hom.hom

end HodgeAtoms.Stack
