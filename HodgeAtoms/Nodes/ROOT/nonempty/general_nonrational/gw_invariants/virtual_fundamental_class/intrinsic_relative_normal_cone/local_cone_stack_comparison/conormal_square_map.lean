module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Scheme.Modules in
/-- The pullback map on conormal sheaves for a commutative square of closed immersions. -/
@[blueprint "conormal_square_map"]
def conormalSquareMap {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i) :
    (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ i'.conormal.obj := by
  have hle : i.ker.comap q ≤ i'.ker := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, comm]
    exact h.le_ker_comp i
  let incl : (i.ker.comap q).sheaf ⟶ i'.ker.sheaf :=
    i'.ker.sheafLift (i.ker.comap q).sheafι fun W s => by
      let t : Γ(P', W) := Scheme.Modules.Hom.app (i.ker.comap q).sheafι W s
      have ht : (i.ker.comap q).subschemeι.app W t = 0 :=
        ((i.ker.comap q).mem_sections_iff).mp ((i.ker.comap q).sheafι_app_mem W s)
      change t ∈ i'.ker.sections W
      apply (i'.ker.mem_sections_iff).mpr
      have vanishes (f : i'.ker.subscheme ⟶ P')
          (hf : f = Scheme.IdealSheafData.inclusion hle ≫ (i.ker.comap q).subschemeι) :
          f.app W t = 0 := by
        subst f
        change (Scheme.IdealSheafData.inclusion hle).app _
          ((i.ker.comap q).subschemeι.app W t) = 0
        rw [ht, map_zero]
      exact vanishes _ (Scheme.IdealSheafData.inclusion_subschemeι hle).symm
  exact (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.hom ≫
    (pullbackComp h i).hom.app i.ker.sheaf ≫
    (pullbackCongr comm.symm).hom.app i.ker.sheaf ≫
    (pullbackComp i' q).inv.app i.ker.sheaf ≫
    (Scheme.Modules.pullback i').map (i.ker.pullbackSheafHom q ≫ incl) ≫
    i'.conormalObjIsoPullbackKer.inv

end HodgeAtoms.Stack
