module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Construction of `conormalSquareMap`: it is the pullback along `h` of the identification
`I/I² ≅ i^* I`, the comparisons `h^* i^* ≅ (h ≫ i)^* = (i' ≫ q)^* ≅ i'^* q^*`, the pullback along
`i'` of a map `Φ : q^* I ⟶ I'` lying over the unit comparison `q^* 𝒪 ≅ 𝒪`, and the inverse
identification `i'^* I' ≅ I'/I'²`. -/
theorem conormalSquareMap_spec {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i) :
    ∃ Φ : (Scheme.Modules.pullback q).obj i.ker.sheaf ⟶ i'.ker.sheaf,
      Φ ≫ i'.ker.sheafι =
          (Scheme.Modules.pullback q).map i.ker.sheafι ≫
            (Scheme.Modules.pullbackObjUnitIso q).hom ∧
      conormalSquareMap comm =
        (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.hom ≫
          (Scheme.Modules.pullbackComp h i).hom.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackCongr comm.symm).hom.app i.ker.sheaf ≫
          (Scheme.Modules.pullbackComp i' q).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback i').map Φ ≫ i'.conormalObjIsoPullbackKer.inv := by
  have hle : i.ker.comap q ≤ i'.ker := by
    rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, comm]
    exact h.le_ker_comp i
  have hmem : ∀ (W : P'.Opens) (s : Γ((i.ker.comap q).sheaf, W)),
      Scheme.Modules.Hom.app (i.ker.comap q).sheafι W s ∈ i'.ker.sections W := by
    intro W s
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
  let incl : (i.ker.comap q).sheaf ⟶ i'.ker.sheaf :=
    i'.ker.sheafLift (i.ker.comap q).sheafι hmem
  refine ⟨i.ker.pullbackSheafHom q ≫ incl, ?_, ?_⟩
  · have h1 : incl ≫ i'.ker.sheafι = (i.ker.comap q).sheafι :=
      Scheme.IdealSheafData.sheafLift_ι _ _ _
    refine (Category.assoc _ _ _).trans ?_
    rw [h1]
    exact Scheme.IdealSheafData.pullbackSheafHom_sheafι _ _
  · rfl

end HodgeAtoms.Stack
