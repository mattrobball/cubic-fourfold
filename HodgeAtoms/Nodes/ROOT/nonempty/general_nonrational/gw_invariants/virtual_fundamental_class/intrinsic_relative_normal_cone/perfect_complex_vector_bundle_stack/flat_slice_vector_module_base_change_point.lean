module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

/-- A comparison of module sections through pullback gives the corresponding
comparison of points in the total spaces. -/
@[blueprint "flat_slice_vector_module_base_change_point"]
theorem flatSliceVectorModuleBaseChangePoint
    {X Y : Scheme} (f : Y ⟶ X) (E : FiniteLocallyFreeSheaf X) {T : Over Y}
    (s : 𝟙_ T.left.Modules ⟶
      (Scheme.Modules.pullback T.hom).obj ((FiniteLocallyFreeSheaf.pullback f).obj E).obj)
    (s' : 𝟙_ ((Over.map f).obj T).left.Modules ⟶
      (Scheme.Modules.pullback ((Over.map f).obj T).hom).obj E.obj)
    (h : s' = s ≫
      eqToHom (congrArg (Scheme.Modules.pullback T.hom).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) ≫
      (Scheme.Modules.pullbackComp T.hom f).hom.app E.obj) :
    (totalSpaceHomEquiv E ((Over.map f).obj T)).symm s' =
      (Over.map f).map
        ((totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj E) T).symm s) ≫
        totalSpacePullbackFst f E := by
  rw [h]
  symm
  exact map_totalSpaceHomEquiv_symm_comp_totalSpacePullbackFst f E s

end HodgeAtoms.Stack
