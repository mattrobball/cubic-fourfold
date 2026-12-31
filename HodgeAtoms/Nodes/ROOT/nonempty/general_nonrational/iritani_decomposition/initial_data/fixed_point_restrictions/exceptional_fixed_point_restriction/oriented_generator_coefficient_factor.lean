module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.descended_objcomp_identification
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars

public section

namespace HodgeAtoms

open CategoryTheory Limits

universe w

variable {R S : Type w} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{w} R}
  {N : ModuleCat.{w} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N)

/-- The relative restrictScalars homology transport along `g` factors as the coefficient
map in `R`-modules along `g`, followed by the descended ObjComp homology identification
for restriction of scalars along `f`. -/
@[blueprint "oriented_generator_coefficient_factor"]
theorem restrictScalarsHomologyMap_eq_coefficientMap_descendedObjCompHomologyMap
    (P : TopPair.{w}) (d : ℕ) :
    (HomologicalComplex.homologyMap
        (SSetPair.restrictScalarsChainMap f g (TopPair.toSSetPair.obj P)) d ≫
      (((P.singularChainComplex N).sc d).mapHomologyIso
        (ModuleCat.restrictScalars f)).hom) =
    P.singularHomologyCoefficientMap g d ≫
      descendedObjCompHomologyMap (F := ModuleCat.restrictScalars f) (R := N) P d := by
  let Q := TopPair.toSSetPair.obj P
  have hnat : ((SSet.chainComplexFunctor.{w} (ModuleCat R)).map g).app Q.right ≫
      Q.chainComplexπ ((ModuleCat.restrictScalars f).obj N) =
      Q.chainComplexπ M ≫ ((SSetPair.chainComplexFunctor.{w} (ModuleCat R)).map g).app Q := by
    exact congrArg (fun η ↦ η.app Q) ((SSetPair.chainComplexFunctorπ.{w} (ModuleCat R)).naturality g)
  have hchain : SSetPair.restrictScalarsChainMap f g Q =
      ((SSetPair.chainComplexFunctor.{w} (ModuleCat R)).map g).app Q ≫
        descendedObjCompInvChainMap (F := ModuleCat.restrictScalars f) (R := N) P := by
    apply (cancel_epi (Q.chainComplexπ M)).1
    rw [SSetPair.chainComplexπ_restrictScalarsChainMap,
      SSet.restrictScalarsChainMap_def]
    calc
      _ = ((SSet.chainComplexFunctor.{w} (ModuleCat R)).map g).app Q.right ≫
          (Q.chainComplexπ ((ModuleCat.restrictScalars f).obj N) ≫
            descendedObjCompInvChainMap (F := ModuleCat.restrictScalars f) (R := N) P) := by
        rw [descendedObjCompInvChainMap_spec, Category.assoc]
      _ = (Q.chainComplexπ M ≫
          ((SSetPair.chainComplexFunctor.{w} (ModuleCat R)).map g).app Q) ≫
            descendedObjCompInvChainMap (F := ModuleCat.restrictScalars f) (R := N) P := by
        rw [← Category.assoc, hnat]
      _ = _ := by rw [Category.assoc]
  rw [descendedObjCompHomologyMap_def, TopPair.singularHomologyCoefficientMap_def,
    ← Category.assoc, ← HomologicalComplex.homologyMap_comp, ← hchain]

end HodgeAtoms
