module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients

public section

namespace HodgeAtoms

open CategoryTheory Limits

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  {F : C ⥤ D} [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology] {R : C}

/-- The descended inverse ObjComp chain map for a topological pair: the inverse of
`SSet.chainComplexFunctorObjCompMapIso F R` on the ambient simplicial set, descended to
relative chains through the cokernel presentation. -/
@[blueprint "descended_objcomp_chain_map"]
noncomputable def descendedObjCompInvChainMap (P : TopPair.{w}) :
    P.singularChainComplex (F.obj R) ⟶
      ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj (P.singularChainComplex R)) :=
  (TopPair.toSSetPair.obj P |>.isColimitCokernelCoforkChainComplex _).desc
    (CokernelCofork.ofπ
      ((SSet.chainComplexFunctorObjCompMapIso F R).inv.app
          (TopPair.toSSetPair.obj P).right ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((TopPair.toSSetPair.obj P).chainComplexπ R))
      (by
        have hnat := (SSet.chainComplexFunctorObjCompMapIso F R).inv.naturality
          (TopPair.toSSetPair.obj P).hom
        have h2 : SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom (F.obj R) ≫
            (SSet.chainComplexFunctorObjCompMapIso F R).inv.app
              (TopPair.toSSetPair.obj P).right =
            (SSet.chainComplexFunctorObjCompMapIso F R).inv.app
              (TopPair.toSSetPair.obj P).left ≫
            (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
              (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R) := hnat
        rw [← Category.assoc, h2, Category.assoc, ← Functor.map_comp,
          SSetPair.chainComplex_condition, Functor.map_zero, comp_zero]))

omit [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology] in
/-- The descended ObjComp chain map after the quotient map from ambient chains is the
ambient ObjComp inverse followed by the mapped quotient map. -/
theorem descendedObjCompInvChainMap_spec (P : TopPair.{w}) :
    (TopPair.toSSetPair.obj P).chainComplexπ (F.obj R) ≫
        descendedObjCompInvChainMap (F := F) (R := R) P =
      (SSet.chainComplexFunctorObjCompMapIso F R).inv.app
          (TopPair.toSSetPair.obj P).right ≫
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
          ((TopPair.toSSetPair.obj P).chainComplexπ R) :=
  Cofork.IsColimit.π_desc
    ((TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplex (F.obj R))

/-- The homology identification of a topological pair under a homology-preserving
coproduct-preserving functor `F`: homology with coefficients in `F.obj R` maps to `F`
applied to homology with coefficients in `R`, via the descended ObjComp chain map
followed by the homology comparison. -/
@[blueprint "descended_objcomp_homology_map"]
noncomputable def descendedObjCompHomologyMap (P : TopPair.{w}) (d : ℕ) :
    P.singularHomology (F.obj R) d ⟶ F.obj (P.singularHomology R d) :=
  HomologicalComplex.homologyMap (descendedObjCompInvChainMap (F := F) (R := R) P) d ≫
    (((P.singularChainComplex R).sc d).mapHomologyIso F).hom

/-- The descended ObjComp homology identification is the homology map of the descended
inverse ObjComp chain map followed by the homology comparison isomorphism. -/
theorem descendedObjCompHomologyMap_def (P : TopPair.{w}) (d : ℕ) :
    descendedObjCompHomologyMap (F := F) (R := R) P d =
      HomologicalComplex.homologyMap (descendedObjCompInvChainMap (F := F) (R := R) P) d ≫
        (((P.singularChainComplex R).sc d).mapHomologyIso F).hom := by
  rfl

end HodgeAtoms
