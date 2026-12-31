module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.descended_objcomp_identification

public section

namespace HodgeAtoms

open CategoryTheory Limits

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  {F : C ⥤ D} [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [CategoryWithHomology C] [CategoryWithHomology D] [F.PreservesHomology] {R : C}

/-- The descended ObjComp homology identification intertwines the isomorphisms on
singular homology induced by an isomorphism of topological pairs. -/
@[blueprint "oriented_generator_identification_pair_map"]
theorem descendedObjCompHomologyMap_singularHomologyMapIso {P P' : TopPair.{w}}
    (e : P ≅ P') (d : ℕ) :
    descendedObjCompHomologyMap (F := F) (R := R) P d ≫
        F.map (TopPair.singularHomologyMapIso R e d).hom =
      (TopPair.singularHomologyMapIso (F.obj R) e d).hom ≫
        descendedObjCompHomologyMap (F := F) (R := R) P' d := by
  let f := TopPair.toSSetPair.map e.hom
  let Q := TopPair.toSSetPair.obj P
  let Q' := TopPair.toSSetPair.obj P'
  let G := F.mapHomologicalComplex (ComplexShape.down ℕ)
  have hnat : SSet.chainComplexMap f.right (F.obj R) ≫
        (SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q'.right =
      (SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q.right ≫
        G.map (SSet.chainComplexMap f.right R) :=
    (SSet.chainComplexFunctorObjCompMapIso F R).inv.naturality f.right
  have hchain : descendedObjCompInvChainMap (F := F) (R := R) P ≫
        G.map (TopPair.singularChainComplexMap e.hom R) =
      TopPair.singularChainComplexMap e.hom (F.obj R) ≫
        descendedObjCompInvChainMap (F := F) (R := R) P' := by
    apply (cancel_epi (Q.chainComplexπ (F.obj R))).1
    calc
      _ = (SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q.right ≫
          G.map (Q.chainComplexπ R ≫ SSetPair.chainComplexMap f R) := by
        rw [← Category.assoc, descendedObjCompInvChainMap_spec, Category.assoc,
          ← Functor.map_comp]
      _ = (SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q.right ≫
          G.map (SSet.chainComplexMap f.right R ≫ Q'.chainComplexπ R) := by
        rw [SSetPair.chainComplexπ_naturality]
      _ = SSet.chainComplexMap f.right (F.obj R) ≫
          ((SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q'.right ≫
            G.map (Q'.chainComplexπ R)) := by
        rw [Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc]
      _ = _ := by
        rw [← descendedObjCompInvChainMap_spec, ← Category.assoc,
          SSetPair.chainComplexπ_naturality, Category.assoc]
  have hhom : HomologicalComplex.homologyMap
        (G.map (TopPair.singularChainComplexMap e.hom R)) d ≫
        (((P'.singularChainComplex R).sc d).mapHomologyIso F).hom =
      (((P.singularChainComplex R).sc d).mapHomologyIso F).hom ≫
        F.map (HomologicalComplex.homologyMap (TopPair.singularChainComplexMap e.hom R) d) := by
    exact ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) d).map
        (TopPair.singularChainComplexMap e.hom R)) F
  rw [TopPair.singularHomologyMapIso_hom, TopPair.singularHomologyMapIso_hom,
    descendedObjCompHomologyMap_def, descendedObjCompHomologyMap_def]
  change (HomologicalComplex.homologyMap (descendedObjCompInvChainMap (F := F) (R := R) P) d ≫
      (((P.singularChainComplex R).sc d).mapHomologyIso F).hom) ≫
        F.map (HomologicalComplex.homologyMap (TopPair.singularChainComplexMap e.hom R) d) = _
  rw [Category.assoc, ← hhom, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    hchain, HomologicalComplex.homologyMap_comp, Category.assoc]

end HodgeAtoms
