module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.descended_objcomp_identification
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.AlgebraicTopology.Singular.Reduced
import SymplecticGeometry.Algebra.Homology.Additive
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import StacksFrontier.Algebra.Homology.ShortComplex.MapHomologyPi

public section

namespace HodgeAtoms

open CategoryTheory Limits Metric

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
  {F : C ⥤ D} [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [F.PreservesHomology] {R : C}

/-- The degree-one singular homology ObjComp identification intertwines the suspension
composite for a sphere: the reduced Mayer-Vietoris connecting morphism of the cover by
the complements of the last basis vector and its antipode, followed by the equator
homotopy equivalence and the zero-sphere generator of the equator, read with
coefficients in `F.obj R`, is `F` applied to the same composite with coefficients
in `R`. -/
@[blueprint "oriented_generator_mv_interchange"]
theorem objCompIso_reducedMayerVietorisδ_equator_zeroSphere_hom {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [HasUniqueDiv E]
    (b : OrthonormalBasis (Fin (1 + 1)) ℝ E) :
    (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app
        (TopCat.of (sphere (0 : E) 1)) ≫
      (TopCat.reducedMayerVietorisδ (F.obj R) (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (TauCeti.compl_singleton_union_compl_singleton_neg one_ne_zero
            ⟨b (Fin.last (0 + 1)), by simp⟩) 0 ≫
        (TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).map
          (TopCat.ofHom (TauCeti.equatorHomotopyEquiv ⟨b (Fin.last (0 + 1)), by simp⟩).toFun) ≫
        (TauCeti.reducedSingularHomologySphereZeroIso (F.obj R)
          ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
          ⟨b.orthogonalLast 0, by simp⟩).hom) =
    F.map (TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (TauCeti.compl_singleton_union_compl_singleton_neg one_ne_zero
            ⟨b (Fin.last (0 + 1)), by simp⟩) 0 ≫
        (TauCeti.reducedSingularHomologyFunctor R 0).map
          (TopCat.ofHom (TauCeti.equatorHomotopyEquiv ⟨b (Fin.last (0 + 1)), by simp⟩).toFun) ≫
        (TauCeti.reducedSingularHomologySphereZeroIso R
          ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
          ⟨b.orthogonalLast 0, by simp⟩).hom) := by
  -- Vertex classes commute with the ObjComp identification in degree zero.
  have hsectionS : ∀ {Y : SSet.{w}} (y : Y.obj (Opposite.op (SimplexCategory.mk 0))),
      F.map (SSet.ιHomology₀ R y) ≫
        (Functor.mapHomologicalComplexCompHomologyFunctorIso
            F (ComplexShape.down ℕ) 0).inv.app (Y.chainComplex R) ≫
        HomologicalComplex.homologyMap
          ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app Y) 0 =
      SSet.ιHomology₀ (F.obj R) y := by
    intro Y y
    rw [SSet.ιHomology₀_def, SSet.ιHomology₀_def, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    rw [HomologicalComplex.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap]
    have hmid : F.map ((Y.chainComplex R).liftCycles (Y.ιChainComplex y) 0 (by simp) (by simp)) ≫
        (((Y.chainComplex R).sc 0).mapCyclesIso F).inv ≫
        HomologicalComplex.cyclesMap ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app Y) 0 =
      (Y.chainComplex (F.obj R)).liftCycles (Y.ιChainComplex y) 0 (by simp) (by simp) := by
      apply (cancel_mono (HomologicalComplex.iCycles (Y.chainComplex (F.obj R)) 0)).mp
      rw [Category.assoc, Category.assoc,
        HomologicalComplex.mapCyclesIso_inv_comp_cyclesMap_comp_iCycles,
        ← Category.assoc, ← CategoryTheory.Functor.map_comp, HomologicalComplex.liftCycles_i,
        SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f]
      exact (HomologicalComplex.liftCycles_i _ _ _ _ _).symm
    have hcongr := congrArg (· ≫ HomologicalComplex.homologyπ (Y.chainComplex (F.obj R)) 0) hmid
    rwa [Category.assoc, Category.assoc] at hcongr
  have hsection : ∀ {X : TopCat.{w}} (x : X),
      F.map (TauCeti.singularHomology₀Section R x) ≫
        (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X =
      TauCeti.singularHomology₀Section (F.obj R) x := by
    intro X x
    have hφhom : (CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso F R).hom.app X =
        (SSet.chainComplexFunctorObjCompMapIso F R).hom.app (TopCat.toSSet.obj X) := by
      apply (cancel_epi ((CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso
        F R).inv.app X)).mp
      conv_rhs => rw [CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso_inv_app]
      rw [Iso.inv_hom_id_app]
      exact (Iso.inv_hom_id_app (SSet.chainComplexFunctorObjCompMapIso F R)
        (TopCat.toSSet.obj X)).symm
    rw [CategoryTheory.Functor.singularHomologyFunctorObjCompIso_hom_app,
      TauCeti.singularHomology₀Section_def, TauCeti.singularHomology₀Section_def,
      hφhom]
    exact hsectionS (TopCat.toSSetObj₀Equiv.symm x)
  -- The augmentation commutes with the ObjComp identification in degree zero.
  have hε : ∀ {X : TopCat.{w}},
      (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X ≫
        X.singularHomology₀ε (F.obj R) =
      F.map (X.singularHomology₀ε R) := by
    intro X
    apply (cancel_epi (F.map (X.singularHomology₀Iso R).inv)).mp
    apply (cancel_epi (preservesColimitIso F
      (Discrete.functor (fun _ : ZerothHomotopy X => R))).inv).mp
    apply Limits.colimit.hom_ext
    intro j
    obtain ⟨x, hx⟩ := ZerothHomotopy.mk_surjective j.as
    have hj : j = Discrete.mk (ZerothHomotopy.mk x) := Discrete.ext hx.symm
    subst hj
    have hcomp : F.map (Limits.Sigma.ι (fun _ : ZerothHomotopy X => R)
          (ZerothHomotopy.mk x)) ≫ F.map (X.singularHomology₀Iso R).inv =
        F.map (TauCeti.singularHomology₀Section R x) := by
      rw [← TauCeti.singularHomology₀Section_singularHomology₀Iso_hom,
        CategoryTheory.Functor.map_comp, Category.assoc,
        ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have hι : colimit.ι (Discrete.functor (fun _ : ZerothHomotopy X => R))
          (Discrete.mk (ZerothHomotopy.mk x)) =
        Limits.Sigma.ι (fun _ : ZerothHomotopy X => R) (ZerothHomotopy.mk x) := rfl
    rw [CategoryTheory.ι_preservesColimitIso_inv_assoc,
      CategoryTheory.ι_preservesColimitIso_inv_assoc, hι, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, hcomp]
    rw [hsection]
    erw [TauCeti.singularHomology₀Section_singularHomology₀ε,
      ← CategoryTheory.Functor.map_comp, TauCeti.singularHomology₀Section_singularHomology₀ε,
      CategoryTheory.Functor.map_id]
    rfl
  -- The reduced degree-zero ObjComp comparison, as a kernel lift.
  let red0 : ∀ X : TopCat.{w}, F.obj ((TauCeti.reducedSingularHomologyFunctor R 0).obj X) ⟶
      (TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).obj X := fun X =>
    kernel.lift (X.singularHomology₀ε (F.obj R))
      (F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
        (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X)
      (by rw [Category.assoc, hε, ← CategoryTheory.Functor.map_comp,
        TauCeti.reducedSingularHomologyι_zero_app, Category.assoc, kernel.condition,
        comp_zero, CategoryTheory.Functor.map_zero]) ≫
    eqToHom (TauCeti.reducedSingularHomologyFunctor_zero_obj (F.obj R) X).symm
  have red0_i : ∀ X : TopCat.{w}, red0 X ≫ (TauCeti.reducedSingularHomologyι (F.obj R) 0).app X =
      F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
        (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X := by
    intro X
    have hlift : kernel.lift (X.singularHomology₀ε (F.obj R))
          (F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
            (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X)
          (by rw [Category.assoc, hε, ← CategoryTheory.Functor.map_comp,
            TauCeti.reducedSingularHomologyι_zero_app, Category.assoc, kernel.condition,
            comp_zero, CategoryTheory.Functor.map_zero]) ≫
        kernel.ι (X.singularHomology₀ε (F.obj R)) =
      F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
        (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X :=
      kernel.lift_ι _ _ _
    show (kernel.lift (X.singularHomology₀ε (F.obj R))
          (F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
            (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X)
          (by rw [Category.assoc, hε, ← CategoryTheory.Functor.map_comp,
            TauCeti.reducedSingularHomologyι_zero_app, Category.assoc, kernel.condition,
            comp_zero, CategoryTheory.Functor.map_zero]) ≫
        eqToHom (TauCeti.reducedSingularHomologyFunctor_zero_obj (F.obj R) X).symm) ≫
      (TauCeti.reducedSingularHomologyι (F.obj R) 0).app X =
    F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
      (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X
    calc (kernel.lift (X.singularHomology₀ε (F.obj R))
            (F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
              (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X)
            (by rw [Category.assoc, hε, ← CategoryTheory.Functor.map_comp,
              TauCeti.reducedSingularHomologyι_zero_app, Category.assoc, kernel.condition,
              comp_zero, CategoryTheory.Functor.map_zero]) ≫
          eqToHom (TauCeti.reducedSingularHomologyFunctor_zero_obj (F.obj R) X).symm) ≫
        (TauCeti.reducedSingularHomologyι (F.obj R) 0).app X
        = (kernel.lift (X.singularHomology₀ε (F.obj R))
            (F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
              (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X)
            (by rw [Category.assoc, hε, ← CategoryTheory.Functor.map_comp,
              TauCeti.reducedSingularHomologyι_zero_app, Category.assoc, kernel.condition,
              comp_zero, CategoryTheory.Functor.map_zero]) ≫
          eqToHom (TauCeti.reducedSingularHomologyFunctor_zero_obj (F.obj R) X).symm) ≫
          (eqToHom (TauCeti.reducedSingularHomologyFunctor_zero_obj (F.obj R) X) ≫
            kernel.ι (X.singularHomology₀ε (F.obj R))) := by
          rw [TauCeti.reducedSingularHomologyι_zero_app (F.obj R) X]
      _ = kernel.lift (X.singularHomology₀ε (F.obj R))
            (F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
              (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X)
            (by rw [Category.assoc, hε, ← CategoryTheory.Functor.map_comp,
              TauCeti.reducedSingularHomologyι_zero_app, Category.assoc, kernel.condition,
              comp_zero, CategoryTheory.Functor.map_zero]) ≫
          kernel.ι (X.singularHomology₀ε (F.obj R)) := by
          rw [Category.assoc, eqToHom_trans_assoc,
            show eqToHom ((TauCeti.reducedSingularHomologyFunctor_zero_obj (F.obj R) X).symm.trans
              (TauCeti.reducedSingularHomologyFunctor_zero_obj (F.obj R) X)) = 𝟙 _ from
              eqToHom_refl _ _, Category.id_comp]
      _ = F.map ((TauCeti.reducedSingularHomologyι R 0).app X) ≫
          (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app X := hlift
  have red0_nat : ∀ {X Y : TopCat.{w}} (f : X ⟶ Y),
      red0 X ≫ (TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).map f =
        F.map ((TauCeti.reducedSingularHomologyFunctor R 0).map f) ≫ red0 Y := by
    intro X Y f
    apply (cancel_mono ((TauCeti.reducedSingularHomologyι (F.obj R) 0).app Y)).mp
    rw [Category.assoc, (TauCeti.reducedSingularHomologyι (F.obj R) 0).naturality f,
      ← Category.assoc, red0_i, Category.assoc,
      ← (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.naturality f,
      ← Category.assoc, CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp,
      ← (TauCeti.reducedSingularHomologyι R 0).naturality f]
    conv_rhs => rw [Category.assoc, red0_i, ← Category.assoc,
      ← CategoryTheory.Functor.map_comp]
  -- The zero-sphere generator commutes with `red0`, checked on inverses via vertex classes.
  have hzeroInv : F.map (TauCeti.reducedSingularHomologySphereZeroIso R
        ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
        ⟨b.orthogonalLast 0, by simp⟩).inv ≫
      red0 (TopCat.of (sphere (0 : (ℝ ∙ (b (Fin.last (0 + 1)) : E))ᗮ) 1)) =
    (TauCeti.reducedSingularHomologySphereZeroIso (F.obj R)
        ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
        ⟨b.orthogonalLast 0, by simp⟩).inv := by
    apply (cancel_mono ((TauCeti.reducedSingularHomologyι (F.obj R) 0).app
      (TopCat.of (sphere (0 : (ℝ ∙ (b (Fin.last (0 + 1)) : E))ᗮ) 1)))).mp
    rw [Category.assoc, red0_i, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      TauCeti.reducedSingularHomologySphereZeroIso_inv_ι, CategoryTheory.Functor.map_sub,
      Preadditive.sub_comp, hsection, hsection,
      TauCeti.reducedSingularHomologySphereZeroIso_inv_ι]
  have hzero : red0 (TopCat.of (sphere (0 : (ℝ ∙ (b (Fin.last (0 + 1)) : E))ᗮ) 1)) ≫
        (TauCeti.reducedSingularHomologySphereZeroIso (F.obj R)
          ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
          ⟨b.orthogonalLast 0, by simp⟩).hom =
      F.map (TauCeti.reducedSingularHomologySphereZeroIso R
          ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
          ⟨b.orthogonalLast 0, by simp⟩).hom := by
    rw [← cancel_epi (F.map (TauCeti.reducedSingularHomologySphereZeroIso R
      ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
      ⟨b.orthogonalLast 0, by simp⟩).inv), ← Category.assoc, hzeroInv, Iso.inv_hom_id,
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  -- Conversion for homology maps under `F`, in short-complex form.
  have hC1 : ∀ {K L : ChainComplex C ℕ} (φ : K ⟶ L) (d : ℕ),
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) d ≫
        (((L.sc d).mapHomologyIso F).hom) =
      (((K.sc d).mapHomologyIso F).hom) ≫ F.map (HomologicalComplex.homologyMap φ d) := by
    intro K L φ d
    rw [← CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app,
      ← CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
    apply (cancel_epi (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homologyπ d)).mp
    rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc]
    rw [CategoryTheory.Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app]
    rw [← Category.assoc, ← Category.assoc]
    rw [CategoryTheory.Functor.homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app]
    conv_rhs => rw [Category.assoc, ← CategoryTheory.Functor.map_comp,
      HomologicalComplex.homologyπ_naturality, CategoryTheory.Functor.map_comp]
    erw [CategoryTheory.ShortComplex.mapCyclesIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) d).map φ) F]
    rw [Category.assoc]
    rfl
  have hC1inv : ∀ {K L : ChainComplex C ℕ} (φ : K ⟶ L) (d : ℕ),
      (((K.sc d).mapHomologyIso F).inv) ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) d =
      F.map (HomologicalComplex.homologyMap φ d) ≫ (((L.sc d).mapHomologyIso F).inv) := by
    intro K L φ d
    calc (((K.sc d).mapHomologyIso F).inv) ≫
          HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) d
        = (((K.sc d).mapHomologyIso F).inv) ≫
            (HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) d ≫
              (((L.sc d).mapHomologyIso F).hom)) ≫ (((L.sc d).mapHomologyIso F).inv) := by
          rw [← Category.assoc, ← Category.assoc, Category.assoc, Iso.hom_inv_id,
            Category.comp_id]
      _ = (((K.sc d).mapHomologyIso F).inv) ≫
            ((((K.sc d).mapHomologyIso F).hom) ≫ F.map (HomologicalComplex.homologyMap φ d)) ≫
            (((L.sc d).mapHomologyIso F).inv) := by rw [hC1]
      _ = F.map (HomologicalComplex.homologyMap φ d) ≫ (((L.sc d).mapHomologyIso F).inv) := by
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- The TopCat ObjComp component is the SSet ObjComp component at the singular simplicial set.
  have hObjTop : ∀ (n : ℕ) (Y : TopCat.{w}),
      (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R n).hom.app Y =
        ((((TopCat.toSSet.obj Y).chainComplex R).sc n).mapHomologyIso F).inv ≫
          HomologicalComplex.homologyMap
            ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app (TopCat.toSSet.obj Y)) n := by
    intro n Y
    have e1 : ((AlgebraicTopology.singularChainComplexFunctor C).obj R).obj Y =
        (TopCat.toSSet.obj Y).chainComplex R := rfl
    have e2 : (CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso F R).hom.app Y =
        (SSet.chainComplexFunctorObjCompMapIso F R).hom.app (TopCat.toSSet.obj Y) := by
      apply (cancel_epi ((CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso
        F R).inv.app Y)).mp
      conv_rhs => rw [CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso_inv_app]
      rw [Iso.inv_hom_id_app]
      exact (Iso.inv_hom_id_app (SSet.chainComplexFunctorObjCompMapIso F R)
        (TopCat.toSSet.obj Y)).symm
    rw [CategoryTheory.Functor.singularHomologyFunctorObjCompIso_hom_app,
      CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_inv_app]
    simp only [e2]
    rfl
  -- Naturality of the SSet ObjComp component along a simplicial set map.
  have hnatι : ∀ {Y₁ Y₂ : SSet.{w}} (f : Y₁ ⟶ Y₂) (n : ℕ),
      ((((Y₁.chainComplex R).sc n).mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap
          ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app Y₁) n) ≫
        HomologicalComplex.homologyMap (SSet.chainComplexMap f (F.obj R)) n =
      F.map (HomologicalComplex.homologyMap (SSet.chainComplexMap f R) n) ≫
        ((((Y₂.chainComplex R).sc n).mapHomologyIso F).inv ≫
          HomologicalComplex.homologyMap
            ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app Y₂) n) := by
    intro Y₁ Y₂ f n
    have hnat := (SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality f
    simp only [SSet.chainComplexMap, CategoryTheory.Functor.comp_map] at hnat ⊢
    rw [Category.assoc, ← HomologicalComplex.homologyMap_comp, ← hnat,
      HomologicalComplex.homologyMap_comp]
    simp only [← Category.assoc, hC1inv]
  -- The simplicial Mayer-Vietoris connecting morphism commutes with the ObjComp identification.
  have hSSet : ∀ {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄}
        {b : X₃ ⟶ X₄} (sq : IsPushout t l r b) [Mono t],
      F.map (SSet.mayerVietorisδ R sq 1 0 rfl) ≫
          ((((X₁.chainComplex R).sc 0).mapHomologyIso F).inv ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁) 0) =
        ((((X₄.chainComplex R).sc 1).mapHomologyIso F).inv ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄) 1) ≫
          SSet.mayerVietorisδ (F.obj R) sq 1 0 rfl := by
    intro X₁ X₂ X₃ X₄ t l r b sq _
    rw [SSet.mayerVietorisδ_def R sq 1 0 rfl, SSet.mayerVietorisδ_def (F.obj R) sq 1 0 rfl]
    set hS := SSet.shortExact_mayerVietorisShortComplex R sq with hSdef
    set hSFR := SSet.shortExact_mayerVietorisShortComplex (F.obj R) sq with hSFRdef
    have hSmap : ((sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.map
        (F.mapHomologicalComplex (ComplexShape.down ℕ))).ShortExact := by
      have := F.preservesFiniteLimits_of_preservesHomology
      have := F.preservesFiniteColimits_of_preservesHomology
      refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun i => ?_
      exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS i).map_of_exact F
    -- Naturality of the cycles/opcycles identification isomorphisms under `F`.
    have hCycNat : ∀ {K L : ChainComplex C ℕ} (φ : K ⟶ L) (i : ℕ),
        F.map (HomologicalComplex.cyclesMap φ i) ≫ (((L.sc i).mapCyclesIso F).inv) =
          (((K.sc i).mapCyclesIso F).inv) ≫
            HomologicalComplex.cyclesMap
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) i := by
      intro K L φ i
      exact CategoryTheory.ShortComplex.mapCyclesIso_inv_naturality
        ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) i).map φ) F
    have hOpNat : ∀ {K L : ChainComplex C ℕ} (φ : K ⟶ L) (i : ℕ),
        F.map (HomologicalComplex.opcyclesMap φ i) ≫ (((L.sc i).mapOpcyclesIso F).inv) =
          (((K.sc i).mapOpcyclesIso F).inv) ≫
            HomologicalComplex.opcyclesMap
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map φ) i := by
      intro K L φ i
      exact CategoryTheory.ShortComplex.mapOpcyclesIso_inv_naturality
        ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) i).map φ) F
    have hPOhom : ∀ {S : ShortComplex C},
        (S.map F).pOpcycles ≫ ((S.mapOpcyclesIso F).hom) = F.map S.pOpcycles := by
      intro S
      exact (S.rightHomologyData.map F).pOpcycles_comp_opcyclesIso_hom
    have hPO : ∀ {S : ShortComplex C},
        F.map S.pOpcycles ≫ ((S.mapOpcyclesIso F).inv) = (S.map F).pOpcycles := by
      intro S
      rw [← hPOhom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hHomιOp : ∀ {K : ChainComplex C ℕ} (i : ℕ),
        F.map (K.homologyι i) ≫ (((K.sc i).mapOpcyclesIso F).inv) =
          (((K.sc i).mapHomologyIso F).inv) ≫
            ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homologyι i := by
      intro K i
      have hS : (((K.sc i).mapHomologyIso F).inv) ≫ (((K.sc i).map F).homologyι) =
          F.map ((K.sc i).homologyι) ≫ (((K.sc i).mapOpcyclesIso F).inv) := by
        have := F.preservesFiniteColimits_of_preservesHomology
        rw [← cancel_epi (F.map (K.sc i).homologyπ),
          Stacks.CategoryTheory.ShortComplex.π_comp_mapHomologyIso_inv_assoc,
          CategoryTheory.ShortComplex.homology_π_ι, ← F.map_comp_assoc,
          CategoryTheory.ShortComplex.homology_π_ι, F.map_comp, Category.assoc,
          hPO, Stacks.CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_iCycles_assoc]
      exact hS.symm
    have hCycI : ∀ {K : ChainComplex C ℕ} (i : ℕ),
        (((K.sc i).mapCyclesIso F).inv) ≫
            ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).iCycles i =
          F.map (K.iCycles i) := by
      intro K i
      exact (Stacks.CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_iCycles (K.sc i)) F
    have hMapPOpc : ∀ {K : ChainComplex C ℕ} (i : ℕ),
        F.map (K.pOpcycles i) ≫ (((K.sc i).mapOpcyclesIso F).inv) =
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).pOpcycles i := by
      intro K i
      exact hPO
    have hMapPOpcAssoc : ∀ {K : ChainComplex C ℕ} (i : ℕ) {W : D}
        (h : ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).opcycles i ⟶ W),
        F.map (K.pOpcycles i) ≫ ((((K.sc i).mapOpcyclesIso F).inv) ≫ h) =
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).pOpcycles i ≫ h := by
      intro K i W h
      calc F.map (K.pOpcycles i) ≫ ((((K.sc i).mapOpcyclesIso F).inv) ≫ h)
          = (F.map (K.pOpcycles i) ≫ (((K.sc i).mapOpcyclesIso F).inv)) ≫ h :=
            (Category.assoc _ _ _).symm
        _ = ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).pOpcycles i ≫ h := by
            rw [hMapPOpc]
    have hOpCyc : ∀ {K : ChainComplex C ℕ} (i j : ℕ),
        F.map (K.opcyclesToCycles i j) ≫ (((K.sc j).mapCyclesIso F).inv) =
          (((K.sc i).mapOpcyclesIso F).inv) ≫
            HomologicalComplex.opcyclesToCycles
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) i j := by
      intro K i j
      have := F.preservesFiniteColimits_of_preservesHomology
      rw [← cancel_epi (F.map (K.pOpcycles i)),
        ← cancel_mono (((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).iCycles j)]
      simp only [Category.assoc, hCycI, hMapPOpcAssoc,
        HomologicalComplex.pOpcycles_opcyclesToCycles_iCycles]
      rw [← F.map_comp, ← F.map_comp, HomologicalComplex.pOpcycles_opcyclesToCycles_iCycles]
      rfl
    have hCycπ : ∀ {K : ChainComplex C ℕ} (i : ℕ),
        (((K.sc i).mapCyclesIso F).inv) ≫
            ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homologyπ i ≫
          (((K.sc i).mapHomologyIso F).hom) =
          F.map (K.homologyπ i) := by
      intro K i
      exact (Stacks.CategoryTheory.ShortComplex.mapCyclesIso_inv_comp_homologyπ (K.sc i)) F
    -- The connecting morphism of a short exact sequence of complexes commutes with `F`.
    have hδcomp : ∀ {S : ShortComplex (ChainComplex C ℕ)} (hS : S.ShortExact)
        (hS' : (S.map (F.mapHomologicalComplex (ComplexShape.down ℕ))).ShortExact)
        (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel i j),
        hS'.δ i j hij ≫ (((S.X₁.sc j).mapHomologyIso F).hom) =
          (((S.X₃.sc i).mapHomologyIso F).hom) ≫ F.map (hS.δ i j hij) := by
      intro S hS hS' i j hij
      have := F.preservesFiniteColimits_of_preservesHomology
      let E := HomologicalComplex.HomologySequence.snakeInput hS i j hij
      let p₁ : E.P ⟶ S.X₂.opcycles i := pullback.fst _ _
      let p₂ : E.P ⟶ S.X₃.homology i := pullback.snd _ _
      have hp : p₁ ≫ HomologicalComplex.opcyclesMap S.g i = p₂ ≫ S.X₃.homologyι i :=
        pullback.condition
      let q : E.P ⟶ S.X₁.cycles j := E.φ₁
      have hq : q ≫ HomologicalComplex.cyclesMap S.f j =
          p₁ ≫ S.X₂.opcyclesToCycles i j := E.φ₁_L₂_f
      have hδ : p₂ ≫ hS.δ i j hij = q ≫ S.X₁.homologyπ j := E.snd_δ
      have : Epi p₂ := (inferInstance : Epi E.L₀'.g)
      have hkey := hS'.δ_eq' i j hij (F.map p₂ ≫ (((S.X₃.sc i).mapHomologyIso F).inv))
        (F.map p₁ ≫ (((S.X₂.sc i).mapOpcyclesIso F).inv))
        (F.map q ≫ (((S.X₁.sc j).mapCyclesIso F).inv))
        (by
          change _ ≫ HomologicalComplex.opcyclesMap
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map S.g) i = _
          rw [Category.assoc, ← hOpNat, ← F.map_comp_assoc, hp, F.map_comp_assoc,
            hHomιOp, Category.assoc]
          rfl)
        (by
          change _ ≫ HomologicalComplex.cyclesMap
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map S.f) j = _
          rw [Category.assoc, ← hCycNat, ← F.map_comp_assoc, hq, F.map_comp_assoc,
            hOpCyc, Category.assoc]
          rfl)
      simp only [Category.assoc] at hkey
      rw [← cancel_epi (((S.X₃.sc i).mapHomologyIso F).inv), Iso.inv_hom_id_assoc,
        ← cancel_epi (F.map p₂), ← F.map_comp, hδ, F.map_comp, reassoc_of% hkey]
      exact congrArg (F.map q ≫ ·) (hCycπ j)
    have ht : (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap t R) ≫
        (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂ =
        (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁ ≫
          SSet.chainComplexMap t (F.obj R) :=
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality t
    have hl : (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap l R) ≫
        (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃ =
        (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁ ≫
          SSet.chainComplexMap l (F.obj R) :=
      (SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality l
    have hr : (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂ ≫
        SSet.chainComplexMap r (F.obj R) =
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap r R) ≫
          (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄ :=
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality r).symm
    have hb : (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃ ≫
        SSet.chainComplexMap b (F.obj R) =
        (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap b R) ≫
          (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄ :=
      ((SSet.chainComplexFunctorObjCompMapIso F R).hom.naturality b).symm
    have hliftmap : biprod.lift
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap t R))
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (-SSet.chainComplexMap l R)) ≫
          biprod.map ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂)
            ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃) =
        biprod.lift
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap t R) ≫
            (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂)
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (-SSet.chainComplexMap l R) ≫
            (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃) := by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.map_fst, ← Category.assoc, biprod.lift_fst, biprod.lift_fst]
      · rw [Category.assoc, biprod.map_snd, ← Category.assoc, biprod.lift_snd, biprod.lift_snd]
    have hmapdesc : biprod.map ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂)
          ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃) ≫
          biprod.desc (SSet.chainComplexMap r (F.obj R)) (SSet.chainComplexMap b (F.obj R)) =
        biprod.desc
          ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂ ≫
            SSet.chainComplexMap r (F.obj R))
          ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃ ≫
            SSet.chainComplexMap b (F.obj R)) := by
      apply biprod.hom_ext'
      · rw [← Category.assoc, biprod.inl_map, Category.assoc, biprod.inl_desc, biprod.inl_desc]
      · rw [← Category.assoc, biprod.inr_map, Category.assoc, biprod.inr_desc, biprod.inr_desc]
    have hdesccomp : biprod.desc
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap r R) ≫
            (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄)
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap b R) ≫
            (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄) =
        biprod.desc
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap r R))
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap b R)) ≫
          (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄ := by
      apply biprod.hom_ext'
      · rw [biprod.inl_desc, ← Category.assoc, biprod.inl_desc]
      · rw [biprod.inr_desc, ← Category.assoc, biprod.inr_desc]
    have hcompLift : (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁ ≫
          biprod.lift (SSet.chainComplexMap t (F.obj R)) (-SSet.chainComplexMap l (F.obj R)) =
        biprod.lift
          ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁ ≫
            SSet.chainComplexMap t (F.obj R))
          ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁ ≫
            (-SSet.chainComplexMap l (F.obj R))) := by
      apply biprod.hom_ext
      · rw [Category.assoc, biprod.lift_fst, biprod.lift_fst]
      · rw [Category.assoc, biprod.lift_snd, biprod.lift_snd]
    let Φ : ((sq.map ((SSet.chainComplexFunctor C).obj R)).shortComplex.map
          (F.mapHomologicalComplex (ComplexShape.down ℕ))) ⟶
          (sq.map ((SSet.chainComplexFunctor D).obj (F.obj R))).shortComplex :=
      { τ₁ := (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁
        τ₂ := (F.mapHomologicalComplex (ComplexShape.down ℕ)).biprodComparison _ _ ≫
          biprod.map ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂)
            ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃)
        τ₃ := (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄
        comm₁₂ := by
          change (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁ ≫
              biprod.lift (SSet.chainComplexMap t (F.obj R)) (-SSet.chainComplexMap l (F.obj R)) =
            (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
                (biprod.lift (SSet.chainComplexMap t R) (-SSet.chainComplexMap l R)) ≫
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).biprodComparison _ _ ≫
                biprod.map ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂)
                  ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃))
          rw [← Category.assoc,
            CategoryTheory.Functor.map_biprod_lift_comp_biprodComparison, hliftmap,
            CategoryTheory.Functor.map_neg, ht, Preadditive.neg_comp, hl,
            hcompLift, Preadditive.comp_neg]
        comm₂₃ := by
          change ((F.mapHomologicalComplex (ComplexShape.down ℕ)).biprodComparison _ _ ≫
              biprod.map ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₂)
                ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₃)) ≫
              biprod.desc (SSet.chainComplexMap r (F.obj R)) (SSet.chainComplexMap b (F.obj R)) =
            (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
                (biprod.desc (SSet.chainComplexMap r R) (SSet.chainComplexMap b R)) ≫
              (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄
          rw [Category.assoc]
          erw [hmapdesc, hr, hb, hdesccomp, ← Category.assoc]
          congr 1
          show (F.mapHomologicalComplex (ComplexShape.down ℕ)).biprodComparison _ _ ≫
              biprod.desc
                ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap r R))
                ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap b R)) =
            (F.mapHomologicalComplex (ComplexShape.down ℕ)).map
              (biprod.desc (SSet.chainComplexMap r R) (SSet.chainComplexMap b R))
          rw [show (F.mapHomologicalComplex (ComplexShape.down ℕ)).biprodComparison _ _ =
              biprod.lift ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map biprod.fst)
                ((F.mapHomologicalComplex (ComplexShape.down ℕ)).map biprod.snd) from rfl,
            biprod.lift_desc, biprod.desc_eq, CategoryTheory.Functor.map_add,
            CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] }
    have hΦ₁ : Φ.τ₁ = (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁ := rfl
    have hΦ₃ : Φ.τ₃ = (SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄ := rfl
    have hij : (ComplexShape.down ℕ).Rel 1 0 := by rfl
    have hδnat := HomologicalComplex.HomologySequence.δ_naturality Φ hSmap hSFR 1 0 hij
    rw [hΦ₁, hΦ₃] at hδnat
    have hδF := hδcomp hS hSmap 1 0 hij
    have hδF' : hSmap.δ 1 0 hij ≫ ((((X₁.chainComplex R).sc 0).mapHomologyIso F).hom) =
        ((((X₄.chainComplex R).sc 1).mapHomologyIso F).hom) ≫ F.map (hS.δ 1 0 hij) := hδF
    have key : F.map (hS.δ 1 0 hij) ≫ ((((X₁.chainComplex R).sc 0).mapHomologyIso F).inv) =
        ((((X₄.chainComplex R).sc 1).mapHomologyIso F).inv) ≫ hSmap.δ 1 0 hij := by
      apply (cancel_epi ((((X₄.chainComplex R).sc 1).mapHomologyIso F).hom)).mp
      calc ((((X₄.chainComplex R).sc 1).mapHomologyIso F).hom) ≫
            (F.map (hS.δ 1 0 hij) ≫ ((((X₁.chainComplex R).sc 0).mapHomologyIso F).inv))
          = (((((X₄.chainComplex R).sc 1).mapHomologyIso F).hom) ≫ F.map (hS.δ 1 0 hij)) ≫
              ((((X₁.chainComplex R).sc 0).mapHomologyIso F).inv) := (Category.assoc _ _ _).symm
        _ = (hSmap.δ 1 0 hij ≫ ((((X₁.chainComplex R).sc 0).mapHomologyIso F).hom)) ≫
              ((((X₁.chainComplex R).sc 0).mapHomologyIso F).inv) := by rw [← hδF']
        _ = hSmap.δ 1 0 hij := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = ((((X₄.chainComplex R).sc 1).mapHomologyIso F).hom) ≫
              (((((X₄.chainComplex R).sc 1).mapHomologyIso F).inv) ≫ hSmap.δ 1 0 hij) := by
            rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    calc F.map (hS.δ 1 0 hij) ≫
          ((((X₁.chainComplex R).sc 0).mapHomologyIso F).inv ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁) 0)
        = (F.map (hS.δ 1 0 hij) ≫ ((((X₁.chainComplex R).sc 0).mapHomologyIso F).inv)) ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁) 0 :=
          (Category.assoc _ _ _).symm
      _ = ((((X₄.chainComplex R).sc 1).mapHomologyIso F).inv) ≫
            (hSmap.δ 1 0 hij ≫
              HomologicalComplex.homologyMap
                ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₁) 0) := by
          rw [key, Category.assoc]
      _ = ((((X₄.chainComplex R).sc 1).mapHomologyIso F).inv) ≫
            (HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄) 1 ≫
              hSFR.δ 1 0 hij) := by rw [hδnat]
      _ = (((((X₄.chainComplex R).sc 1).mapHomologyIso F).inv) ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app X₄) 1) ≫
            hSFR.δ 1 0 hij := (Category.assoc _ _ _).symm
  -- The unreduced Mayer-Vietoris connecting morphism commutes with the ObjComp identification.
  have hMVforall : ∀ {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
        (hUV : U ∪ V = Set.univ),
      (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app X ≫
        TopCat.mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl =
      F.map (TopCat.mayerVietorisδ R hU hV hUV 1 0 rfl) ≫
        (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app
          (TopCat.of ↥(U ∩ V)) := by
    intro X U V hU hV hUV
    have hιδFR : HomologicalComplex.homologyMap
          (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι (F.obj R)) 1 ≫
          TopCat.mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl =
        SSet.mayerVietorisδ (F.obj R)
          (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) 1 0 rfl :=
      TopCat.homologyMap_ι_comp_mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl
    have hιδR : HomologicalComplex.homologyMap
          (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι R) 1 ≫
          TopCat.mayerVietorisδ R hU hV hUV 1 0 rfl =
        SSet.mayerVietorisδ R
          (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) 1 0 rfl :=
      TopCat.homologyMap_ι_comp_mayerVietorisδ R hU hV hUV 1 0 rfl
    apply (cancel_epi (F.map (TauCeti.smallSingularHomologyIso R ![U, V] (hU.vecCons hV)
      ((U.iUnion_vecCons_pair V).trans hUV) 1).hom)).mp
    rw [TauCeti.smallSingularHomologyIso_hom, hObjTop 1 X, hObjTop 0 (TopCat.of ↥(U ∩ V))]
    calc F.map (HomologicalComplex.homologyMap
            (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι R) 1) ≫
          ((((((TopCat.toSSet.obj X).chainComplex R).sc 1).mapHomologyIso F).inv ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app (TopCat.toSSet.obj X)) 1) ≫
            TopCat.mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl)
        = (F.map (HomologicalComplex.homologyMap
            (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι R) 1) ≫
          (((((TopCat.toSSet.obj X).chainComplex R).sc 1).mapHomologyIso F).inv ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app (TopCat.toSSet.obj X)) 1)) ≫
            TopCat.mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl := (Category.assoc _ _ _).symm
      _ = ((((((X.smallSingularSubcomplex ![U, V]).toSSet.chainComplex R).sc 1).mapHomologyIso F).inv ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app
                (X.smallSingularSubcomplex ![U, V])) 1) ≫
            HomologicalComplex.homologyMap
              (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι (F.obj R)) 1) ≫
            TopCat.mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl := by
          rw [← hnatι (X.smallSingularSubcomplex ![U, V]).ι 1]
      _ = (((((X.smallSingularSubcomplex ![U, V]).toSSet.chainComplex R).sc 1).mapHomologyIso F).inv ≫
            HomologicalComplex.homologyMap
              ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app
                (X.smallSingularSubcomplex ![U, V])) 1) ≫
            SSet.mayerVietorisδ (F.obj R)
              (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) 1 0 rfl := by
          rw [show ((((((X.smallSingularSubcomplex ![U, V]).toSSet.chainComplex R).sc 1).mapHomologyIso F).inv ≫
                HomologicalComplex.homologyMap
                  ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app
                    (X.smallSingularSubcomplex ![U, V])) 1) ≫
                HomologicalComplex.homologyMap
                  (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι (F.obj R)) 1) ≫
                TopCat.mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl =
              ((((X.smallSingularSubcomplex ![U, V]).toSSet.chainComplex R).sc 1).mapHomologyIso F).inv ≫
                HomologicalComplex.homologyMap
                  ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app
                    (X.smallSingularSubcomplex ![U, V])) 1 ≫
                (HomologicalComplex.homologyMap
                  (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι (F.obj R)) 1 ≫
                  TopCat.mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl)
              from (Category.assoc _ _ _).trans (Category.assoc _ _ _),
            hιδFR]
          exact (Category.assoc _ _ _).symm
      _ = F.map (SSet.mayerVietorisδ R
            (TopCat.isPushout_toSSet_inter_smallSingularSubcomplex U V) 1 0 rfl) ≫
            (((((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).chainComplex R).sc 0).mapHomologyIso F).inv ≫
              HomologicalComplex.homologyMap
                ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app
                  (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)))) 0) := (hSSet _).symm
      _ = F.map (HomologicalComplex.homologyMap
            (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι R) 1 ≫
            TopCat.mayerVietorisδ R hU hV hUV 1 0 rfl) ≫
            (((((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).chainComplex R).sc 0).mapHomologyIso F).inv ≫
              HomologicalComplex.homologyMap
                ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app
                  (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)))) 0) := by rw [← hιδR]
      _ = (F.map (HomologicalComplex.homologyMap
            (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι R) 1) ≫
            F.map (TopCat.mayerVietorisδ R hU hV hUV 1 0 rfl)) ≫
            (((((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).chainComplex R).sc 0).mapHomologyIso F).inv ≫
              HomologicalComplex.homologyMap
                ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app
                  (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)))) 0) := by
          rw [CategoryTheory.Functor.map_comp]
      _ = F.map (HomologicalComplex.homologyMap
            (SSet.chainComplexMap (X.smallSingularSubcomplex ![U, V]).ι R) 1) ≫
            (F.map (TopCat.mayerVietorisδ R hU hV hUV 1 0 rfl) ≫
              (((((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).chainComplex R).sc 0).mapHomologyIso F).inv ≫
                HomologicalComplex.homologyMap
                  ((SSet.chainComplexFunctorObjCompMapIso F R).hom.app
                    (TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)))) 0)) := Category.assoc _ _ _
  -- The reduced Mayer-Vietoris connecting morphism commutes with the ObjComp identification,
  -- through the reduced degree-zero comparison `red0`.
  have hMVred : ∀ {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
        (hUV : U ∪ V = Set.univ),
      (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app X ≫
        TopCat.reducedMayerVietorisδ (F.obj R) hU hV hUV 0 =
      F.map (TopCat.reducedMayerVietorisδ R hU hV hUV 0) ≫ red0 (TopCat.of ↥(U ∩ V)) := by
    intro X U V hU hV hUV
    apply (cancel_mono ((TauCeti.reducedSingularHomologyι (F.obj R) 0).app
      (TopCat.of ↥(U ∩ V)))).mp
    have e1 : ((CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app X ≫
          TopCat.reducedMayerVietorisδ (F.obj R) hU hV hUV 0) ≫
          (TauCeti.reducedSingularHomologyι (F.obj R) 0).app (TopCat.of ↥(U ∩ V)) =
        (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app X ≫
          TopCat.mayerVietorisδ (F.obj R) hU hV hUV 1 0 rfl :=
      (Category.assoc _ _ _).trans
        (congrArg
          (fun g => (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app X ≫ g)
          (TopCat.reducedMayerVietorisδ_comp_ι (F.obj R) hU hV hUV 0))
    rw [e1, hMVforall hU hV hUV]
    calc F.map (TopCat.mayerVietorisδ R hU hV hUV 1 0 rfl) ≫
          (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app
            (TopCat.of ↥(U ∩ V))
        = F.map (TopCat.reducedMayerVietorisδ R hU hV hUV 0) ≫
            (F.map ((TauCeti.reducedSingularHomologyι R 0).app (TopCat.of ↥(U ∩ V))) ≫
              (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app
                (TopCat.of ↥(U ∩ V))) := by
          rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
          exact congrArg
            (fun g => F.map g ≫
              (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 0).hom.app
                (TopCat.of ↥(U ∩ V)))
            (TopCat.reducedMayerVietorisδ_comp_ι R hU hV hUV 0).symm
      _ = F.map (TopCat.reducedMayerVietorisδ R hU hV hUV 0) ≫
            (red0 (TopCat.of ↥(U ∩ V)) ≫
              (TauCeti.reducedSingularHomologyι (F.obj R) 0).app (TopCat.of ↥(U ∩ V))) := by
          rw [red0_i]
      _ = (F.map (TopCat.reducedMayerVietorisδ R hU hV hUV 0) ≫
            red0 (TopCat.of ↥(U ∩ V))) ≫
            (TauCeti.reducedSingularHomologyι (F.obj R) 0).app (TopCat.of ↥(U ∩ V)) :=
          (Category.assoc _ _ _).symm
  have hMVred' : ∀ {X : TopCat.{w}} {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
        (hUV : U ∪ V = Set.univ) {Z : D}
        (k : (TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).obj
          (TopCat.of ↥(U ∩ V)) ⟶ Z),
      (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app X ≫
          (TopCat.reducedMayerVietorisδ (F.obj R) hU hV hUV 0 ≫ k) =
        F.map (TopCat.reducedMayerVietorisδ R hU hV hUV 0) ≫
          (red0 (TopCat.of ↥(U ∩ V)) ≫ k) := by
    intro X U V hU hV hUV Z k
    rw [show (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app X ≫
          (TopCat.reducedMayerVietorisδ (F.obj R) hU hV hUV 0 ≫ k) =
        ((CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app X ≫
          TopCat.reducedMayerVietorisδ (F.obj R) hU hV hUV 0) ≫ k
        from (Category.assoc _ _ _).symm,
      hMVred hU hV hUV]
    exact Category.assoc _ _ _
  have red0_nat' : ∀ {X Y : TopCat.{w}} (f : X ⟶ Y) {Z : D}
        (k : (TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).obj Y ⟶ Z),
      red0 X ≫ ((TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).map f ≫ k) =
        F.map ((TauCeti.reducedSingularHomologyFunctor R 0).map f) ≫ (red0 Y ≫ k) := by
    intro X Y f Z k
    calc red0 X ≫ ((TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).map f ≫ k)
        = (red0 X ≫ (TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).map f) ≫ k :=
          (Category.assoc _ _ _).symm
      _ = (F.map ((TauCeti.reducedSingularHomologyFunctor R 0).map f) ≫ red0 Y) ≫ k := by
          rw [red0_nat]
      _ = F.map ((TauCeti.reducedSingularHomologyFunctor R 0).map f) ≫ (red0 Y ≫ k) :=
          Category.assoc _ _ _
  rw [hMVred' _ _ _ _, red0_nat' _ _]
  erw [hzero]
  simp only [← CategoryTheory.Functor.map_comp]
  rfl

end HodgeAtoms
