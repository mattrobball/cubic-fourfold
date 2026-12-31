module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.descended_objcomp_identification
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.AlgebraicTopology.Singular.Reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.oriented_generator_mv_interchange

public section

namespace HodgeAtoms

open CategoryTheory Limits Metric

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
  {F : C ⥤ D} [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [F.PreservesHomology] {R : C}

/-- The singular homology ObjComp identification in degree `1` intertwines the oriented
sphere generator iso read in ordinary singular homology: after identifying homology
with coefficients in `F.obj R`, the generator selected by an orientation of a real
inner product space of dimension `1 + 1`, read through the reduced-to-ordinary
identification, is `F` applied to the same generator read through the same
identification. -/
@[blueprint "oriented_generator_identification_sphere"]
theorem objCompIso_sphereIsoOfOrientation_hom {E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o : Orientation ℝ E (Fin (1 + 1))) (hE : Module.finrank ℝ E = 1 + 1) :
    (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).hom.app
        (TopCat.of (sphere (0 : E) 1)) ≫
      ((TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).inv.app
          (TopCat.of (sphere (0 : E) 1)) ≫
        (TauCeti.reducedSingularHomologySphereIsoOfOrientation (F.obj R) o hE).hom) =
    F.map ((TauCeti.reducedSingularHomologySuccIso R 0).inv.app
        (TopCat.of (sphere (0 : E) 1)) ≫
      (TauCeti.reducedSingularHomologySphereIsoOfOrientation R o hE).hom) := by
  haveI : HasUniqueDiv E := HasUniqueDiv.of_isTorsionFree ℝ E
  let b : OrthonormalBasis (Fin (1 + 1)) ℝ E := o.finOrthonormalBasis (by norm_num) hE
  have hb : b.toBasis.orientation = o :=
    Orientation.finOrthonormalBasis_orientation (by norm_num) hE o
  rw [TauCeti.reducedSingularHomologySphereIsoOfOrientation_eq (F.obj R) o hE b hb,
    TauCeti.reducedSingularHomologySphereIsoOfOrientation_eq R o hE b hb]
  -- Skeleton: decompose the sphere iso at the last basis vector.
  have hsuccFR :
      (TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).inv.app
          (TopCat.of (sphere (0 : E) 1)) ≫
        (TauCeti.reducedSingularHomologySphereIso (F.obj R) b).hom =
      TopCat.reducedMayerVietorisδ (F.obj R) (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (TauCeti.compl_singleton_union_compl_singleton_neg one_ne_zero
            ⟨b (Fin.last (0 + 1)), by simp⟩) 0 ≫
        (TauCeti.reducedSingularHomologyFunctor (F.obj R) 0).map
          (TopCat.ofHom (TauCeti.equatorHomotopyEquiv ⟨b (Fin.last (0 + 1)), by simp⟩).toFun) ≫
        (TauCeti.reducedSingularHomologySphereIso (F.obj R) b.orthogonalLast).hom := by
    rw [TauCeti.reducedSingularHomologySphereIso_succ, Iso.trans_hom,
      TauCeti.reducedSingularHomologySphereSuccIso_hom]
    have hι : (TauCeti.reducedSingularHomologySuccIso (F.obj R) 0).inv.app
          (TopCat.of (sphere (0 : E) 1)) ≫
        (TauCeti.reducedSingularHomologyι (F.obj R) 1).app
          (TopCat.of (sphere (0 : E) 1)) = 𝟙 _ := by
      have h := Iso.inv_hom_id_app (TauCeti.reducedSingularHomologySuccIso (F.obj R) 0)
        (TopCat.of (sphere (0 : E) 1))
      rwa [TauCeti.reducedSingularHomologySuccIso_hom] at h
    simp only [← Category.assoc, hι, Category.id_comp]
    rfl
  have hsuccR :
      (TauCeti.reducedSingularHomologySuccIso R 0).inv.app
          (TopCat.of (sphere (0 : E) 1)) ≫
        (TauCeti.reducedSingularHomologySphereIso R b).hom =
      TopCat.reducedMayerVietorisδ R (X := TopCat.of (sphere (0 : E) 1))
          isOpen_compl_singleton isOpen_compl_singleton
          (TauCeti.compl_singleton_union_compl_singleton_neg one_ne_zero
            ⟨b (Fin.last (0 + 1)), by simp⟩) 0 ≫
        (TauCeti.reducedSingularHomologyFunctor R 0).map
          (TopCat.ofHom (TauCeti.equatorHomotopyEquiv ⟨b (Fin.last (0 + 1)), by simp⟩).toFun) ≫
        (TauCeti.reducedSingularHomologySphereIso R b.orthogonalLast).hom := by
    rw [TauCeti.reducedSingularHomologySphereIso_succ, Iso.trans_hom,
      TauCeti.reducedSingularHomologySphereSuccIso_hom]
    have hι : (TauCeti.reducedSingularHomologySuccIso R 0).inv.app
          (TopCat.of (sphere (0 : E) 1)) ≫
        (TauCeti.reducedSingularHomologyι R 1).app
          (TopCat.of (sphere (0 : E) 1)) = 𝟙 _ := by
      have h := Iso.inv_hom_id_app (TauCeti.reducedSingularHomologySuccIso R 0)
        (TopCat.of (sphere (0 : E) 1))
      rwa [TauCeti.reducedSingularHomologySuccIso_hom] at h
    simp only [← Category.assoc, hι, Category.id_comp]
    rfl
  -- The equator iso is the zero-sphere iso at the first remaining basis vector.
  have hzeroFR :
      (TauCeti.reducedSingularHomologySphereIso (F.obj R) b.orthogonalLast).hom =
        (TauCeti.reducedSingularHomologySphereZeroIso (F.obj R)
          ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
          ⟨b.orthogonalLast 0, by simp⟩).hom := by
    rw [TauCeti.reducedSingularHomologySphereIso_zero]
  have hzeroR :
      (TauCeti.reducedSingularHomologySphereIso R b.orthogonalLast).hom =
        (TauCeti.reducedSingularHomologySphereZeroIso R
          ((Module.finrank_eq_card_basis b.orthogonalLast.toBasis).trans (by simp))
          ⟨b.orthogonalLast 0, by simp⟩).hom := by
    rw [TauCeti.reducedSingularHomologySphereIso_zero]
  rw [hsuccFR, hsuccR, hzeroFR, hzeroR]
  exact objCompIso_reducedMayerVietorisδ_equator_zeroSphere_hom (F := F) (R := R) b

end HodgeAtoms
