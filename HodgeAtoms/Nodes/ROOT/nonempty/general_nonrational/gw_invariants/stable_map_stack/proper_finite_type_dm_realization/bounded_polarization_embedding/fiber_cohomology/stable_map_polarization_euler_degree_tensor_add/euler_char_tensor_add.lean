module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Devissage
import StacksFrontier.AlgebraicGeometry.EulerCharTruncation.Basic
import StacksFrontier.AlgebraicGeometry.AmpleDegreeCriterion.CurveInputs
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.Module.Opens
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
import StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
import StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.SheafComparisonUnconditional
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingDimensionDuality
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.SpecFieldSplitting
import StacksFrontier.AlgebraicGeometry.CoherentOfFiniteType

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On the total space of a pointed prestable family over a field `K`, the truncated Euler
characteristic satisfies `χ(L ⊗ M) + χ(𝒪) = χ(L) + χ(M)` for invertible sheaves `L`, `M`. -/
@[blueprint "stable_map_polarization_euler_degree_tensor_add.euler_char_tensor_add"]
theorem prestableTotal_eulerCharBelow_tensor_add
    (K : Type u) [Field K] (n : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (L M : InvertibleSheaf P.total) :
    Scheme.Modules.eulerCharBelow K P.total (InvertibleSheaf.tensorProduct L M).obj 2 +
        Scheme.Modules.eulerCharBelow K P.total (InvertibleSheaf.trivial P.total).obj 2 =
      Scheme.Modules.eulerCharBelow K P.total L.obj 2 +
        Scheme.Modules.eulerCharBelow K P.total M.obj 2 := by
  -- The total space is locally Noetherian (finite presentation over a field),
  -- proper, and of Krull dimension at most one (syntomic of relative dimension one).
  haveI : IsLocallyNoetherian P.total := LocallyOfFiniteType.isLocallyNoetherian P.toBase
  have hdim : topologicalKrullDim P.total ≤ 1 := by
    have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE
      (d := 1) P.toBase
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_spec_field] at h
    simpa using h
  -- An invertible sheaf has rank one, from its rank-one local trivializations.
  have hrank : ∀ (A : InvertibleSheaf P.total),
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank A.obj 1 := by
    intro A
    obtain ⟨q, hq⟩ := A.property.exists_isInvertible
    refine ⟨q, hq.isLocallyFreeData, fun i => ?_⟩
    haveI : Nonempty (q.generators i).I := hq.basisNonempty i
    haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    haveI : Unique (q.generators i).I :=
      ⟨⟨(hq.basisNonempty i).some⟩, fun a => Subsingleton.elim a _⟩
    exact ⟨Equiv.ofUnique _ _⟩
  have hcoh : ∀ (A : InvertibleSheaf P.total), Stacks.Root.SheafOfModules.IsCoherent A.obj := by
    intro A
    haveI := hrank A
    exact Stacks.AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank A.obj 1
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L.obj 1 := hrank L
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank M.obj 1 := hrank M
  haveI : Stacks.Root.SheafOfModules.IsCoherent L.obj := hcoh L
  haveI : Stacks.Root.SheafOfModules.IsCoherent M.obj := hcoh M
  haveI : Stacks.Root.SheafOfModules.IsCoherent (InvertibleSheaf.tensorProduct L M).obj :=
    hcoh (InvertibleSheaf.tensorProduct L M)
  have hO : Stacks.Root.SheafOfModules.IsCoherent (SheafOfModules.unit P.total.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  haveI : Stacks.Root.SheafOfModules.IsCoherent (SheafOfModules.unit P.total.ringCatSheaf) := hO
  have hcLM : Stacks.Root.SheafOfModules.IsCoherent
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨P.total.toRingedSpace.presheaf, P.total.toRingedSpace.IsSheaf⟩).obj L.obj).obj
        M.obj)) :=
    @Stacks.AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent P.total.toRingedSpace
      L.obj M.obj (hcoh L) (hcoh M)
  have hcLunit : Stacks.Root.SheafOfModules.IsCoherent
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨P.total.toRingedSpace.presheaf, P.total.toRingedSpace.IsSheaf⟩).obj L.obj).obj
        (SheafOfModules.unit P.total.ringCatSheaf))) :=
    @Stacks.AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent P.total.toRingedSpace
      L.obj _ (hcoh L) hO
  have hcMunit : Stacks.Root.SheafOfModules.IsCoherent
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨P.total.toRingedSpace.presheaf, P.total.toRingedSpace.IsSheaf⟩).obj M.obj).obj
        (SheafOfModules.unit P.total.ringCatSheaf))) :=
    @Stacks.AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent P.total.toRingedSpace
      M.obj _ (hcoh M) hO
  have hcEVunit : Stacks.Root.SheafOfModules.IsCoherent
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨P.total.toRingedSpace.presheaf, P.total.toRingedSpace.IsSheaf⟩).obj
        ((((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨P.total.toRingedSpace.presheaf, P.total.toRingedSpace.IsSheaf⟩).obj L.obj).obj
          M.obj))).obj (SheafOfModules.unit P.total.ringCatSheaf))) :=
    @Stacks.AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent P.total.toRingedSpace
      _ _ hcLM hO

  -- Bridge, degree zero: both Euler characteristics see global sections.
  have hfin0 : ∀ (F : P.total.Modules),
      Module.finrank K (Stacks.AlgebraicGeometry.cohomologyOverField K P.toBase F 0) =
        Module.finrank K (Scheme.Modules.Cohomology F 0) := by
    intro F
    have hφ : ((Scheme.ΓSpecIso (.of K)).inv ≫ P.toBase.appTop).hom =
        Scheme.Modules.baseRingToGlobalSections K P.total := by
      ext a
      simp [Scheme.Modules.baseRingToGlobalSections_apply]
    have e : ((Stacks.AlgebraicGeometry.globalSectionsOver P.toBase).obj F) ≃ₗ[K] Γ(F, ⊤) :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        map_add' := fun x y => rfl
        map_smul' := fun a x => by
          set y : Γ(F, ⊤) := x with hy
          show ((Scheme.ΓSpecIso (.of K)).inv ≫ P.toBase.appTop).hom a • y =
            Scheme.Modules.baseRingToGlobalSections K P.total a • y
          rw [hφ] }
    exact (Stacks.AlgebraicGeometry.cohomologyOverFieldZeroLinearEquivGlobalSectionsOver P.toBase F).finrank_eq.trans
      (e.finrank_eq.trans
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv K P.total F).finrank_eq.symm)
  -- Bridge, degree one: the scalar action on both sides is induced by
  -- multiplication by the corresponding global function.
  have hlin1 : ∀ (F : P.total.Modules),
      Stacks.AlgebraicGeometry.cohomologyOverField K P.toBase F 1 ≃ₗ[K] Scheme.Modules.Cohomology F 1 := by
    intro F
    have hscalar : ∀ r : Γ(P.total, ⊤),
        Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo F r = F.globalSectionsSmul r := by
      intro r
      apply Scheme.Modules.hom_ext
      intro U
      ext s
      rw [Scheme.Modules.globalSectionsSmul_app]
      have h := Stacks.SheafOfModules.smul_val_app P.total.ringCatSheaf
        (Γ(P.total, ⊤)) ⊤ CategoryTheory.Limits.isTerminalTop (RingHom.id _) r (𝟙 F)
        (Opposite.op U) s
      simp only [Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo]
      convert h using 1
      · rfl
      · rfl
      · rfl
    have hfield : ∀ a : K, Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar K P.toBase a =
        Scheme.Modules.baseRingToGlobalSections K P.total a := by
      intro a
      rw [Scheme.Modules.baseRingToGlobalSections_apply]
      simp [Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar, Scheme.Hom.app_eq_appLE]
    let e : Stacks.AlgebraicGeometry.cohomologyOverField K P.toBase F 1 ≃+ Scheme.Modules.Cohomology F 1 :=
      (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K P.toBase F 1).trans
        ((Stacks.AlgebraicGeometry.hgroupIsoSheafCohomology F ⊤ 0).addCommGroupIsoToAddEquiv.trans
          (Scheme.Modules.cohomologyOnTopIso F 1).addCommGroupIsoToAddEquiv)
    have he : ∀ x, e x = (Scheme.Modules.cohomologyOnTopIso F 1).hom
        ((Stacks.AlgebraicGeometry.hgroupIsoSheafCohomology F ⊤ 0).hom
          ((Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K P.toBase F 1) x)) :=
      fun x => rfl
    refine { toAddEquiv := e, map_smul' := ?_ }
    intro a v
    show e (a • v) = a • e v
    rw [he, he, Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup_smul]
    have hnat := CategoryTheory.ConcreteCategory.congr_hom
      (Stacks.AlgebraicGeometry.hgroupIsoSheafCohomology_hom_naturality
        (Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo F
          (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar K P.toBase a)) ⊤ 0)
      ((Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K P.toBase F 1) v)
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at hnat
    rw [hnat, Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap,
      hscalar, hfield, Scheme.Modules.base_smul_cohomology, Scheme.Modules.cohomology_smul]
  -- The Stacks Euler characteristic is the truncated one in degrees `< 2`:
  -- cohomology vanishes above degree one on a scheme of dimension at most one.
  have hbridge : ∀ (F : P.total.Modules) [Stacks.Root.SheafOfModules.IsCoherent F],
      Stacks.AlgebraicGeometry.eulerCharacteristic K P.toBase F =
        Scheme.Modules.eulerCharBelow K P.total F 2 := by
    intro F _
    rw [Stacks.AlgebraicGeometry.eulerCharacteristic_eq_sub_of_isZero K P.toBase F
      (fun m hm => Stacks.AlgebraicGeometry.isZero_cohomologyOverField_two_le K P.toBase hdim F m hm),
      Scheme.Modules.eulerCharBelow_two, hfin0 F, (hlin1 F).finrank_eq]
  -- Tensoring with the structure sheaf, and the tensor product of the two
  -- invertible sheaves, in the sheafTensor spelling.
  have htens : ∀ (E : P.total.Modules),
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨P.total.toRingedSpace.presheaf, P.total.toRingedSpace.IsSheaf⟩).obj E).obj
        (SheafOfModules.unit P.total.ringCatSheaf))) ≅ E :=
    fun E => Stacks.SheafOfModules.Tensor.sheafTensorUnitIso _ E
  have htensLM :
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨P.total.toRingedSpace.presheaf, P.total.toRingedSpace.IsSheaf⟩).obj L.obj).obj
        M.obj)) ≅ (InvertibleSheaf.tensorProduct L M).obj :=
    (Stacks.SheafOfModules.Tensor.sheafTensorObjIso _ L.obj M.obj).trans
      ((TauCeti.SheafOfModules.tensorProductIso P.total.sheaf L.obj M.obj).symm.trans
        (eqToIso (InvertibleSheaf.tensorProduct_obj L M).symm))
  -- The tensor Euler identity at the structure sheaf, transported to `eulerCharBelow`.
  have key := Stacks.AlgebraicGeometry.eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCoherent K P.toBase hdim
    L.obj M.obj 1 1 (SheafOfModules.unit P.total.ringCatSheaf) hO hcLunit hcMunit hcEVunit
  have key2 : Stacks.AlgebraicGeometry.eulerCharacteristic K P.toBase (InvertibleSheaf.tensorProduct L M).obj +
        Stacks.AlgebraicGeometry.eulerCharacteristic K P.toBase (SheafOfModules.unit P.total.ringCatSheaf) =
      Stacks.AlgebraicGeometry.eulerCharacteristic K P.toBase L.obj + Stacks.AlgebraicGeometry.eulerCharacteristic K P.toBase M.obj := by
    rw [← @Stacks.AlgebraicGeometry.eulerCharacteristic_eq_of_iso K _ _ P.toBase _ _ _ hcEVunit
        (hcoh (InvertibleSheaf.tensorProduct L M)) ((htens _).trans htensLM),
      ← @Stacks.AlgebraicGeometry.eulerCharacteristic_eq_of_iso K _ _ P.toBase _ _ _ hcLunit
        (hcoh L) (htens L.obj),
      ← @Stacks.AlgebraicGeometry.eulerCharacteristic_eq_of_iso K _ _ P.toBase _ _ _ hcMunit
        (hcoh M) (htens M.obj)]
    simpa using key
  have hb1 := hbridge (InvertibleSheaf.tensorProduct L M).obj
  have hb2 := hbridge (SheafOfModules.unit P.total.ringCatSheaf)
  have hb3 := hbridge L.obj
  have hb4 := hbridge M.obj
  rw [Scheme.Modules.eulerCharBelow_congr K
    ((eqToIso (InvertibleSheaf.trivial_obj P.total)).trans
      (TauCeti.SheafOfModules.freePUnitIsoUnit P.total.ringCatSheaf)) 2]
  linarith

end HodgeAtoms
