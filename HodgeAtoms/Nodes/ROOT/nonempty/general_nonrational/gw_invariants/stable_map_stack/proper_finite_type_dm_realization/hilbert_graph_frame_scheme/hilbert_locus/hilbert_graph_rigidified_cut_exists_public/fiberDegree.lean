module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.FiberwiseStableTrivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_fiber_condition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Tensor
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import StacksFrontier.AlgebraicGeometry.Etale.ElementaryNeighborhood.ProjectiveSectionsAlongFibre
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.GraphCodimension
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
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
import StacksFrontier.AlgebraicGeometry.Curves.GenusOne.Basic
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.BaseChangeDegree
import StacksFrontier.AlgebraicGeometry.Spaces.VanishingAboveTheDimension

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

local notation "πΓ(" I ", " s ", " w ")" => Scheme.IdealSheafData.subschemeι I ≫ pullback.fst s w
local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "P" e => relativeProjectiveE Base e

/-- On a proper scheme of Krull dimension at most one over a field, the truncated Euler
characteristic satisfies `χ(L ⊗ M) + χ(𝒪) = χ(L) + χ(M)` for invertible sheaves `L`,
`M`. Adapted from `prestableTotal_eulerCharBelow_tensor_add`, which needs only dimension
at most one and coherence, not connectedness of fibers. -/
theorem eulerCharBelow_tensor_add_of_dim_le_one {K : Type 0} [Field K] {X : Scheme.{0}}
    [X.Over (Spec (.of K))] [IsProper (X ↘ Spec (.of K))] [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 1) (L M : InvertibleSheaf X) :
    Scheme.Modules.eulerCharBelow K X (InvertibleSheaf.tensorProduct L M).obj 2 +
        Scheme.Modules.eulerCharBelow K X (InvertibleSheaf.trivial X).obj 2 =
      Scheme.Modules.eulerCharBelow K X L.obj 2 +
        Scheme.Modules.eulerCharBelow K X M.obj 2 := by
  -- An invertible sheaf has rank one, from its rank-one local trivializations.
  have hrank : ∀ (A : InvertibleSheaf X),
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank A.obj 1 := by
    intro A
    obtain ⟨q, hq⟩ := A.property.exists_isInvertible
    refine ⟨q, hq.isLocallyFreeData, fun i => ?_⟩
    haveI : Nonempty (q.generators i).I := hq.basisNonempty i
    haveI : Subsingleton (q.generators i).I := hq.basisSubsingleton i
    haveI : Unique (q.generators i).I :=
      ⟨⟨(hq.basisNonempty i).some⟩, fun a => Subsingleton.elim a _⟩
    exact ⟨Equiv.ofUnique _ _⟩
  have hcoh : ∀ (A : InvertibleSheaf X), Stacks.Root.SheafOfModules.IsCoherent A.obj := by
    intro A
    haveI := hrank A
    exact Stacks.AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank A.obj 1
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L.obj 1 := hrank L
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank M.obj 1 := hrank M
  haveI : Stacks.Root.SheafOfModules.IsCoherent L.obj := hcoh L
  haveI : Stacks.Root.SheafOfModules.IsCoherent M.obj := hcoh M
  haveI : Stacks.Root.SheafOfModules.IsCoherent (InvertibleSheaf.tensorProduct L M).obj :=
    hcoh (InvertibleSheaf.tensorProduct L M)
  have hO : Stacks.Root.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
  haveI : Stacks.Root.SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) := hO
  have hcLM : Stacks.Root.SheafOfModules.IsCoherent
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L.obj).obj
        M.obj)) :=
    @Stacks.AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace
      L.obj M.obj (hcoh L) (hcoh M)
  have hcLunit : Stacks.Root.SheafOfModules.IsCoherent
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L.obj).obj
        (SheafOfModules.unit X.ringCatSheaf))) :=
    @Stacks.AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace
      L.obj _ (hcoh L) hO
  have hcMunit : Stacks.Root.SheafOfModules.IsCoherent
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj M.obj).obj
        (SheafOfModules.unit X.ringCatSheaf))) :=
    @Stacks.AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace
      M.obj _ (hcoh M) hO
  have hcEVunit : Stacks.Root.SheafOfModules.IsCoherent
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj
        ((((Stacks.SheafOfModules.Tensor.sheafTensor
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L.obj).obj
          M.obj))).obj (SheafOfModules.unit X.ringCatSheaf))) :=
    @Stacks.AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace
      _ _ hcLM hO
  -- Bridge, degree zero: both Euler characteristics see global sections.
  have hfin0 : ∀ (F : X.Modules),
      Module.finrank K (Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F 0) =
        Module.finrank K (Scheme.Modules.Cohomology F 0) := by
    intro F
    have hφ : ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom =
        Scheme.Modules.baseRingToGlobalSections K X := by
      ext a
      simp [Scheme.Modules.baseRingToGlobalSections_apply]
    have e : ((Stacks.AlgebraicGeometry.globalSectionsOver (X ↘ Spec (.of K))).obj F) ≃ₗ[K] Γ(F, ⊤) :=
      { toFun := fun x => x
        invFun := fun x => x
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        map_add' := fun x y => rfl
        map_smul' := fun a x => by
          set y : Γ(F, ⊤) := x with hy
          show ((Scheme.ΓSpecIso (.of K)).inv ≫ (X ↘ Spec (.of K)).appTop).hom a • y =
            Scheme.Modules.baseRingToGlobalSections K X a • y
          rw [hφ] }
    exact (Stacks.AlgebraicGeometry.cohomologyOverFieldZeroLinearEquivGlobalSectionsOver (X ↘ Spec (.of K)) F).finrank_eq.trans
      (e.finrank_eq.trans
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv K X F).finrank_eq.symm)
  -- Bridge, degree one: the scalar action on both sides is induced by
  -- multiplication by the corresponding global function.
  have hlin1 : ∀ (F : X.Modules),
      Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F 1 ≃ₗ[K] Scheme.Modules.Cohomology F 1 := by
    intro F
    have hscalar : ∀ r : Γ(X, ⊤),
        Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo F r = F.globalSectionsSmul r := by
      intro r
      apply Scheme.Modules.hom_ext
      intro U
      ext s
      rw [Scheme.Modules.globalSectionsSmul_app]
      have h := Stacks.SheafOfModules.smul_val_app X.ringCatSheaf
        (Γ(X, ⊤)) ⊤ CategoryTheory.Limits.isTerminalTop (RingHom.id _) r (𝟙 F)
        (Opposite.op U) s
      simp only [Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo]
      convert h using 1
      · rfl
      · rfl
      · rfl
    have hfield : ∀ a : K, Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar K (X ↘ Spec (.of K)) a =
        Scheme.Modules.baseRingToGlobalSections K X a := by
      intro a
      rw [Scheme.Modules.baseRingToGlobalSections_apply]
      simp [Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar, Scheme.Hom.app_eq_appLE]
    let e : Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F 1 ≃+ Scheme.Modules.Cohomology F 1 :=
      (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K (X ↘ Spec (.of K)) F 1).trans
        ((Stacks.AlgebraicGeometry.hgroupIsoSheafCohomology F ⊤ 0).addCommGroupIsoToAddEquiv.trans
          (Scheme.Modules.cohomologyOnTopIso F 1).addCommGroupIsoToAddEquiv)
    have he : ∀ x, e x = (Scheme.Modules.cohomologyOnTopIso F 1).hom
        ((Stacks.AlgebraicGeometry.hgroupIsoSheafCohomology F ⊤ 0).hom
          ((Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K (X ↘ Spec (.of K)) F 1) x)) :=
      fun x => rfl
    refine { toAddEquiv := e, map_smul' := ?_ }
    intro a v
    show e (a • v) = a • e v
    rw [he, he, Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup_smul]
    have hnat := CategoryTheory.ConcreteCategory.congr_hom
      (Stacks.AlgebraicGeometry.hgroupIsoSheafCohomology_hom_naturality
        (Stacks.AlgebraicGeometry.CohomologyScalars.scalarEndo F
          (Stacks.AlgebraicGeometry.CohomologyScalars.fieldScalar K (X ↘ Spec (.of K)) a)) ⊤ 0)
      ((Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K (X ↘ Spec (.of K)) F 1) v)
    simp only [CategoryTheory.ConcreteCategory.comp_apply] at hnat
    rw [hnat, Scheme.Modules.cohomologyOnTopIso_hom_cohomologyOnMap,
      hscalar, hfield, Scheme.Modules.base_smul_cohomology, Scheme.Modules.cohomology_smul]
  -- The Stacks Euler characteristic is the truncated one in degrees `< 2`:
  -- cohomology vanishes above degree one on a scheme of dimension at most one.
  have hbridge : ∀ (F : X.Modules) [Stacks.Root.SheafOfModules.IsCoherent F],
      Stacks.AlgebraicGeometry.eulerCharacteristic K (X ↘ Spec (.of K)) F =
        Scheme.Modules.eulerCharBelow K X F 2 := by
    intro F _
    rw [Stacks.AlgebraicGeometry.eulerCharacteristic_eq_sub_of_isZero K (X ↘ Spec (.of K)) F
      (fun m hm => Stacks.AlgebraicGeometry.isZero_cohomologyOverField_two_le K (X ↘ Spec (.of K)) hdim F m hm),
      Scheme.Modules.eulerCharBelow_two, hfin0 F, (hlin1 F).finrank_eq]
  -- Tensoring with the structure sheaf, and the tensor product of the two
  -- invertible sheaves, in the sheafTensor spelling.
  have htens : ∀ (E : X.Modules),
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj E).obj
        (SheafOfModules.unit X.ringCatSheaf))) ≅ E :=
    fun E => Stacks.SheafOfModules.Tensor.sheafTensorUnitIso _ E
  have htensLM :
      ((((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj L.obj).obj
        M.obj)) ≅ (InvertibleSheaf.tensorProduct L M).obj :=
    (Stacks.SheafOfModules.Tensor.sheafTensorObjIso _ L.obj M.obj).trans
      ((TauCeti.SheafOfModules.tensorProductIso X.sheaf L.obj M.obj).symm.trans
        (eqToIso (InvertibleSheaf.tensorProduct_obj L M).symm))
  -- The tensor Euler identity at the structure sheaf, transported to `eulerCharBelow`.
  have key := Stacks.AlgebraicGeometry.eulerCharacteristic_tensorSheaf_tensorSheaf_add_of_isCoherent K (X ↘ Spec (.of K)) hdim
    L.obj M.obj 1 1 (SheafOfModules.unit X.ringCatSheaf) hO hcLunit hcMunit hcEVunit
  have key2 : Stacks.AlgebraicGeometry.eulerCharacteristic K (X ↘ Spec (.of K)) (InvertibleSheaf.tensorProduct L M).obj +
        Stacks.AlgebraicGeometry.eulerCharacteristic K (X ↘ Spec (.of K)) (SheafOfModules.unit X.ringCatSheaf) =
      Stacks.AlgebraicGeometry.eulerCharacteristic K (X ↘ Spec (.of K)) L.obj + Stacks.AlgebraicGeometry.eulerCharacteristic K (X ↘ Spec (.of K)) M.obj := by
    rw [← @Stacks.AlgebraicGeometry.eulerCharacteristic_eq_of_iso K _ _ (X ↘ Spec (.of K)) _ _ _ hcEVunit
        (hcoh (InvertibleSheaf.tensorProduct L M)) ((htens _).trans htensLM),
      ← @Stacks.AlgebraicGeometry.eulerCharacteristic_eq_of_iso K _ _ (X ↘ Spec (.of K)) _ _ _ hcLunit
        (hcoh L) (htens L.obj),
      ← @Stacks.AlgebraicGeometry.eulerCharacteristic_eq_of_iso K _ _ (X ↘ Spec (.of K)) _ _ _ hcMunit
        (hcoh M) (htens M.obj)]
    simpa using key
  have hb1 := hbridge (InvertibleSheaf.tensorProduct L M).obj
  have hb2 := hbridge (SheafOfModules.unit X.ringCatSheaf)
  have hb3 := hbridge L.obj
  have hb4 := hbridge M.obj
  rw [Scheme.Modules.eulerCharBelow_congr K
    ((eqToIso (InvertibleSheaf.trivial_obj X)).trans
      (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf)) 2]
  linarith

/-- The Euler characteristic of the structure sheaf and the Euler degrees of two
twisting bundles pulled back to a closed subscheme of dimension at most one are read
off from a bihomogeneous Hilbert polynomial of the pushforward of the structure
sheaf: the constant term is `1` and the two degrees are the coefficients. -/
@[blueprint "hilbert_graph_fiber_euler_degrees"]
theorem eulerDegrees_of_hilbertPoly {K : Type 0} [Field K] {Γ W : Scheme.{0}}
    [Γ.Over (Spec (.of K))] [W.Over (Spec (.of K))]
    [IsGrothendieckProjective (W ↘ Spec (.of K))]
    [IsProper (Γ ↘ Spec (.of K))] [IsLocallyNoetherian Γ]
    (eΓ : Γ ⟶ W) [IsClosedImmersion eΓ] [Scheme.Hom.IsOver eΓ (Spec (.of K))]
    (hdim : topologicalKrullDim Γ ≤ 1)
    (L₁ L₂ : InvertibleSheaf W) (e d : ℕ)
    (hPoly : HodgeAtoms.HasBihomogeneousHilbertPolynomial K W
      ((Scheme.Modules.pushforward eΓ).obj (SheafOfModules.unit Γ.ringCatSheaf)) L₁ L₂
      (graphPolynomial (R := ℚ) e d)) :
    Scheme.Modules.eulerCharBelow K Γ (InvertibleSheaf.trivial Γ).obj 2 = 1 ∧
      ((InvertibleSheaf.pullback eΓ).obj L₁).eulerDegree K = (e : ℤ) ∧
      ((InvertibleSheaf.pullback eΓ).obj L₂).eulerDegree K = (d : ℤ) := by
  obtain ⟨-, N, hN⟩ := hPoly
  set M₁ : InvertibleSheaf Γ := (InvertibleSheaf.pullback eΓ).obj L₁ with hM₁
  set M₂ : InvertibleSheaf Γ := (InvertibleSheaf.pullback eΓ).obj L₂ with hM₂
  have hfinrank : ∀ (G : Γ.Modules) (i : ℕ),
      Module.finrank K (Scheme.Modules.Cohomology ((Scheme.Modules.pushforward eΓ).obj G) i) =
        Module.finrank K (Scheme.Modules.Cohomology G i) :=
    fun G i => Scheme.Hom.finrank_cohomology_pushforward eΓ K G i
  have hiso3 : ∀ m₁ m₂ : ℕ,
      bihomogeneousTwist W ((Scheme.Modules.pushforward eΓ).obj
          (SheafOfModules.unit Γ.ringCatSheaf)) L₁ L₂ m₁ m₂ ≅
        (Scheme.Modules.pushforward eΓ).obj
          (bihomogeneousTwist Γ (SheafOfModules.unit Γ.ringCatSheaf) M₁ M₂ m₁ m₂) := by
    intro m₁ m₂
    have hPB : ∀ (L : InvertibleSheaf W) (m : ℕ),
        (Scheme.Modules.pullback eΓ).obj (TauCeti.tensorPow L m).obj ≅
          (TauCeti.tensorPow ((InvertibleSheaf.pullback eΓ).obj L) m).obj :=
      fun L m => (eqToIso (InvertibleSheaf.pullback_obj_obj eΓ (TauCeti.tensorPow L m))).symm ≪≫
        (SheafOfModules.isInvertible Γ).ι.mapIso
          ((InvertibleSheaf.pullback eΓ).mapTensorPowIso L m)
    have step1 : TauCeti.SheafOfModules.tensorProduct W.sheaf
        ((Scheme.Modules.pushforward eΓ).obj (SheafOfModules.unit Γ.ringCatSheaf))
        (TauCeti.tensorPow L₁ m₁).obj ≅
        (Scheme.Modules.pushforward eΓ).obj
          (TauCeti.SheafOfModules.tensorProduct Γ.sheaf (SheafOfModules.unit Γ.ringCatSheaf)
            (TauCeti.tensorPow M₁ m₁).obj) :=
      (TauCeti.SheafOfModules.tensorProductIso W.sheaf _ _) ≪≫
        (_root_.SheafOfModules.tensorUnderlyingIso _ _).symm ≪≫
        (eΓ.pushforwardTensorPullbackIso _
          ((InvertibleSheaf.toFiniteLocallyFree W).obj (TauCeti.tensorPow L₁ m₁))) ≪≫
        (Scheme.Modules.pushforward eΓ).mapIso
          (MonoidalCategory.tensorIso (Iso.refl _) (hPB L₁ m₁)) ≪≫
        (Scheme.Modules.pushforward eΓ).mapIso
          (_root_.SheafOfModules.tensorUnderlyingIso _ _) ≪≫
        (Scheme.Modules.pushforward eΓ).mapIso
          (TauCeti.SheafOfModules.tensorProductIso Γ.sheaf _ _).symm
    unfold bihomogeneousTwist
    exact (TauCeti.SheafOfModules.tensorProductCongrLeft W.sheaf step1) ≪≫
      (TauCeti.SheafOfModules.tensorProductIso W.sheaf _ _) ≪≫
      (_root_.SheafOfModules.tensorUnderlyingIso _ _).symm ≪≫
      (eΓ.pushforwardTensorPullbackIso _
        ((InvertibleSheaf.toFiniteLocallyFree W).obj (TauCeti.tensorPow L₂ m₂))) ≪≫
      (Scheme.Modules.pushforward eΓ).mapIso
        (MonoidalCategory.tensorIso (Iso.refl _) (hPB L₂ m₂)) ≪≫
      (Scheme.Modules.pushforward eΓ).mapIso
        (_root_.SheafOfModules.tensorUnderlyingIso _ _) ≪≫
      (Scheme.Modules.pushforward eΓ).mapIso
        (TauCeti.SheafOfModules.tensorProductIso Γ.sheaf _ _).symm
  have htransport : ∀ (m₁ m₂ n0 : ℕ),
      Scheme.Modules.eulerCharBelow K W
          (bihomogeneousTwist W ((Scheme.Modules.pushforward eΓ).obj
            (SheafOfModules.unit Γ.ringCatSheaf)) L₁ L₂ m₁ m₂) n0 =
        Scheme.Modules.eulerCharBelow K Γ
          (bihomogeneousTwist Γ (SheafOfModules.unit Γ.ringCatSheaf) M₁ M₂ m₁ m₂) n0 := by
    intro m₁ m₂ n0
    rw [Scheme.Modules.eulerCharBelow_congr K (hiso3 m₁ m₂) n0,
      Scheme.Modules.eulerCharBelow_def, Scheme.Modules.eulerCharBelow_def]
    apply Finset.sum_congr rfl
    intro i _
    rw [hfinrank]
  have hcut : ∀ (G : Γ.Modules) [G.IsQuasicoherent] (n0 : ℕ)
      (hvan0 : ∀ i, n0 ≤ i → Module.finrank K (Scheme.Modules.Cohomology G i) = 0),
      Scheme.Modules.eulerCharBelow K Γ G n0 = Scheme.Modules.eulerCharBelow K Γ G 2 := by
    intro G _ n0 hvan0
    have hvan2 : ∀ i, 2 ≤ i → Module.finrank K (Scheme.Modules.Cohomology G i) = 0 := by
      intro i hi
      haveI : CompactSpace Γ :=
        QuasiCompact.compactSpace_of_compactSpace (Γ ↘ Spec (.of K))
      haveI : QuasiSeparatedSpace Γ := inferInstance
      haveI : Subsingleton (Scheme.Modules.Cohomology G i) := by
        have h := Stacks.AlgebraicGeometry.subsingleton_zariskiCohomology_of_topologicalKrullDim_le
          Γ ((_root_.SheafOfModules.toSheaf Γ.ringCatSheaf).obj G) 1 i
          (by exact_mod_cast hdim) (by omega)
        exact (Equiv.ofBijective _
          (ConcreteCategory.bijective_of_isIso
            (Scheme.Modules.cohomologyOnTopIso G i).hom)).subsingleton_congr.mp h
      exact Module.finrank_zero_of_subsingleton
    rw [Scheme.Modules.eulerCharBelow_def, Scheme.Modules.eulerCharBelow_def]
    by_cases hle : n0 ≤ 2
    · exact Finset.sum_subset
        (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (hx.trans_le hle)))
        (fun i hi2 hin0 => by
          simp only [Finset.mem_range] at hi2 hin0
          rw [hvan0 i (by omega)]
          simp)
    · push_neg at hle
      exact (Finset.sum_subset
        (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (hx.trans_le hle.le)))
        (fun i hin0 hi2 => by
          simp only [Finset.mem_range] at hi2 hin0
          rw [hvan2 i (by omega)]
          simp)).symm
  have hiso_twist : ∀ m₁ m₂ : ℕ,
      (InvertibleSheaf.tensorProduct (TauCeti.tensorPow M₁ m₁)
        (TauCeti.tensorPow M₂ m₂)).obj ≅
        bihomogeneousTwist Γ (SheafOfModules.unit Γ.ringCatSheaf) M₁ M₂ m₁ m₂ := by
    intro m₁ m₂
    unfold bihomogeneousTwist
    exact (eqToIso (InvertibleSheaf.tensorProduct_obj _ _)) ≪≫
      (TauCeti.SheafOfModules.tensorProductCongrLeft Γ.sheaf
        (((eqToIso (InvertibleSheaf.tensorProduct_obj (InvertibleSheaf.trivial Γ)
            (TauCeti.tensorPow M₁ m₁))).symm ≪≫
          InvertibleSheaf.tensorTrivialLeftIsoSheaf _).symm ≪≫
          TauCeti.SheafOfModules.tensorProductCongrLeft Γ.sheaf
            ((eqToIso (InvertibleSheaf.trivial_obj Γ)) ≪≫
              TauCeti.SheafOfModules.freePUnitIsoUnit Γ.ringCatSheaf)))
  have hchi_twist : ∀ m₁ m₂ : ℕ,
      Scheme.Modules.eulerCharBelow K Γ
          (bihomogeneousTwist Γ (SheafOfModules.unit Γ.ringCatSheaf) M₁ M₂ m₁ m₂) 2 =
        Scheme.Modules.eulerCharBelow K Γ (InvertibleSheaf.trivial Γ).obj 2 +
          (m₁ : ℤ) * (M₁.eulerDegree K) + (m₂ : ℤ) * (M₂.eulerDegree K) := by
    have hpow : ∀ (M : InvertibleSheaf Γ) (m : ℕ),
        Scheme.Modules.eulerCharBelow K Γ (TauCeti.tensorPow M m).obj 2 =
          Scheme.Modules.eulerCharBelow K Γ (InvertibleSheaf.trivial Γ).obj 2 +
            (m : ℤ) * (M.eulerDegree K) := by
      intro M m
      induction m with
      | zero =>
        have hmk : LineBundleClass.mk (TauCeti.tensorPow M 0) =
            LineBundleClass.mk (InvertibleSheaf.trivial Γ) := by
          rw [TauCeti.tensorPow_zero, LineBundleClass.mk_tensorUnit, LineBundleClass.mk_trivial]
        rw [InvertibleSheaf.eulerCharBelow_eq_of_mk_eq K hmk 2]
        simp
      | succ m ih =>
        have hiso : (TauCeti.tensorPow M (m + 1)).obj ≅
            (InvertibleSheaf.tensorProduct M (TauCeti.tensorPow M m)).obj :=
          (SheafOfModules.isInvertible Γ).ι.mapIso
            ((eqToIso (TauCeti.tensorPow_succ M m)) ≪≫
              (InvertibleSheaf.tensorProductIsoTensor M (TauCeti.tensorPow M m)).symm)
        have ht := eulerCharBelow_tensor_add_of_dim_le_one (K := K) hdim M (TauCeti.tensorPow M m)
        rw [Scheme.Modules.eulerCharBelow_congr K hiso 2]
        simp only [InvertibleSheaf.eulerDegree_def] at ih ⊢
        push_cast
        linarith
    intro m₁ m₂
    rw [← Scheme.Modules.eulerCharBelow_congr K (hiso_twist m₁ m₂) 2]
    have ht := eulerCharBelow_tensor_add_of_dim_le_one (K := K) hdim (TauCeti.tensorPow M₁ m₁)
      (TauCeti.tensorPow M₂ m₂)
    rw [hpow M₁ m₁, hpow M₂ m₂] at ht
    linear_combination ht
  have key : ∀ m₁ m₂ : ℕ, N ≤ m₁ → N ≤ m₂ →
      ((Scheme.Modules.eulerCharBelow K Γ (InvertibleSheaf.trivial Γ).obj 2 : ℚ) +
          (m₁ : ℚ) * (M₁.eulerDegree K : ℚ) + (m₂ : ℚ) * (M₂.eulerDegree K : ℚ) =
        (e : ℚ) * (m₁ : ℚ) + (d : ℚ) * (m₂ : ℚ) + 1) := by
    intro m₁ m₂ hm₁ hm₂
    obtain ⟨n0, -, hvan, heval⟩ := hN m₁ m₂ hm₁ hm₂
    haveI : (bihomogeneousTwist Γ (SheafOfModules.unit Γ.ringCatSheaf) M₁ M₂ m₁ m₂).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent Γ.ringCatSheaf).prop_of_iso (hiso_twist m₁ m₂)
        (InvertibleSheaf.isQuasicoherent_obj _)
    have hvann0 : ∀ i, n0 ≤ i → Module.finrank K (Scheme.Modules.Cohomology
        (bihomogeneousTwist Γ (SheafOfModules.unit Γ.ringCatSheaf) M₁ M₂ m₁ m₂) i) = 0 := by
      intro i hi
      haveI := hvan i hi
      rw [← hfinrank, ← Scheme.Modules.finrank_cohomology_congr K (hiso3 m₁ m₂) i]
      exact Module.finrank_zero_of_subsingleton
    have h1 : Scheme.Modules.eulerCharBelow K Γ
        (bihomogeneousTwist Γ (SheafOfModules.unit Γ.ringCatSheaf) M₁ M₂ m₁ m₂) 2 =
        Scheme.Modules.eulerCharBelow K W
          (bihomogeneousTwist W ((Scheme.Modules.pushforward eΓ).obj
            (SheafOfModules.unit Γ.ringCatSheaf)) L₁ L₂ m₁ m₂) n0 := by
      rw [← hcut _ n0 hvann0, htransport]
    have hev : (graphPolynomial (R := ℚ) e d).eval ![(m₁ : ℚ), (m₂ : ℚ)] =
        (e : ℚ) * (m₁ : ℚ) + (d : ℚ) * (m₂ : ℚ) + 1 :=
      graphPolynomial_eval e d (m₁ : ℚ) (m₂ : ℚ)
    calc ((Scheme.Modules.eulerCharBelow K Γ (InvertibleSheaf.trivial Γ).obj 2 : ℚ) +
            (m₁ : ℚ) * (M₁.eulerDegree K : ℚ) + (m₂ : ℚ) * (M₂.eulerDegree K : ℚ))
        = ((Scheme.Modules.eulerCharBelow K Γ
            (bihomogeneousTwist Γ (SheafOfModules.unit Γ.ringCatSheaf) M₁ M₂ m₁ m₂) 2 : ℤ) : ℚ) := by
          rw [hchi_twist]; push_cast; ring
      _ = ((Scheme.Modules.eulerCharBelow K W
            (bihomogeneousTwist W ((Scheme.Modules.pushforward eΓ).obj
              (SheafOfModules.unit Γ.ringCatSheaf)) L₁ L₂ m₁ m₂) n0 : ℤ) : ℚ) :=
          congrArg (fun z : ℤ => (z : ℚ)) h1
      _ = (graphPolynomial (R := ℚ) e d).eval ![(m₁ : ℚ), (m₂ : ℚ)] := heval.symm
      _ = (e : ℚ) * (m₁ : ℚ) + (d : ℚ) * (m₂ : ℚ) + 1 := hev
  have kNN := key N N le_rfl le_rfl
  have kN1N := key (N + 1) N (Nat.le_succ N) le_rfl
  have kNN1 := key N (N + 1) le_rfl (Nat.le_succ N)
  push_cast at kNN kN1N kNN1
  have hd1 : (M₁.eulerDegree K : ℚ) = (e : ℚ) := by linarith
  have hd2 : (M₂.eulerDegree K : ℚ) = (d : ℚ) := by linarith
  have hc0 : (Scheme.Modules.eulerCharBelow K Γ (InvertibleSheaf.trivial Γ).obj 2 : ℚ) = 1 := by
    linear_combination kNN - (N : ℚ) * hd1 - (N : ℚ) * hd2
  refine ⟨by exact_mod_cast hc0, by exact_mod_cast hd1, by exact_mod_cast hd2⟩

section General

variable {B W S Q : Scheme.{0}} {w : W ⟶ B} {s : S ⟶ B}
  {I : (pullback s w).IdealSheafData} {n : ℕ}
  {qB : Q ⟶ B} {O1 : InvertibleSheaf Q}
  {q : W ⟶ Q} {hq : q ≫ qB = w}
  (D : Loci w s I n qB O1 q hq)
  [LocallyOfFinitePresentation (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)]
  [IsProper w]
  (Y : Over B) (r : W ⟶ Y.left) (hr : r ≫ Y.hom = w)
  (H : InvertibleSheaf Y.left)

/-- The map from a fiber of the universal curve to the target, computed through the
closed immersion of the fiber into the ambient projective bundle, agrees with the
common form through the graph embedding. -/
@[blueprint "hilbert_graph_fiber_map_eq_right"]
theorem hilbertFiberMap_eq_right {T : Scheme.{0}} (a : T ⟶ markedScheme D) (K : Type 0) [Field K]
    (t : Spec (.of K) ⟶ T)
    (eΓ : pullback (curveToMarked D) (t ≫ a) ⟶
      pullback w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s))
    (eZ : pullback (πΓ(I, s, w)) (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ⟶
      pullback w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s))
    (iΓ : pullback (curveToMarked D) (t ≫ a) ≅
      pullback (πΓ(I, s, w)) (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion))
    (heΓ : eΓ = iΓ.hom ≫ eZ)
    (hiΓ : iΓ = (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
        D.marked.forget (t ≫ a)) ≪≫
      (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
        ((t ≫ a) ≫ D.marked.forget)))
    (heZfst : eZ ≫ pullback.fst w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s) =
      pullback.fst (πΓ(I, s, w)) (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫
        I.subschemeι ≫ pullback.snd s w) :
    eΓ ≫ pullback.fst w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s) ≫ r =
      pullback.fst (curveToMarked D) (t ≫ a) ≫
        pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
          D.marked.forget ≫
        pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion ≫
          I.subschemeι ≫ pullback.snd s w ≫ r := by
  have h2 : eΓ ≫ pullback.fst w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s) =
      iΓ.hom ≫ pullback.fst (πΓ(I, s, w))
        (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫
        I.subschemeι ≫ pullback.snd s w := by
    rw [heΓ, Category.assoc]
    exact congrArg (fun m => iΓ.hom ≫ m) heZfst
  have e2 : iΓ.hom ≫ pullback.fst (πΓ(I, s, w))
        (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) =
        pullback.fst (curveToMarked D) (t ≫ a) ≫
          pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
            D.marked.forget ≫
          pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion := by
    have step1 : iΓ.hom ≫ pullback.fst (πΓ(I, s, w))
          (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) =
        (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
          D.marked.forget (t ≫ a)).hom ≫
          pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
            ((t ≫ a) ≫ D.marked.forget) ≫
          pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion := by
      rw [hiΓ, Iso.trans_hom]
      calc ((pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w))
              D.unmarked.inclusion) D.marked.forget (t ≫ a)).hom ≫
            (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
              ((t ≫ a) ≫ D.marked.forget)).hom) ≫
          pullback.fst (πΓ(I, s, w)) (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion)
          = (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w))
              D.unmarked.inclusion) D.marked.forget (t ≫ a)).hom ≫
            ((pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
              ((t ≫ a) ≫ D.marked.forget)).hom ≫
              pullback.fst (πΓ(I, s, w))
                (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion)) :=
            Category.assoc _ _ _
        _ = (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w))
              D.unmarked.inclusion) D.marked.forget (t ≫ a)).hom ≫
            (pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
              ((t ≫ a) ≫ D.marked.forget) ≫
              pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion) := by
            congr 1
            exact pullbackLeftPullbackSndIso_hom_fst (πΓ(I, s, w))
              D.unmarked.inclusion ((t ≫ a) ≫ D.marked.forget)
        _ = (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w))
              D.unmarked.inclusion) D.marked.forget (t ≫ a)).hom ≫
            pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
              ((t ≫ a) ≫ D.marked.forget) ≫
            pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion :=
            (Category.assoc _ _ _).symm
    rw [step1]
    simp only [← Category.assoc, pullbackLeftPullbackSndIso_hom_fst]
  calc eΓ ≫ pullback.fst w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s) ≫ r =
      (iΓ.hom ≫ pullback.fst (πΓ(I, s, w))
        (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫
          I.subschemeι ≫ pullback.snd s w) ≫ r :=
        congrArg (· ≫ r) h2
    _ = ((pullback.fst (curveToMarked D) (t ≫ a) ≫
        pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
          D.marked.forget ≫
        pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion) ≫
          I.subschemeι ≫ pullback.snd s w) ≫ r := by
        simp only [← Category.assoc, e2]
    _ = pullback.fst (curveToMarked D) (t ≫ a) ≫
        pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
          D.marked.forget ≫
        pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion ≫
          I.subschemeι ≫ pullback.snd s w ≫ r := by
        simp only [Category.assoc]

/-- The map from a fiber of the universal curve to the target, computed through the
graph embedding, agrees with the composition through the closed immersion of the fiber
into the ambient projective bundle. -/
@[blueprint "hilbert_graph_fiber_map_eq"]
theorem hilbertFiberMap_eq {T : Scheme.{0}} (a : T ⟶ markedScheme D) (K : Type 0) [Field K]
    (t : Spec (.of K) ⟶ T)
    (eΓ : pullback (curveToMarked D) (t ≫ a) ⟶
      pullback w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s))
    (eZ : pullback (πΓ(I, s, w)) (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ⟶
      pullback w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s))
    (iΓ : pullback (curveToMarked D) (t ≫ a) ≅
      pullback (πΓ(I, s, w)) (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion))
    (heΓ : eΓ = iΓ.hom ≫ eZ)
    (hiΓ : iΓ = (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
        D.marked.forget (t ≫ a)) ≪≫
      (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
        ((t ≫ a) ≫ D.marked.forget)))
    (heZfst : eZ ≫ pullback.fst w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s) =
      pullback.fst (πΓ(I, s, w)) (t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫
        I.subschemeι ≫ pullback.snd s w) :
    pullback.fst (curveToMarked D) (t ≫ a) ≫
        (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
          D.marked.forget).hom ≫
        projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr =
      eΓ ≫ pullback.fst w ((t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion) ≫ s) ≫ r := by
  have stepL : pullback.fst (curveToMarked D) (t ≫ a) ≫
      (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
        D.marked.forget).hom ≫
      projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr =
    pullback.fst (curveToMarked D) (t ≫ a) ≫
      pullback.fst (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
        D.marked.forget ≫
      pullback.fst (πΓ(I, s, w)) D.unmarked.inclusion ≫
        I.subschemeι ≫ pullback.snd s w ≫ r := by
    rw [projToY_eq]
    simp only [Category.assoc, pullbackLeftPullbackSndIso_hom_fst_assoc]
  exact stepL.trans (hilbertFiberMap_eq_right D Y r a K t eΓ eZ iΓ heΓ hiΓ heZfst).symm

/-- Fiber degree for an abstract Hilbert graph locus whose fibers over
the unmarked locus have the prescribed bihomogeneous Hilbert polynomial. -/
theorem fiberDegree_of_hilbertPoly (e d : ℕ)
    (hPoly : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (sH : Spec (.of K) ⟶ S)
      (hsH : ∃ b : Spec (.of K) ⟶ D.unmarked.space, b ≫ D.unmarked.inclusion = sH),
      ∃ (eZ : pullback (πΓ(I, s, w)) sH ⟶ pullback w (sH ≫ s)) (_ : IsClosedImmersion eZ)
        (h : IsGrothendieckProjective (pullback.snd w (sH ≫ s))),
        @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ (pullback w (sH ≫ s))
            ⟨pullback.snd w (sH ≫ s)⟩ h
            ((Scheme.Modules.pushforward eZ).obj (SheafOfModules.unit _))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ s))).obj
              ((InvertibleSheaf.pullback q).obj O1))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ s))).obj
              ((InvertibleSheaf.pullback r).obj H)) (graphPolynomial (R := ℚ) e d) ∧
          eZ ≫ pullback.fst w (sH ≫ s) =
            pullback.fst (πΓ(I, s, w)) sH ≫ I.subschemeι ≫ pullback.snd s w ∧
          eZ ≫ pullback.snd w (sH ≫ s) = pullback.snd (πΓ(I, s, w)) sH) :
    ∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D) (K : Type 0) [Field K] [IsAlgClosed K]
      (t : Spec (.of K) ⟶ T),
      fiberEulerDegree (curveToMarked D)
        ((pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
            D.marked.forget).hom ≫
          projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr) H K (t ≫ a) =
        (d : ℤ) := by
  have hnodalπL : AtWorstNodalOfRelativeDimensionOne
      (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) :=
    (isFramedNodalPullback_components qB O1 (πΓ(I, s, w))
      (I.subschemeι ≫ pullback.snd s w ≫ q) s (graph_comm w s I qB q hq)
      D.unmarked.inclusion
      ((D.unmarked.factors_iff _ _).mp ⟨𝟙 _, Category.id_comp _⟩)).2.1
  haveI := hnodalπL
  intro T a K _ _ t
  set sH : Spec (.of K) ⟶ S := t ≫ a ≫ D.marked.forget ≫ D.unmarked.inclusion with hsH
  set σ : Spec (.of K) ⟶ B := sH ≫ s with hσ
  set WK := pullback w σ with hWK
  set ΓK := pullback (curveToMarked D) (t ≫ a) with hΓK
  set Z := pullback (πΓ(I, s, w)) sH with hZ
  obtain ⟨eZ, heZclosed, hproj, hPolyZ, heZfst, heZsnd⟩ :=
    hPoly K sH ⟨t ≫ a ≫ D.marked.forget, by simp only [hsH, Category.assoc]⟩
  haveI := heZclosed
  haveI := hproj
  have hfr : isFramedNodalPullback qB O1 (πΓ(I, s, w))
      (I.subschemeι ≫ pullback.snd s w ≫ q) s (graph_comm w s I qB q hq) sH :=
    (D.unmarked.factors_iff _ sH).mp ⟨t ≫ a ≫ D.marked.forget, by simp only [hsH, Category.assoc]⟩
  obtain ⟨hgraphclosed, hnodalΓ, hgenusΓ⟩ := isFramedNodalPullback_components qB O1
    (πΓ(I, s, w)) (I.subschemeι ≫ pullback.snd s w ≫ q) s
    (graph_comm w s I qB q hq) sH hfr
  set iΓ : ΓK ≅ Z :=
    pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
        D.marked.forget (t ≫ a) ≪≫
      pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
        ((t ≫ a) ≫ D.marked.forget) with hiΓ
  set eΓ : ΓK ⟶ WK := iΓ.hom ≫ eZ with heΓ
  haveI : IsClosedImmersion eΓ := by
    rw [heΓ]; exact IsClosedImmersion.comp _ _
  obtain ⟨hproj', hPolyΓ⟩ := hilbertFiber_transport w ((InvertibleSheaf.pullback q).obj O1)
    ((InvertibleSheaf.pullback r).obj H) (graphPolynomial (R := ℚ) e d) K rfl eZ eΓ iΓ
    (by simp [heΓ]) (by simp [heΓ]) ⟨hproj, hPolyZ⟩
  haveI := hproj'
  letI : ΓK.Over (Spec (.of K)) := ⟨pullback.snd (curveToMarked D) (t ≫ a)⟩
  letI : WK.Over (Spec (.of K)) := ⟨pullback.snd w (sH ≫ s)⟩
  haveI : IsProper (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) := inferInstance
  haveI : IsProper (ΓK ↘ Spec (.of K)) := by
    have h : IsProper (pullback.snd (curveToMarked D) (t ≫ a)) := inferInstance
    exact h
  haveI : LocallyOfFiniteType (ΓK ↘ Spec (.of K)) := inferInstance
  haveI : IsLocallyNoetherian ΓK :=
    LocallyOfFiniteType.isLocallyNoetherian (ΓK ↘ Spec (.of K))
  haveI : SyntomicOfRelativeDimension 1
      (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) := hnodalπL.syntomic
  have hdimΓ : topologicalKrullDim ΓK ≤ 1 := by
    have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE
      (d := 1) (pullback.snd (curveToMarked D) (t ≫ a))
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_spec_field] at h
    simpa using h
  set M₁ : InvertibleSheaf ΓK := (InvertibleSheaf.pullback eΓ).obj
    ((InvertibleSheaf.pullback (pullback.fst w σ)).obj
      ((InvertibleSheaf.pullback q).obj O1)) with hM1
  set M₂ : InvertibleSheaf ΓK := (InvertibleSheaf.pullback eΓ).obj
    ((InvertibleSheaf.pullback (pullback.fst w σ)).obj
      ((InvertibleSheaf.pullback r).obj H)) with hM2
  haveI : Scheme.Hom.IsOver eΓ (Spec (.of K)) := ⟨by
    have h1 : eΓ ≫ pullback.snd w (sH ≫ s) = pullback.snd (curveToMarked D) (t ≫ a) := by
      rw [heΓ, Category.assoc, heZsnd]
      have e1 : iΓ.hom ≫ pullback.snd (πΓ(I, s, w)) sH =
          (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
            D.marked.forget (t ≫ a)).hom ≫
            pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
              ((t ≫ a) ≫ D.marked.forget) := by
        calc iΓ.hom ≫ pullback.snd (πΓ(I, s, w)) sH =
            (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
              D.marked.forget (t ≫ a)).hom ≫
              (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
                ((t ≫ a) ≫ D.marked.forget)).hom ≫
                pullback.snd (πΓ(I, s, w)) sH := rfl
          _ = (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
              D.marked.forget (t ≫ a)).hom ≫
              (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
                ((t ≫ a) ≫ D.marked.forget)).hom ≫
                pullback.snd (πΓ(I, s, w)) sH :=
              Category.assoc
                (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w))
                  D.unmarked.inclusion) D.marked.forget (t ≫ a)).hom
                (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
                  ((t ≫ a) ≫ D.marked.forget)).hom
                (pullback.snd (πΓ(I, s, w)) sH)
          _ = (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
              D.marked.forget (t ≫ a)).hom ≫
              pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
                ((t ≫ a) ≫ D.marked.forget) :=
            congrArg (fun m => (pullbackLeftPullbackSndIso
              (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) D.marked.forget
              (t ≫ a)).hom ≫ m) (pullbackLeftPullbackSndIso_hom_snd _ _ _)
      rw [e1]
      exact pullbackLeftPullbackSndIso_hom_snd _ _ _
    exact h1⟩
  haveI : IsGrothendieckProjective (WK ↘ Spec (.of K)) := hproj'
  obtain ⟨-, -, hd2⟩ := eulerDegrees_of_hilbertPoly eΓ hdimΓ
    ((InvertibleSheaf.pullback (pullback.fst w σ)).obj
      ((InvertibleSheaf.pullback q).obj O1))
    ((InvertibleSheaf.pullback (pullback.fst w σ)).obj
      ((InvertibleSheaf.pullback r).obj H)) e d hPolyΓ
  have hmap : pullback.fst (curveToMarked D) (t ≫ a) ≫
      (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
        D.marked.forget).hom ≫
      projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr =
    eΓ ≫ pullback.fst w (sH ≫ s) ≫ r :=
    hilbertFiberMap_eq D Y r hr a K t eΓ eZ iΓ heΓ hiΓ heZfst
  have hiso : (InvertibleSheaf.pullback
      (pullback.fst (curveToMarked D) (t ≫ a) ≫
        (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
          D.marked.forget).hom ≫
        projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr)).obj H ≅ M₂ :=
    eqToIso (congrArg (fun m => (InvertibleSheaf.pullback m).obj H) hmap) ≪≫
      (InvertibleSheaf.pullbackComp (eΓ ≫ pullback.fst w (sH ≫ s)) r).symm.app H ≪≫
      eqToIso (CategoryTheory.Functor.comp_obj _ _ H) ≪≫
      (InvertibleSheaf.pullbackComp eΓ (pullback.fst w (sH ≫ s))).symm.app
        ((InvertibleSheaf.pullback r).obj H) ≪≫
      eqToIso (CategoryTheory.Functor.comp_obj _ _ _)
  show ((InvertibleSheaf.pullback
      (pullback.fst (curveToMarked D) (t ≫ a) ≫
        (pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
          D.marked.forget).hom ≫
        projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr)).obj H).eulerDegree K =
    (d : ℤ)
  rw [InvertibleSheaf.eulerDegree_congr K ((SheafOfModules.isInvertible ΓK).ι.mapIso hiso)]
  exact hd2
/-- The geometric fibre of the universal curve over the unmarked locus is
connected, for an abstract Hilbert graph locus whose fibers over the
unmarked locus have the prescribed bihomogeneous Hilbert polynomial. -/
theorem connectedSpace_pullback_snd_of_hilbertPoly (e d : ℕ)
    (hPoly : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (sH : Spec (.of K) ⟶ S)
      (hsH : ∃ b : Spec (.of K) ⟶ D.unmarked.space, b ≫ D.unmarked.inclusion = sH),
      ∃ (eZ : pullback (πΓ(I, s, w)) sH ⟶ pullback w (sH ≫ s)) (_ : IsClosedImmersion eZ)
        (h : IsGrothendieckProjective (pullback.snd w (sH ≫ s))),
        @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ (pullback w (sH ≫ s))
            ⟨pullback.snd w (sH ≫ s)⟩ h
            ((Scheme.Modules.pushforward eZ).obj (SheafOfModules.unit _))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ s))).obj
              ((InvertibleSheaf.pullback q).obj O1))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ s))).obj
              ((InvertibleSheaf.pullback r).obj H)) (graphPolynomial (R := ℚ) e d) ∧
          eZ ≫ pullback.fst w (sH ≫ s) =
            pullback.fst (πΓ(I, s, w)) sH ≫ I.subschemeι ≫ pullback.snd s w ∧
          eZ ≫ pullback.snd w (sH ≫ s) = pullback.snd (πΓ(I, s, w)) sH)
    {K : Type 0} [Field K] (sK : Spec (.of K) ⟶ D.unmarked.space) :
    ConnectedSpace ↥(pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion)
      (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ sK)) := by
  have hnodalπL : AtWorstNodalOfRelativeDimensionOne
      (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) :=
    (isFramedNodalPullback_components qB O1 (πΓ(I, s, w))
      (I.subschemeι ≫ pullback.snd s w ≫ q) s (graph_comm w s I qB q hq)
      D.unmarked.inclusion
      ((D.unmarked.factors_iff _ _).mp ⟨𝟙 _, Category.id_comp _⟩)).2.1
  haveI := hnodalπL
  haveI : SyntomicOfRelativeDimension 1
      (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) := hnodalπL.syntomic
  have hgenusπL : Stack.GenusZero (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) :=
      (isFramedNodalPullback_components qB O1 (πΓ(I, s, w))
        (I.subschemeι ≫ pullback.snd s w ≫ q) s (graph_comm w s I qB q hq)
        D.unmarked.inclusion
      ((D.unmarked.factors_iff _ _).mp ⟨𝟙 _, Category.id_comp _⟩)).2.2
  set Ω : Type 0 := AlgebraicClosure K with hΩ
  set sΩ : Spec (.of Ω) ⟶ D.unmarked.space :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ sK with hsΩ
  set WKΩ : Scheme.{0} := pullback w (sΩ ≫ D.unmarked.inclusion ≫ s) with hWKΩ
  obtain ⟨eZ, heZclosed, hproj, hPolyZ, heZfst, heZsnd⟩ :=
    hPoly Ω (sΩ ≫ D.unmarked.inclusion) ⟨sΩ, rfl⟩
  haveI := heZclosed
  haveI := hproj
  set iΓ : pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ ≅
      pullback (πΓ(I, s, w)) (sΩ ≫ D.unmarked.inclusion) :=
    pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion sΩ with hiΓ
  set eΓ : pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ ⟶
      WKΩ := iΓ.hom ≫ eZ with heΓ
  haveI : IsClosedImmersion eΓ := by
    rw [heΓ]; exact IsClosedImmersion.comp iΓ.hom eZ
  letI : (pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ).Over
      (Spec (.of Ω)) := ⟨pullback.snd _ sΩ⟩
  letI : WKΩ.Over (Spec (.of Ω)) :=
    ⟨pullback.snd w _⟩
  haveI : IsProper (pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ ↘
      Spec (.of Ω)) := by
    have h : IsProper (pullback.snd (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sΩ) := inferInstance
    exact h
  haveI : LocallyOfFiniteType (pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sΩ ↘ Spec (.of Ω)) := inferInstance
  haveI : IsLocallyNoetherian (pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sΩ) :=
    LocallyOfFiniteType.isLocallyNoetherian
      (pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ)
  have hdim : topologicalKrullDim ↥(pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sΩ : Scheme.{0}) ≤ 1 := by
    have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE
      (d := 1) (pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ)
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_spec_field] at h
    simpa using h
  haveI : Scheme.Hom.IsOver eΓ (Spec (.of Ω)) := ⟨by
    have step1 : eΓ ≫ pullback.snd w (sΩ ≫ D.unmarked.inclusion ≫ s) =
        iΓ.hom ≫ (eZ ≫ pullback.snd w (sΩ ≫ D.unmarked.inclusion ≫ s)) :=
      (congrArg (fun m => m ≫ pullback.snd w (sΩ ≫ D.unmarked.inclusion ≫ s))
        heΓ).trans
        (Category.assoc iΓ.hom eZ (pullback.snd w (sΩ ≫ D.unmarked.inclusion ≫ s)))
    have step2 : iΓ.hom ≫ (eZ ≫ pullback.snd w (sΩ ≫ D.unmarked.inclusion ≫ s)) =
        iΓ.hom ≫ pullback.snd (πΓ(I, s, w)) (sΩ ≫ D.unmarked.inclusion) :=
      congrArg (fun m => iΓ.hom ≫ m) heZsnd
    have step3 : iΓ.hom ≫ pullback.snd (πΓ(I, s, w)) (sΩ ≫ D.unmarked.inclusion) =
        pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ :=
      pullbackLeftPullbackSndIso_hom_snd _ _ _
    exact step1.trans (step2.trans step3)⟩
  obtain ⟨hproj', hPolyΓ⟩ := hilbertFiber_transport w ((InvertibleSheaf.pullback q).obj O1)
    ((InvertibleSheaf.pullback r).obj H) (graphPolynomial (R := ℚ) e d) Ω rfl eZ eΓ iΓ
    ((by rw [heΓ]; exact (Category.assoc _ _ _).symm) :
      iΓ.hom ≫ eZ ≫ pullback.fst w ((sΩ ≫ D.unmarked.inclusion) ≫ s) =
        eΓ ≫ pullback.fst w ((sΩ ≫ D.unmarked.inclusion) ≫ s))
    ((by rw [heΓ]; exact (Category.assoc _ _ _).symm) :
      iΓ.hom ≫ eZ ≫ pullback.snd w ((sΩ ≫ D.unmarked.inclusion) ≫ s) =
        eΓ ≫ pullback.snd w ((sΩ ≫ D.unmarked.inclusion) ≫ s)) ⟨hproj, hPolyZ⟩
  haveI := hproj'
  obtain ⟨hχ, -, -⟩ := @eulerDegrees_of_hilbertPoly Ω inferInstance _ WKΩ
    (⟨pullback.snd _ sΩ⟩ : (pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sΩ).Over (Spec (.of Ω)))
    (⟨pullback.snd w _⟩ : WKΩ.Over (Spec (.of Ω)))
    (by exact hproj') (by infer_instance) (by infer_instance) eΓ
    (by infer_instance) (by infer_instance) hdim
    ((InvertibleSheaf.pullback (pullback.fst w (sΩ ≫ D.unmarked.inclusion ≫ s))).obj
      ((InvertibleSheaf.pullback q).obj O1))
    ((InvertibleSheaf.pullback (pullback.fst w (sΩ ≫ D.unmarked.inclusion ≫ s))).obj
      ((InvertibleSheaf.pullback r).obj H)) e d hPolyΓ
  haveI := hgenusπL Ω sΩ
  have hfinH1 : Module.finrank Ω (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (pullback (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sΩ)).obj 1) = 0 := by
    have hsub : Subsingleton (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (pullback (pullback.snd (πΓ(I, s, w))
          D.unmarked.inclusion) sΩ)).obj 1) := by
      rw [InvertibleSheaf.trivial_obj]
      exact (Scheme.Modules.subsingleton_cohomology_congr
        (TauCeti.SheafOfModules.freePUnitIsoUnit _) 1).mpr (hgenusπL Ω sΩ)
    exact Module.finrank_zero_of_subsingleton
  have hfinH0 : Module.finrank Ω (Scheme.Modules.Cohomology
      (InvertibleSheaf.trivial (pullback (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sΩ)).obj 0) = 1 := by
    rw [Scheme.Modules.eulerCharBelow_two] at hχ
    omega
  have hne : Nonempty ↥(pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sΩ) := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    haveI := hcon
    have htop : (⊤ : (pullback (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sΩ).Opens) = ⊥ := by
      ext x
      exact (IsEmpty.false x).elim
    rw [Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections] at hfinH0
    haveI : Subsingleton Γ((InvertibleSheaf.trivial (pullback (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sΩ)).obj, ⊤) := by
      rw [htop]
      exact Stacks.AlgebraicGeometry.subsingleton_sections_bot _ _
    rw [Module.finrank_zero_of_subsingleton] at hfinH0
    exact absurd hfinH0 (by norm_num)
  have hpre : _root_.IsPreconnected (Set.univ : Set ↥(pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sΩ)) := by
    rw [isPreconnected_iff_subset_of_disjoint]
    intro u v hu hv hcover hdisj
    by_contra hcon
    push_neg at hcon
    obtain ⟨x, hx⟩ := Set.not_subset.mp hcon.1
    obtain ⟨y, hy⟩ := Set.not_subset.mp hcon.2
    have hx2 : x ∈ v := hcover (Set.mem_univ x) |>.resolve_left hx.2
    have hy2 : y ∈ u := hcover (Set.mem_univ y) |>.resolve_right hy.2
    have hcompl : (Set.univ \ u) = v := by
      ext z
      constructor
      · intro hz
        rcases hcover (Set.mem_univ z) with hz2 | hz2
        · exact absurd hz2 hz.2
        · exact hz2
      · intro hz
        refine ⟨Set.mem_univ z, fun hz2 => ?_⟩
        have : z ∈ Set.univ ∩ (u ∩ v) := ⟨Set.mem_univ z, hz2, hz⟩
        rw [hdisj] at this
        exact this
    set U : (pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ).Opens :=
      ⟨u, hu⟩ with hU
    set V : (pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ).Opens :=
      ⟨v, hv⟩ with hV
    have hcover2 : ⨆ j : Fin 2, ![U, V] j = ⊤ := by
      apply eq_top_iff.mpr
      intro z _
      have hz := hcover (Set.mem_univ z)
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, TopologicalSpace.Opens.mem_iSup]
      rcases hz with hz | hz
      · exact ⟨0, hz⟩
      · exact ⟨1, hz⟩
    have hdisj2 : Pairwise (Function.onFun Disjoint ![U, V]) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun]
      · rw [disjoint_iff]
        ext z
        constructor
        · intro hz
          have hz2 : z ∈ Set.univ ∩ (u ∩ v) := ⟨Set.mem_univ z, hz.1, hz.2⟩
          rw [hdisj] at hz2
          exact (Set.notMem_empty z hz2.2).elim
        · intro hz
          exact absurd hz (by simp)
      · rw [disjoint_iff]
        ext z
        constructor
        · intro hz
          have hz2 : z ∈ Set.univ ∩ (u ∩ v) := ⟨Set.mem_univ z, hz.2, hz.1⟩
          rw [hdisj] at hz2
          exact (Set.notMem_empty z hz2.2).elim
        · intro hz
          exact absurd hz (by simp)
    have hsum := TauCeti.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_sum_clopenCover
      ![U, V] Ω hcover2 hdisj2
      (InvertibleSheaf.trivial (pullback (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sΩ)).obj 1 (fun i hi j => by
        have hclopenU : IsClopen (U : Set ↥(pullback (pullback.snd (πΓ(I, s, w))
            D.unmarked.inclusion) sΩ)) := by
          refine ⟨?_, hu⟩
          rw [← isOpen_compl_iff]
          show IsOpen uᶜ
          rw [Set.compl_eq_univ_diff, hcompl]
          exact hv
        have hcompl2 : (Set.univ \ v) = u := by
          ext z
          constructor
          · intro hz
            rcases hcover (Set.mem_univ z) with hz2 | hz2
            · exact hz2
            · exact absurd hz2 hz.2
          · intro hz
            refine ⟨Set.mem_univ z, fun hz2 => ?_⟩
            have hz3 : z ∈ Set.univ ∩ (u ∩ v) := ⟨Set.mem_univ z, hz, hz2⟩
            rw [hdisj] at hz3
            simp [hdisj] at hz3
        have hclopenV : IsClopen (V : Set ↥(pullback (pullback.snd (πΓ(I, s, w))
            D.unmarked.inclusion) sΩ)) := by
          refine ⟨?_, hv⟩
          rw [← isOpen_compl_iff]
          show IsOpen vᶜ
          rw [Set.compl_eq_univ_diff, hcompl2]
          exact hu
        have hclopen : ∀ j : Fin 2, IsClopen ((![U, V] j :
            (pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ).Opens) :
            Set ↥(pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ)) := by
          intro j
          fin_cases j
          · exact hclopenU
          · exact hclopenV
        haveI : IsClosedImmersion (![U, V] j).ι :=
          (Scheme.Opens.isClosedImmersion_ι_iff _).mpr (hclopen j).isClosed
        haveI : IsProper ((![U, V] j).toScheme ↘ Spec (.of Ω)) := by
          have h : IsProper ((![U, V] j).ι ≫
              pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ) :=
            inferInstance
          exact h
        exact HodgeAtoms.finiteDimensional_cohomology_of_isProper Ω _ _ i)
    have hterm : ∀ j : Fin 2, 1 ≤ Scheme.Modules.eulerCharBelow Ω
        (![U, V] j).toScheme
        ((Scheme.Modules.restrictFunctor (![U, V] j).ι).obj
          (InvertibleSheaf.trivial (pullback (pullback.snd (πΓ(I, s, w))
            D.unmarked.inclusion) sΩ)).obj) 1 := by
      intro j
      have hclopen : ∀ j : Fin 2, IsClopen ((![U, V] j :
          (pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ).Opens) :
          Set ↥(pullback (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ)) := by
        intro j
        fin_cases j
        · refine ⟨?_, hu⟩
          have h : IsOpen (uᶜ : Set ↥(pullback (pullback.snd (πΓ(I, s, w))
              D.unmarked.inclusion) sΩ)) := by
            rw [Set.compl_eq_univ_diff, hcompl]
            exact hv
          rw [← isOpen_compl_iff]
          simpa [hU] using h
        · refine ⟨?_, hv⟩
          have h : IsOpen (vᶜ : Set ↥(pullback (pullback.snd (πΓ(I, s, w))
              D.unmarked.inclusion) sΩ)) := by
            have hcompl2 : (Set.univ \ v) = u := by
              ext z
              constructor
              · intro hz
                rcases hcover (Set.mem_univ z) with hz2 | hz2
                · exact hz2
                · exact absurd hz2 hz.2
              · intro hz
                refine ⟨Set.mem_univ z, fun hz2 => ?_⟩
                have : z ∈ Set.univ ∩ (u ∩ v) := ⟨Set.mem_univ z, hz, hz2⟩
                rw [hdisj] at this
                simp [hdisj] at this
            rw [Set.compl_eq_univ_diff, hcompl2]
            exact hu
          rw [← isOpen_compl_iff]
          simpa [hV] using h
      haveI : Nonempty (![U, V] j).toScheme := by
        fin_cases j
        · exact ⟨⟨y, hy2⟩⟩
        · exact ⟨⟨x, hx2⟩⟩
      haveI : IsClosedImmersion (![U, V] j).ι :=
        (Scheme.Opens.isClosedImmersion_ι_iff _).mpr (hclopen j).isClosed
      haveI : IsProper ((![U, V] j).toScheme ↘ Spec (.of Ω)) := by
        have h : IsProper ((![U, V] j).ι ≫
            pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sΩ) :=
          inferInstance
        exact h
      simp only [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero,
        pow_zero, one_mul, zero_add]
      rw [Scheme.Modules.finrank_cohomology_congr Ω
        ((Scheme.Modules.restrictFunctorIsoPullback (![U, V] j).ι).app _ ≪≫
          InvertibleSheaf.pullbackTrivialObjIso _) 0,
        Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections]
      haveI : FiniteDimensional Ω (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (![U, V] j).toScheme).obj 0) :=
        HodgeAtoms.finiteDimensional_cohomology_of_isProper Ω _ _ 0
      haveI : FiniteDimensional Ω
          Γ((InvertibleSheaf.trivial (![U, V] j).toScheme).obj, ⊤) :=
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv Ω _ _).finiteDimensional
      haveI : Nontrivial Γ((InvertibleSheaf.trivial (![U, V] j).toScheme).obj, ⊤) := by
        rw [InvertibleSheaf.trivial_obj]
        obtain ⟨a, b, hab⟩ :=
          (Scheme.component_nontrivial (![U, V] j).toScheme ⊤).exists_pair_ne
        let e : Γ(SheafOfModules.free (R := (![U, V] j).toScheme.ringCatSheaf) PUnit, ⊤) ≃
            Γ(SheafOfModules.unit (![U, V] j).toScheme.ringCatSheaf, ⊤) :=
          { toFun := (TauCeti.SheafOfModules.freePUnitIsoUnit _).hom.val.app (Opposite.op ⊤)
            invFun := (TauCeti.SheafOfModules.freePUnitIsoUnit _).inv.val.app (Opposite.op ⊤)
            left_inv := fun s => by
              have h := congrArg (fun f => (f.val.app (Opposite.op ⊤)) s)
                (TauCeti.SheafOfModules.freePUnitIsoUnit
                  (![U, V] j).toScheme.ringCatSheaf).hom_inv_id
              rw [SheafOfModules.comp_val, SheafOfModules.id_val] at h
              exact h
            right_inv := fun s => by
              have h := congrArg (fun f => (f.val.app (Opposite.op ⊤)) s)
                (TauCeti.SheafOfModules.freePUnitIsoUnit
                  (![U, V] j).toScheme.ringCatSheaf).inv_hom_id
              rw [SheafOfModules.comp_val, SheafOfModules.id_val] at h
              exact h }
        exact ⟨e.symm a, e.symm b, fun h => hab (e.symm.injective h)⟩
      exact_mod_cast Module.finrank_pos
    rw [Fin.sum_univ_two] at hsum
    have hχ1 : Scheme.Modules.eulerCharBelow Ω (pullback (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sΩ)
        (InvertibleSheaf.trivial (pullback (pullback.snd (πΓ(I, s, w))
          D.unmarked.inclusion) sΩ)).obj 1 = 1 := by
      rw [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero]
      simp only [pow_zero, one_mul, zero_add]
      exact_mod_cast hfinH0
    have ht0 := hterm 0
    have ht1 := hterm 1
    omega
  exact { isPreconnected_univ := hpre, toNonempty := hne }

/-- Geometric connectedness for an abstract Hilbert graph locus whose fibers over
the unmarked locus have the prescribed bihomogeneous Hilbert polynomial. -/
theorem geometricallyConnected_of_hilbertPoly (e d : ℕ)
    (hPoly : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (sH : Spec (.of K) ⟶ S)
      (hsH : ∃ b : Spec (.of K) ⟶ D.unmarked.space, b ≫ D.unmarked.inclusion = sH),
      ∃ (eZ : pullback (πΓ(I, s, w)) sH ⟶ pullback w (sH ≫ s)) (_ : IsClosedImmersion eZ)
        (h : IsGrothendieckProjective (pullback.snd w (sH ≫ s))),
        @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ (pullback w (sH ≫ s))
            ⟨pullback.snd w (sH ≫ s)⟩ h
            ((Scheme.Modules.pushforward eZ).obj (SheafOfModules.unit _))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ s))).obj
              ((InvertibleSheaf.pullback q).obj O1))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ s))).obj
              ((InvertibleSheaf.pullback r).obj H)) (graphPolynomial (R := ℚ) e d) ∧
          eZ ≫ pullback.fst w (sH ≫ s) =
            pullback.fst (πΓ(I, s, w)) sH ≫ I.subschemeι ≫ pullback.snd s w ∧
          eZ ≫ pullback.snd w (sH ≫ s) = pullback.snd (πΓ(I, s, w)) sH) :
    GeometricallyConnected (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) := by
  have hnodalπL : AtWorstNodalOfRelativeDimensionOne
      (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) :=
    (isFramedNodalPullback_components qB O1 (πΓ(I, s, w))
      (I.subschemeι ≫ pullback.snd s w ≫ q) s (graph_comm w s I qB q hq)
      D.unmarked.inclusion
      ((D.unmarked.factors_iff _ _).mp ⟨𝟙 _, Category.id_comp _⟩)).2.1
  haveI := hnodalπL
  haveI : SyntomicOfRelativeDimension 1
      (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) := hnodalπL.syntomic
  have hgenusπL : Stack.GenusZero (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) :=
      (isFramedNodalPullback_components qB O1 (πΓ(I, s, w))
        (I.subschemeι ≫ pullback.snd s w ≫ q) s (graph_comm w s I qB q hq)
        D.unmarked.inclusion
      ((D.unmarked.factors_iff _ _).mp ⟨𝟙 _, Category.id_comp _⟩)).2.2
  refine ⟨fun K _ sK => ?_⟩
  set Ω : Type 0 := AlgebraicClosure K with hΩ
  set sΩ : Spec (.of Ω) ⟶ D.unmarked.space :=
    Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ sK with hsΩ
  set WKΩ : Scheme.{0} := pullback w (sΩ ≫ D.unmarked.inclusion ≫ s) with hWKΩ
  have hconnΩ := connectedSpace_pullback_snd_of_hilbertPoly D Y r H e d hPoly (K := K) sK
  haveI := hconnΩ
  have hsurj : Function.Surjective
      ((pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sK
        (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).inv ≫
        pullback.fst (pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sK)
          (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) := by
    haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := inferInstance
    haveI : Surjective (pullback.fst
        (pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sK)
        (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) := inferInstance
    haveI : Surjective (pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sK (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).inv :=
      inferInstance
    exact Function.Surjective.comp
      (g := ⇑(pullback.fst (pullback.snd (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sK) (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))))
      (f := ⇑(pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sK (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).inv)
      (Scheme.Hom.surjective _) (Scheme.Hom.surjective _)
  have hpre : PreconnectedSpace ↥(pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sK) := by
    constructor
    have h := isPreconnected_univ.image
      ((pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sK
        (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).inv ≫
        pullback.fst (pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sK)
          (Spec.map (CommRingCat.ofHom (algebraMap K Ω))))
      (by continuity)
    rwa [Set.image_univ, hsurj.range_eq] at h
  obtain ⟨x0⟩ : Nonempty ↥(pullback (pullback.snd (πΓ(I, s, w))
    D.unmarked.inclusion) sΩ) := inferInstance
  have hconnK : ConnectedSpace ↥(pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sK : Scheme.{0}) := by
    haveI := hpre
    exact ConnectedSpace.mk ⟨((pullbackLeftPullbackSndIso (pullback.snd (πΓ(I, s, w))
        D.unmarked.inclusion) sK (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))).inv ≫
        pullback.fst (pullback.snd (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) sK)
          (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))) x0⟩
  intro Z fstZ sndZ hpb
  have e := hpb.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)
  let hh : Z ≃ₜ (pullback (pullback.snd (πΓ(I, s, w))
      D.unmarked.inclusion) sK : Scheme.{0}) :=
    { toFun := ⇑e.hom
      invFun := ⇑e.inv
      left_inv := fun a => by
        have h : (e.hom ≫ e.inv) a = a := by rw [e.hom_inv_id]; rfl
        simpa only [Scheme.Hom.comp_apply] using h
      right_inv := fun b => by
        have h : (e.inv ≫ e.hom) b = b := by rw [e.inv_hom_id]; rfl
        simpa only [Scheme.Hom.comp_apply] using h
      continuous_toFun := e.hom.continuous
      continuous_invFun := e.inv.continuous }
  exact hh.connectedSpace_iff.mpr hconnK

/-- Fiber degree and connectedness for an abstract Hilbert graph locus whose fibers over
the unmarked locus have the prescribed bihomogeneous Hilbert polynomial. -/
theorem fiberDegree_and_connected_of_hilbertPoly (e d : ℕ)
    (hPoly : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (sH : Spec (.of K) ⟶ S)
      (hsH : ∃ b : Spec (.of K) ⟶ D.unmarked.space, b ≫ D.unmarked.inclusion = sH),
      ∃ (eZ : pullback (πΓ(I, s, w)) sH ⟶ pullback w (sH ≫ s)) (_ : IsClosedImmersion eZ)
        (h : IsGrothendieckProjective (pullback.snd w (sH ≫ s))),
        @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ (pullback w (sH ≫ s))
            ⟨pullback.snd w (sH ≫ s)⟩ h
            ((Scheme.Modules.pushforward eZ).obj (SheafOfModules.unit _))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ s))).obj
              ((InvertibleSheaf.pullback q).obj O1))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ s))).obj
              ((InvertibleSheaf.pullback r).obj H)) (graphPolynomial (R := ℚ) e d) ∧
          eZ ≫ pullback.fst w (sH ≫ s) =
            pullback.fst (πΓ(I, s, w)) sH ≫ I.subschemeι ≫ pullback.snd s w ∧
          eZ ≫ pullback.snd w (sH ≫ s) = pullback.snd (πΓ(I, s, w)) sH) :
    (∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D) (K : Type 0) [Field K] [IsAlgClosed K]
      (t : Spec (.of K) ⟶ T),
      fiberEulerDegree (curveToMarked D)
        ((pullbackLeftPullbackSndIso (πΓ(I, s, w)) D.unmarked.inclusion
            D.marked.forget).hom ≫
          projToY w s I (D.marked.forget ≫ D.unmarked.inclusion) Y r hr) H K (t ≫ a) =
        (d : ℤ)) ∧
    GeometricallyConnected (pullback.snd (πΓ(I, s, w)) D.unmarked.inclusion) :=
  ⟨fiberDegree_of_hilbertPoly D Y r hr H e d hPoly,
    geometricallyConnected_of_hilbertPoly D Y r H e d hPoly⟩

end General

/-- On the fibers of the Hilbert graph locus over `Spec ℂ`, the Euler-characteristic
degree of the pullback of the ample sheaf is `d`, and the universal curve over the
unmarked locus has geometrically connected fibers. -/
@[blueprint "hilbert_graph_fiber_degree"]
theorem hilbertGraphLoci_fiberDegree_and_connected
    (Y : Over Base) [IsGrothendieckProjective Y.hom] [LocallyOfFinitePresentation Y.hom]
    (H : InvertibleSheaf Y.left) (hH : (LineBundleClass.mk H).IsAmple)
    (n d : ℕ) (he : 3 ≤ 3 * d + n) :
    let e := 3 * d + n - 2
    let Pf := relativeProjectiveE Base e
    let Ws := pullback Pf.hom Y.hom
    let w := pullback.fst Pf.hom Y.hom ≫ Pf.hom
    letI : IsGrothendieckProjective Pf.hom := (relativeProjectiveE_package Base e).1
    letI : LocallyOfFinitePresentation Pf.hom := (relativeProjectiveE_package Base e).2.1
    letI : IsGrothendieckProjective w := ambientProjective Pf Y
    letI : LocallyOfFinitePresentation w := ambientLocallyOfFinitePresentation Pf Y
    let L₁ := (InvertibleSheaf.pullback (pullback.fst Pf.hom Y.hom)).obj
      (relativeProjectiveO1 Base e)
    let L₂ := (InvertibleSheaf.pullback (pullback.snd Pf.hom Y.hom)).obj H
    let poly := graphPolynomial (R := ℚ) e d
    let hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂) :=
      ambientTensorRelativelyAmple e Y H hH
    let Hs := bihomogeneousHilbertScheme Ws w L₁ L₂ hA poly
    let I : (pullback Hs.hom w).IdealSheafData := (universalIdeal Ws w L₁ L₂ hA poly).val
    let D := hilbertGraphLoci Y H hH n d he
    letI := D.unmarked.locallyOfFinitePresentation
    (∀ {T : Scheme.{0}} (a : T ⟶ markedScheme D) (K : Type 0) [Field K] [IsAlgClosed K]
      (t : Spec (.of K) ⟶ T),
      fiberEulerDegree (curveToMarked D)
        ((pullbackLeftPullbackSndIso (πΓ(I, Hs.hom, w)) D.unmarked.inclusion
            D.marked.forget).hom ≫
          projToY w Hs.hom I (D.marked.forget ≫ D.unmarked.inclusion) Y
            (pullback.snd Pf.hom Y.hom)
            (pullback.condition (f := Pf.hom) (g := Y.hom)).symm) H K (t ≫ a) = (d : ℤ)) ∧
    GeometricallyConnected (pullback.snd (πΓ(I, Hs.hom, w)) D.unmarked.inclusion) := by
  intro e Pf Ws w
  haveI : IsGrothendieckProjective Pf.hom := (relativeProjectiveE_package Base e).1
  haveI : LocallyOfFinitePresentation Pf.hom := (relativeProjectiveE_package Base e).2.1
  haveI : IsGrothendieckProjective w := ambientProjective Pf Y
  haveI : LocallyOfFinitePresentation w := ambientLocallyOfFinitePresentation Pf Y
  let L₁t := (InvertibleSheaf.pullback (pullback.fst Pf.hom Y.hom)).obj
    (relativeProjectiveO1 Base e)
  let L₂t := (InvertibleSheaf.pullback (pullback.snd Pf.hom Y.hom)).obj H
  let hAt : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁t L₂t) :=
    ambientTensorRelativelyAmple e Y H hH
  let Hst := bihomogeneousHilbertScheme Ws w L₁t L₂t hAt (graphPolynomial (R := ℚ) e d)
  let It : (pullback Hst.hom w).IdealSheafData :=
    (universalIdeal Ws w L₁t L₂t hAt (graphPolynomial (R := ℚ) e d)).val
  let Dt := hilbertGraphLoci Y H hH n d he
  haveI : LocallyOfFinitePresentation (pullback.snd (πΓ(It, Hst.hom, w)) Dt.unmarked.inclusion) :=
    Dt.unmarked.locallyOfFinitePresentation
  have hPoly : ∀ (K : Type 0) [Field K] [IsAlgClosed K] (sH : Spec (.of K) ⟶ Hst.left)
      (hsH : ∃ b : Spec (.of K) ⟶ Dt.unmarked.space, b ≫ Dt.unmarked.inclusion = sH),
      ∃ (eZ : pullback (πΓ(It, Hst.hom, w)) sH ⟶ pullback w (sH ≫ Hst.hom))
        (_ : IsClosedImmersion eZ)
        (h : IsGrothendieckProjective (pullback.snd w (sH ≫ Hst.hom))),
        @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ (pullback w (sH ≫ Hst.hom))
            ⟨pullback.snd w (sH ≫ Hst.hom)⟩ h
            ((Scheme.Modules.pushforward eZ).obj (SheafOfModules.unit _))
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ Hst.hom))).obj L₁t)
            ((InvertibleSheaf.pullback (pullback.fst w (sH ≫ Hst.hom))).obj L₂t)
            (graphPolynomial (R := ℚ) e d) ∧
          eZ ≫ pullback.fst w (sH ≫ Hst.hom) =
            pullback.fst (πΓ(It, Hst.hom, w)) sH ≫ It.subschemeι ≫ pullback.snd Hst.hom w ∧
          eZ ≫ pullback.snd w (sH ≫ Hst.hom) =
            pullback.snd (πΓ(It, Hst.hom, w)) sH := by
    intro K _ _ sH hsH
    obtain ⟨b, hb⟩ := hsH
    have hfr := (Dt.unmarked.factors_iff _ sH).mp ⟨b, hb⟩
    obtain ⟨hgraphclosed, -, -⟩ := isFramedNodalPullback_components Pf.hom
      (relativeProjectiveO1 Base e) (πΓ(It, Hst.hom, w))
      (It.subschemeι ≫ pullback.snd Hst.hom w ≫ pullback.fst Pf.hom Y.hom)
      Hst.hom (graph_comm w Hst.hom It Pf.hom (pullback.fst Pf.hom Y.hom) rfl) sH hfr
    obtain ⟨h, hh⟩ := (universalIdeal Ws w L₁t L₂t hAt (graphPolynomial (R := ℚ) e d)).property.2.2 K sH
    refine ⟨pullback.lift
        (pullback.fst (πΓ(It, Hst.hom, w)) sH ≫ It.subschemeι ≫ pullback.snd Hst.hom w)
        (pullback.snd (πΓ(It, Hst.hom, w)) sH) (by
          rw [Category.assoc, Category.assoc, ← pullback.condition]
          change pullback.fst (πΓ(It, Hst.hom, w)) sH ≫ πΓ(It, Hst.hom, w) ≫ Hst.hom = _
          rw [pullback.condition_assoc]), ?_, h, hh, pullback.lift_fst _ _ _,
      pullback.lift_snd _ _ _⟩
    haveI : IsProper w := inferInstance
    have hmono : Mono (pullback.lift
        (pullback.fst (πΓ(It, Hst.hom, w)) sH ≫ It.subschemeι ≫ pullback.snd Hst.hom w)
        (pullback.snd (πΓ(It, Hst.hom, w)) sH) (by
          rw [Category.assoc, Category.assoc, ← pullback.condition]
          change pullback.fst (πΓ(It, Hst.hom, w)) sH ≫ πΓ(It, Hst.hom, w) ≫ Hst.hom = _
          rw [pullback.condition_assoc])) := by
      refine ⟨fun {T} f g h => ?_⟩
      haveI := hgraphclosed
      apply (cancel_mono (graphPullback (πΓ(It, Hst.hom, w))
        (It.subschemeι ≫ pullback.snd Hst.hom w ≫ pullback.fst Pf.hom Y.hom)
        Hst.hom Pf.hom (graph_comm w Hst.hom It Pf.hom (pullback.fst Pf.hom Y.hom) rfl)
        sH)).mp
      apply pullback.hom_ext
      · have h2 := congrArg
          (fun k : T ⟶ pullback w (sH ≫ Hst.hom) => k ≫ pullback.snd w (sH ≫ Hst.hom)) h
        simpa [graphPullback] using h2
      · have h2 := congrArg
          (fun k : T ⟶ pullback w (sH ≫ Hst.hom) =>
            k ≫ pullback.fst w (sH ≫ Hst.hom) ≫ pullback.fst Pf.hom Y.hom) h
        simpa [graphPullback, Category.assoc] using h2
    haveI := hmono
    exact Stacks.AlgebraicGeometry.isClosedImmersion_of_mono_of_isProper_of_comp
      (pullback.snd (πΓ(It, Hst.hom, w)) sH) (pullback.snd w (sH ≫ Hst.hom)) _
      (pullback.lift_snd _ _ _)
  haveI : IsProper w := inferInstance
  exact fiberDegree_and_connected_of_hilbertPoly Dt Y (pullback.snd Pf.hom Y.hom)
    (pullback.condition (f := Pf.hom) (g := Y.hom)).symm H e d hPoly

end HodgeAtoms.HilbertGraph
