module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_functor
public import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.RepresentedBy
import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.Topology.Sheaves.Cohomology.Instances
import Mathlib.Algebra.MvPolynomial.Funext
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.EulerPolynomialProper
import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import StacksFrontier.AlgebraicGeometry.ClosurePointDimension.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPower
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.Monoidal
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerBridge
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafificationTensor
import StacksFrontier.AlgebraicGeometry.CohomologyZeroLinear.Basic
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.Algebra.Polynomial.Decomposition
import TauCeti.Algebra.MvPolynomial.AevalConstX
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.IdealSheaf.Image.Basic
import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Ample
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.SchemeRepresentation
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import StacksFrontier.AlgebraicGeometry.Quot.HilbertFunctorClosedImmersionLocus
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.LocallyBounded
import StacksFrontier.AlgebraicGeometry.RelativeSerreVanishing.Basic
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveClosedImmersionFibreHilbert
import TauCeti.AlgebraicGeometry.Sites.Big.OpenRepresentability
import TauCeti.AlgebraicGeometry.IdealSheaf.Gluing
import TauCeti.CategoryTheory.Comma.Over
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import Mathlib.AlgebraicGeometry.Sites.BigZariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
import StacksFrontier.AlgebraicGeometry.Stacks.ObjectPropertyClosedLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import StacksFrontier.AlgebraicGeometry.InvertibleRankOneScheme.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
import HodgeAtoms.Nodes.«def».concept.relatively_ample_invertible_sheaf.api
import Hironaka.Scheme.ProjectiveBundle.Proper
import StacksFrontier.AlgebraicGeometry.Topologies.Ph.ChowConsumption
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open CategoryTheory.Limits Opposite

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- The bihomogeneous Hilbert property transports along an isomorphism of schemes over a
field, given isomorphisms of the pulled-back coefficient sheaf and line bundles. -/
private theorem hasBihom_of_pullback_iso {K : Type u} [Field K] {X Y : Scheme.{u}} (g : X ⟶ Y)
    [IsIso g]
    [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))] [g.IsOver (Spec (.of K))]
    [IsGrothendieckProjective (X ↘ Spec (.of K))] [IsGrothendieckProjective (Y ↘ Spec (.of K))]
    {F' : Y.Modules} {L₁' L₂' : TauCeti.AlgebraicGeometry.InvertibleSheaf Y}
    {F : X.Modules} {L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X}
    (eF : (Scheme.Modules.pullback g).obj F' ≅ F)
    (eL₁ : (Scheme.Modules.pullback g).obj L₁'.obj ≅ L₁.obj)
    (eL₂ : (Scheme.Modules.pullback g).obj L₂'.obj ≅ L₂.obj)
    (P : MvPolynomial (Fin 2) ℚ)
    (h : HodgeAtoms.HasBihomogeneousHilbertPolynomial K Y F' L₁' L₂' P) :
    HodgeAtoms.HasBihomogeneousHilbertPolynomial K X F L₁ L₂ P := by
  have eTP : ∀ {Z : Scheme.{u}} (A B : Z.Modules),
      TauCeti.SheafOfModules.tensorProduct Z.sheaf A B ≅ A ⊗ B := by
    intro Z A B
    exact TauCeti.SheafOfModules.tensorProductIso Z.sheaf A B ≪≫
      (SheafOfModules.tensorUnderlyingIso A B).symm
  have epowM : ∀ (M : Y.Modules) (m : ℕ),
      (Scheme.Modules.pullback g).obj (TauCeti.tensorPow M m) ≅
        TauCeti.tensorPow ((Scheme.Modules.pullback g).obj M) m := by
    intro M m
    induction m with
    | zero => exact Scheme.Modules.pullbackObjUnitIso g
    | succ k ih =>
      exact asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M
        (TauCeti.tensorPow M k)) ≪≫ tensorIso (Iso.refl _) ih
  have epowIso : ∀ {A B : X.Modules} (e : A ≅ B) (m : ℕ),
      TauCeti.tensorPow A m ≅ TauCeti.tensorPow B m := fun e m =>
    ⟨TauCeti.tensorPowMap e.hom m, TauCeti.tensorPowMap e.inv m,
      by rw [← TauCeti.tensorPowMap_comp, Iso.hom_inv_id, TauCeti.tensorPowMap_id],
      by rw [← TauCeti.tensorPowMap_comp, Iso.inv_hom_id, TauCeti.tensorPowMap_id]⟩
  have etwist : ∀ m₁ m₂ : ℕ, HodgeAtoms.bihomogeneousTwist X F L₁ L₂ m₁ m₂ ≅
      (Scheme.Modules.pullback g).obj
        (HodgeAtoms.bihomogeneousTwist Y F' L₁' L₂' m₁ m₂) := by
    intro m₁ m₂
    have e1 : HodgeAtoms.bihomogeneousTwist X F L₁ L₂ m₁ m₂ ≅
        (F ⊗ (TauCeti.tensorPow L₁ m₁).obj) ⊗ (TauCeti.tensorPow L₂ m₂).obj :=
      eTP _ _ ≪≫ tensorIso (eTP _ _) (Iso.refl _)
    have e1Y : HodgeAtoms.bihomogeneousTwist Y F' L₁' L₂' m₁ m₂ ≅
        (F' ⊗ (TauCeti.tensorPow L₁' m₁).obj) ⊗ (TauCeti.tensorPow L₂' m₂).obj :=
      eTP _ _ ≪≫ tensorIso (eTP _ _) (Iso.refl _)
    have ep1 : (Scheme.Modules.pullback g).obj (TauCeti.tensorPow L₁' m₁).obj ≅
        (TauCeti.tensorPow L₁ m₁).obj :=
      ((Scheme.Modules.pullback g).mapIso
        (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L₁' m₁))) ≪≫
        epowM L₁'.obj m₁ ≪≫ epowIso eL₁ m₁ ≪≫
        eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L₁ m₁).symm
    have ep2 : (Scheme.Modules.pullback g).obj (TauCeti.tensorPow L₂' m₂).obj ≅
        (TauCeti.tensorPow L₂ m₂).obj :=
      ((Scheme.Modules.pullback g).mapIso
        (eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L₂' m₂))) ≪≫
        epowM L₂'.obj m₂ ≪≫ epowIso eL₂ m₂ ≪≫
        eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L₂ m₂).symm
    refine e1 ≪≫ tensorIso (tensorIso eF.symm ep1.symm) ep2.symm ≪≫
      tensorIso (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) F'
        (TauCeti.tensorPow L₁' m₁).obj)).symm (Iso.refl _) ≪≫
      (asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g)
        (F' ⊗ (TauCeti.tensorPow L₁' m₁).obj) (TauCeti.tensorPow L₂' m₂).obj)).symm ≪≫
      ((Scheme.Modules.pullback g).mapIso e1Y).symm
  obtain ⟨hc, N, hN⟩ := h
  have hFX : SheafOfModules.IsCoherent F := by
    haveI := hc
    have hRoot : Stacks.Root.SheafOfModules.IsCoherent F' :=
      ⟨hc.isFiniteType, fun U I _ φ => hc.isFiniteType_kernel φ⟩
    haveI := hRoot
    haveI : LocallyOfFiniteType (X ↘ Spec (.of K)) := inferInstance
    haveI : IsLocallyNoetherian X :=
      LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of K))
    have hRootPull : Stacks.Root.SheafOfModules.IsCoherent
        ((Scheme.Modules.pullback g).obj F') :=
      Stacks.AlgebraicGeometry.isCoherent_pullback g F'
    have hcoh : SheafOfModules.IsCoherent ((Scheme.Modules.pullback g).obj F') :=
      ⟨hRootPull.isFiniteType, fun X _ φ => hRootPull.kernel_isFiniteType X _ φ⟩
    haveI := hcoh
    exact SheafOfModules.IsCoherent.of_iso (M := (Scheme.Modules.pullback g).obj F') eF
  refine ⟨hFX, N, fun m₁ m₂ h1 h2 => ?_⟩
  obtain ⟨n, hfin, hvan, heval⟩ := hN m₁ m₂ h1 h2
  have e1 : ∀ i : ℕ, TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (HodgeAtoms.bihomogeneousTwist X F L₁ L₂ m₁ m₂) i ≃ₗ[K]
      TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (HodgeAtoms.bihomogeneousTwist Y F' L₁' L₂' m₁ m₂) i := fun i =>
    (Scheme.Modules.cohomologyBaseLinearEquivOfIso K (etwist m₁ m₂) i).trans
      (g.cohomologyPullbackBaseLinearEquivOfIsIso K _ i)
  refine ⟨n, fun i => ?_, fun i hi => ?_, ?_⟩
  · haveI := hfin i
    exact (e1 i).symm.finiteDimensional
  · haveI := hvan i hi
    exact (e1 i).injective.subsingleton
  · rw [heval]
    congr 1
    rw [← AlgebraicGeometry.Scheme.Hom.eulerCharBelow_pullback_of_isIso g K _ n,
      Scheme.Modules.eulerCharBelow_congr K (etwist m₁ m₂) n]

/-- The canonical identification of the pullback of `W` along `T ⟶ V ⟶ S` with the pullback
of the restricted morphism `W|_V ⟶ V` along `T ⟶ V`. -/
noncomputable def pullbackOpensIso {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    (V : S.Opens) (T : Over V.toScheme) :
    pullback T.hom (morphismRestrict w V) ≅ pullback (T.hom ≫ V.ι) w :=
  ((IsPullback.of_hasPullback T.hom (morphismRestrict w V)).paste_vert
    (isPullback_morphismRestrict w V)).isoPullback

theorem pullbackOpensIso_hom_fst {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    (V : S.Opens) (T : Over V.toScheme) :
    (pullbackOpensIso W w V T).hom ≫ pullback.fst (T.hom ≫ V.ι) w =
      pullback.fst T.hom (morphismRestrict w V) := by
  simp only [pullbackOpensIso, IsPullback.isoPullback_hom_fst]

theorem pullbackOpensIso_hom_snd {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    (V : S.Opens) (T : Over V.toScheme) :
    (pullbackOpensIso W w V T).hom ≫ pullback.snd (T.hom ≫ V.ι) w =
      pullback.snd T.hom (morphismRestrict w V) ≫ (w ⁻¹ᵁ V).ι := by
  simp only [pullbackOpensIso, IsPullback.isoPullback_hom_snd]

/-- The subscheme map of an ideal sheaf along an isomorphism is an isomorphism. -/
private lemma isIso_subschemeMap_map_of_isIso {X Y : Scheme.{u}} (I : X.IdealSheafData)
    {f : X ⟶ Y} [IsIso f] : IsIso (Scheme.IdealSheafData.subschemeMap I (I.map f) f le_rfl) := by
  have key : ∀ {Z : Scheme.{u}} (J : Z.IdealSheafData) (h : J ≤ J.map (𝟙 Z)),
      Scheme.IdealSheafData.subschemeMap J J (𝟙 Z) h = 𝟙 J.subscheme := by
    intro Z J h
    apply (cancel_mono J.subschemeι).mp
    rw [Scheme.IdealSheafData.subschemeMap_subschemeι]
    simp
  have hmap : (I.map f).map (inv f) = I := by
    rw [← Scheme.IdealSheafData.map_comp, IsIso.hom_inv_id, Scheme.IdealSheafData.map_id]
  have h' : I ≤ (I.map f).map (inv f) := le_of_eq hmap.symm
  have hcomp : Scheme.IdealSheafData.subschemeMap I (I.map f) f le_rfl ≫
      Scheme.IdealSheafData.subschemeMap (I.map f) I (inv f) h' = 𝟙 I.subscheme := by
    apply (cancel_mono I.subschemeι).mp
    rw [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, ← Category.assoc,
      Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  have hcomp2 : Scheme.IdealSheafData.subschemeMap (I.map f) I (inv f) h' ≫
      Scheme.IdealSheafData.subschemeMap I (I.map f) f le_rfl = 𝟙 (I.map f).subscheme := by
    apply (cancel_mono (I.map f).subschemeι).mp
    rw [Category.assoc, Scheme.IdealSheafData.subschemeMap_subschemeι, ← Category.assoc,
      Scheme.IdealSheafData.subschemeMap_subschemeι, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  exact ⟨⟨Scheme.IdealSheafData.subschemeMap (I.map f) I (inv f) h', hcomp, hcomp2⟩⟩

/-- Grothendieck projectivity is preserved under precomposition with an isomorphism. -/
private lemma isGrothendieckProjective_comp_isIso_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    [IsGrothendieckProjective f] (e : Z ≅ X) : IsGrothendieckProjective (e.hom ≫ f) := by
  obtain ⟨E, hqc, hft, i, hi, hcomp⟩ :=
    IsGrothendieckProjective.exists_isClosedImmersion (f := f)
  exact ⟨E, hqc, hft, e.hom ≫ i, inferInstance, by rw [Category.assoc, hcomp]⟩

/-- The fibre Hilbert condition passes along an isomorphism of geometric fibres over the field
which matches the two line bundles and the two closed subschemes. -/
private theorem hilbertFiber_transport_iso {X Y Z Z' : Scheme.{u}} {K : Type u} [Field K]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) (ψ : X ≅ Y) (hψ : ψ.hom ≫ q = p)
    {L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X}
    {M₁ M₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y}
    (eL₁ : (Scheme.Modules.pullback ψ.hom).obj M₁.obj ≅ L₁.obj)
    (eL₂ : (Scheme.Modules.pullback ψ.hom).obj M₂.obj ≅ L₂.obj)
    (e : Z ⟶ X) (e' : Z' ⟶ Y) (ζ : Z ≅ Z') (hζ : ζ.hom ≫ e' = e ≫ ψ.hom)
    (poly : MvPolynomial (Fin 2) ℚ)
    (h : ∃ (h : IsGrothendieckProjective q),
      @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ Y ⟨q⟩ h
        ((Scheme.Modules.pushforward e').obj (SheafOfModules.unit Z'.ringCatSheaf))
        M₁ M₂ poly) :
    ∃ (h : IsGrothendieckProjective p),
      @HodgeAtoms.HasBihomogeneousHilbertPolynomial K _ X ⟨p⟩ h
        ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit Z.ringCatSheaf))
        L₁ L₂ poly := by
  obtain ⟨hq, hH⟩ := h
  have hp : IsGrothendieckProjective p := by
    rw [← hψ]
    exact isGrothendieckProjective_comp_isIso_hom q ψ
  refine ⟨hp, ?_⟩
  let : X.Over (Spec (.of K)) := ⟨p⟩
  let : Y.Over (Spec (.of K)) := ⟨q⟩
  have : ψ.hom.IsOver (Spec (.of K)) := ⟨hψ⟩
  have : IsGrothendieckProjective (X ↘ Spec (.of K)) := hp
  have : IsGrothendieckProjective (Y ↘ Spec (.of K)) := hq
  have he : e' ≫ inv ψ.hom = ζ.inv ≫ e := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← hζ, Iso.inv_hom_id_assoc]
  have eF : (Scheme.Modules.pullback ψ.hom).obj
      ((Scheme.Modules.pushforward e').obj (SheafOfModules.unit Z'.ringCatSheaf)) ≅
      (Scheme.Modules.pushforward e).obj (SheafOfModules.unit Z.ringCatSheaf) :=
    (ψ.hom.pullbackIsoPushforwardInv).app _ ≪≫
      (Scheme.Modules.pushforwardComp e' (inv ψ.hom)).app _ ≪≫
      (Scheme.Modules.pushforwardCongr he).app _ ≪≫
      ((Scheme.Modules.pushforwardComp ζ.inv e).app _).symm ≪≫
      (Scheme.Modules.pushforward e).mapIso (HodgeAtoms.pushforwardUnitIsoOfIso ζ.symm)
  exact hasBihom_of_pullback_iso ψ.hom eF eL₁ eL₂ poly hH

/-- The bihomogeneous Hilbert fibre condition over an open subscheme `V` of the base is the
same condition over the whole base for the transported ideal sheaf. -/
theorem hilbertFiberCondition_opens {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W) (poly : MvPolynomial (Fin 2) ℚ)
    (V : S.Opens) (T : Over V.toScheme)
    (I : (pullback T.hom (morphismRestrict w V)).IdealSheafData) :
    hilbertFiberCondition (w ⁻¹ᵁ V).toScheme (morphismRestrict w V)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₁)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₂) poly T I ↔
      hilbertFiberCondition W w L₁ L₂ poly (Over.mk (T.hom ≫ V.ι))
        (I.map (pullbackOpensIso W w V T).hom) := by
  set φ := pullbackOpensIso W w V T with hφ
  set J := I.map φ.hom with hJ
  have : IsIso (Scheme.IdealSheafData.subschemeMap I J φ.hom le_rfl) :=
    isIso_subschemeMap_map_of_isIso I
  set θ := asIso (Scheme.IdealSheafData.subschemeMap I J φ.hom le_rfl) with hθ
  have hθι : θ.hom ≫ J.subschemeι = I.subschemeι ≫ φ.hom :=
    Scheme.IdealSheafData.subschemeMap_subschemeι I J φ.hom le_rfl
  have hfac : θ.hom ≫ J.subschemeι ≫ pullback.fst (T.hom ≫ V.ι) w =
      I.subschemeι ≫ pullback.fst T.hom (morphismRestrict w V) := by
    rw [← Category.assoc, hθι, Category.assoc, hφ, pullbackOpensIso_hom_fst]
  have hflat : Flat (I.subschemeι ≫ pullback.fst T.hom (morphismRestrict w V)) ↔
      Flat (J.subschemeι ≫ pullback.fst (T.hom ≫ V.ι) w) := by
    rw [← hfac]
    exact MorphismProperty.cancel_left_of_respectsIso @Flat θ.hom _
  have hlfp : LocallyOfFinitePresentation
        (I.subschemeι ≫ pullback.fst T.hom (morphismRestrict w V)) ↔
      LocallyOfFinitePresentation (J.subschemeι ≫ pullback.fst (T.hom ≫ V.ι) w) := by
    rw [← hfac]
    exact MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation θ.hom _
  refine and_congr hflat (and_congr hlfp (forall_congr' fun K => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun s => ?_))
  have hP : IsPullback (pullback.fst (morphismRestrict w V) (s ≫ T.hom) ≫ (w ⁻¹ᵁ V).ι)
      (pullback.snd (morphismRestrict w V) (s ≫ T.hom)) w ((s ≫ T.hom) ≫ V.ι) :=
    (IsPullback.of_hasPullback (morphismRestrict w V) (s ≫ T.hom)).paste_horiz
      (isPullback_morphismRestrict w V).flip
  have hσ : s ≫ T.hom ≫ V.ι = (s ≫ T.hom) ≫ V.ι := (Category.assoc _ _ _).symm
  set ψ : pullback w (s ≫ T.hom ≫ V.ι) ≅ pullback (morphismRestrict w V) (s ≫ T.hom) :=
    pullback.congrHom rfl hσ ≪≫ hP.isoPullback.symm with hψ
  have hψfst : ψ.hom ≫ pullback.fst (morphismRestrict w V) (s ≫ T.hom) ≫ (w ⁻¹ᵁ V).ι =
      pullback.fst w (s ≫ T.hom ≫ V.ι) := by
    simp [hψ]
  have hψsnd : ψ.hom ≫ pullback.snd (morphismRestrict w V) (s ≫ T.hom) =
      pullback.snd w (s ≫ T.hom ≫ V.ι) := by
    simp [hψ]
  have eL : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf W,
      (Scheme.Modules.pullback ψ.hom).obj
        ((Scheme.Modules.pullback (pullback.fst (morphismRestrict w V) (s ≫ T.hom))).obj
          ((Scheme.Modules.pullback (w ⁻¹ᵁ V).ι).obj L.obj)) ≅
      (Scheme.Modules.pullback (pullback.fst w (s ≫ T.hom ≫ V.ι))).obj L.obj := fun L =>
    (Scheme.Modules.pullback ψ.hom).mapIso
        ((Scheme.Modules.pullbackComp _ _).app L.obj) ≪≫
      (Scheme.Modules.pullbackComp _ _).app L.obj ≪≫
      (Scheme.Modules.pullbackCongr hψfst).app L.obj
  set z' := pullback (I.subschemeι ≫ pullback.fst T.hom (morphismRestrict w V)) s
  set z := pullback (J.subschemeι ≫ pullback.fst (T.hom ≫ V.ι) w) s
  have hζ₁ : (J.subschemeι ≫ pullback.fst (T.hom ≫ V.ι) w) ≫ 𝟙 _ =
      inv θ.hom ≫ I.subschemeι ≫ pullback.fst T.hom (morphismRestrict w V) := by
    rw [Category.comp_id, ← hfac, IsIso.inv_hom_id_assoc]
  set ζ : z ≅ z' := asIso (pullback.map (J.subschemeι ≫ pullback.fst (T.hom ≫ V.ι) w) s
      (I.subschemeι ≫ pullback.fst T.hom (morphismRestrict w V)) s (inv θ.hom) (𝟙 _) (𝟙 _)
      hζ₁ (by simp)) with hζ
  have hζfst : ζ.hom ≫ pullback.fst (I.subschemeι ≫ pullback.fst T.hom (morphismRestrict w V)) s =
      pullback.fst (J.subschemeι ≫ pullback.fst (T.hom ≫ V.ι) w) s ≫ inv θ.hom :=
    pullback.lift_fst _ _ _
  have hζsnd : ζ.hom ≫ pullback.snd (I.subschemeι ≫ pullback.fst T.hom (morphismRestrict w V)) s =
      pullback.snd (J.subschemeι ≫ pullback.fst (T.hom ≫ V.ι) w) s := by
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have hIJ : inv θ.hom ≫ I.subschemeι ≫ pullback.snd T.hom (morphismRestrict w V) ≫
      (w ⁻¹ᵁ V).ι = J.subschemeι ≫ pullback.snd (T.hom ≫ V.ι) w := by
    rw [IsIso.inv_comp_eq, ← Category.assoc θ.hom, hθι, Category.assoc, hφ,
      pullbackOpensIso_hom_snd]
  have he : ∀ (e : z ⟶ pullback w (s ≫ T.hom ≫ V.ι))
      (e' : z' ⟶ pullback (morphismRestrict w V) (s ≫ T.hom)),
      e ≫ pullback.fst _ _ = pullback.fst _ s ≫ J.subschemeι ≫ pullback.snd (T.hom ≫ V.ι) w →
      e ≫ pullback.snd _ _ = pullback.snd _ s →
      e' ≫ pullback.fst _ _ =
        pullback.fst _ s ≫ I.subschemeι ≫ pullback.snd T.hom (morphismRestrict w V) →
      e' ≫ pullback.snd _ _ = pullback.snd _ s →
      ζ.hom ≫ e' = e ≫ ψ.hom := by
    intro e e' h₁ h₂ h₁' h₂'
    apply pullback.hom_ext
    · apply (cancel_mono (w ⁻¹ᵁ V).ι).mp
      simp only [Category.assoc]
      rw [hψfst, h₁, reassoc_of% h₁', reassoc_of% hζfst, hIJ]
    · simp only [Category.assoc]
      rw [hψsnd, h₂, h₂', hζsnd]
  constructor
  · intro h
    refine hilbertFiber_transport_iso (pullback.snd w (s ≫ T.hom ≫ V.ι))
      (pullback.snd (morphismRestrict w V) (s ≫ T.hom)) ψ hψsnd
      (L₁ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst _ _)).obj L₁)
      (L₂ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst _ _)).obj L₂)
      (eL L₁) (eL L₂) _ _ ζ (he _ _ ?_ ?_ ?_ ?_) poly h
    all_goals first | exact pullback.lift_fst _ _ _ | exact pullback.lift_snd _ _ _
  · intro h
    have eL' : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf W,
        (Scheme.Modules.pullback ψ.symm.hom).obj
          ((Scheme.Modules.pullback (pullback.fst w (s ≫ T.hom ≫ V.ι))).obj L.obj) ≅
        (Scheme.Modules.pullback (pullback.fst (morphismRestrict w V) (s ≫ T.hom))).obj
          ((Scheme.Modules.pullback (w ⁻¹ᵁ V).ι).obj L.obj) := fun L =>
      (Scheme.Modules.pullback ψ.inv).mapIso (eL L).symm ≪≫
        (Scheme.Modules.pullbackComp ψ.inv ψ.hom).app _ ≪≫
        (Scheme.Modules.pullbackCongr ψ.inv_hom_id).app _ ≪≫
        (Scheme.Modules.pullbackId _).app _
    have hψ' : ψ.symm.hom ≫ pullback.snd w (s ≫ T.hom ≫ V.ι) =
        pullback.snd (morphismRestrict w V) (s ≫ T.hom) := by
      rw [Iso.symm_hom, Iso.inv_comp_eq, hψsnd]
    have he' : ∀ (e : z ⟶ pullback w (s ≫ T.hom ≫ V.ι))
        (e' : z' ⟶ pullback (morphismRestrict w V) (s ≫ T.hom)),
        ζ.hom ≫ e' = e ≫ ψ.hom → ζ.symm.hom ≫ e = e' ≫ ψ.symm.hom := by
      intro e e' h
      exact ζ.inv_comp_eq.mpr ((ψ.eq_comp_inv.mpr h.symm).trans (Category.assoc _ _ _))
    refine hilbertFiber_transport_iso (pullback.snd (morphismRestrict w V) (s ≫ T.hom))
      (pullback.snd w (s ≫ T.hom ≫ V.ι)) ψ.symm hψ'
      (L₁ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst _ _)).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₁))
      (L₂ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst _ _)).obj
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₂))
      (M₁ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst _ _)).obj L₁)
      (M₂ := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst _ _)).obj L₂)
      (eL' L₁) (eL' L₂) _ _ ζ.symm (he' _ _ (he _ _ ?_ ?_ ?_ ?_)) poly h
    all_goals first | exact pullback.lift_fst _ _ _ | exact pullback.lift_snd _ _ _

end HodgeAtoms.BihomogeneousHilbert
