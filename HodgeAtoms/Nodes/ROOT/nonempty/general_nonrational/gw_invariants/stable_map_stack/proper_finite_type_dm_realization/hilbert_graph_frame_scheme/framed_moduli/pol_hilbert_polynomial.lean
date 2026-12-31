module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pol_fiber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.stable_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists.graphPolynomial.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_action.polarization_rigid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison.api
public import HodgeAtoms.Nodes.def.stack_layer.users.stable_maps.arithmetic_genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero.api
public import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.proper_coherent_finite
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
public import TauCeti.CategoryTheory.Monoidal.Braided.TensorPow
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import StacksFrontier.AlgebraicGeometry.TopDegreeCoherentFiniteness.Scalars
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.GaCohomologyAddEquiv
public import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.SpecFieldSplitting

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- Over a field, a scheme with a very ample invertible sheaf is Grothendieck-projective over
the field. The proof transports the complete-linear-series closed immersion through the basis
comparison of the free module of global sections and its projective bundle. -/
theorem isGrothendieckProjective_of_isVeryAmple
    {K : Type} [Field K] {X : Scheme.{0}} [X.Over (Spec (.of K))]
    (L : InvertibleSheaf X) (hL : IsVeryAmple K X L) :
    IsGrothendieckProjective (X ↘ Spec (.of K)) := by
  classical
  obtain ⟨r, s, jₛ, hjₛ, hjₛbase, hchart⟩ := (IsVeryAmple_iff K X L).mp hL
  have hRank : Module.finrank K Γ(L.obj, ⊤) = r + 1 := by
    rw [Module.finrank_eq_card_basis s]
    simp
  obtain ⟨jₛ, hjₛ, hjₛbase, αₛ, hαₛ⟩ :=
    HodgeAtoms.veryAmple_basisCompleteLinearSeries L r hRank hL s
  let T : Scheme := Spec (.of K)
  let F : T.Modules := (QuasicoherentSheaf.free T (Fin (r + 1))).obj
  letI : F.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin (r + 1))).property
  let b_F : Module.Basis (Fin (r + 1)) Γ(T, ⊤) Γ(F, ⊤) :=
    TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (r + 1)) (Opposite.op ⊤)
  let γ := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  let a_F : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≅ F.projectiveBundle :=
    polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin (r + 1)) γ ≪≫
      HodgeAtoms.affineBundleBasisComparison T F (Fin (r + 1)) b_F
  let jF : X ⟶ F.projectiveBundle := jₛ ≫ a_F.hom
  have hjF_closed : IsClosedImmersion jF := by
    haveI : IsClosedImmersion jₛ := hjₛ
    show IsClosedImmersion (jₛ ≫ a_F.hom)
    infer_instance
  have htopGen : ∀ (R : Type) [CommRing R],
      (affineOpens_isAffineOpen
        (⟨⊤, isAffineOpen_top (Spec (.of R))⟩ : (Spec (.of R)).affineOpens)).isoSpec.inv ≫
        (⊤ : (Spec (.of R)).Opens).ι =
      Spec.map (Scheme.ΓSpecIso (.of R)).inv := by
    intro R _
    exact IsAffineOpen.fromSpec_top.trans (Scheme.isoSpec_Spec_inv _)
  have htop : (affineOpens_isAffineOpen (⟨⊤, isAffineOpen_top T⟩ : T.affineOpens)).isoSpec.inv ≫
        (⊤ : T.Opens).ι =
      Spec.map (CommRingCat.ofHom γ.symm.toRingHom) := by
    rw [htopGen K]
    congr 1
  have hpolyGen : ∀ (R S : Type) [CommRing R] [CommRing S] (ι : Type) (e : R ≃+* S),
      (polynomialCoefficientsProjComparison R S ι e).hom ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι R) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule ι S) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom) := by
    intro R S _ _ ι e
    have hf_surj : Function.Surjective (MvPolynomial.mapEquiv ι e).toRingHom :=
      (MvPolynomial.mapEquiv ι e).toEquiv.surjective
    let f : MvPolynomial.homogeneousSubmodule ι R →+*ᵍ
        MvPolynomial.homogeneousSubmodule ι S :=
      ⟨(MvPolynomial.mapEquiv ι e).toRingHom,
        fun h => MvPolynomial.IsHomogeneous.map h e.toRingHom⟩
    have hf : HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι S) ≤
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule ι R)).map f :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective f hf_surj
    have hconst : MvPolynomial.constantCoeff.comp (f.toRingHom.comp MvPolynomial.C) =
        e.toRingHom := by
      ext x
      show MvPolynomial.constantCoeff
        ((MvPolynomial.mapEquiv ι e).toRingHom (MvPolynomial.C x)) = e x
      simp [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    have hmap := Proj.map_toSpecCoeff_polynomial f hf
    rw [hconst] at hmap
    rw [polynomialCoefficientsProjComparison_hom_eq]
    exact hmap
  have hpoly : (polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin (r + 1)) γ).hom ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) Γ(T, ⊤)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≫
        Spec.map (CommRingCat.ofHom γ.toRingHom) :=
    hpolyGen Γ(T, ⊤) K (Fin (r + 1)) γ
  have htoSpec : ProjectiveSpace.toSpec r K =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) := by
    rw [Proj.toSpecCoeff_def]
    rfl
  have hjF : jF ≫ F.projectiveBundleπ = X ↘ Spec (.of K) := by
    have haff := HodgeAtoms.affineBundleBasisComparison_hom_comp_projectiveBundleπ F
      (Fin (r + 1)) b_F
    have hpoly2 : ∀ {Z : Scheme} (h : Spec Γ(T, ⊤) ⟶ Z),
        (polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin (r + 1)) γ).hom ≫
          (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) Γ(T, ⊤)) ≫ h) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ≫
          (Spec.map (CommRingCat.ofHom γ.toRingHom) ≫ h) := by
      intro Z h
      rw [← Category.assoc, hpoly, Category.assoc]
    have hγγ : Spec.map (CommRingCat.ofHom γ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom γ.symm.toRingHom) = 𝟙 T := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcc : γ.toRingHom.comp γ.symm.toRingHom = RingHom.id _ := by
        ext x
        simp
      rw [hcc]
      simp only [CommRingCat.ofHom_id, Spec.map_id]
      rfl
    have h1 : a_F.hom ≫ F.projectiveBundleπ =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) := by
      show ((polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin (r + 1)) γ) ≪≫
        HodgeAtoms.affineBundleBasisComparison T F (Fin (r + 1)) b_F).hom ≫
          F.projectiveBundleπ = _
      rw [Iso.trans_hom, Category.assoc, haff]
      simp only [Category.assoc]
      rw [hpoly2, htop, hγγ, Category.comp_id]
    calc jF ≫ F.projectiveBundleπ = jₛ ≫ Proj.toSpecCoeff
          (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) := by
            show (jₛ ≫ a_F.hom) ≫ F.projectiveBundleπ = _
            rw [Category.assoc, h1]
      _ = X ↘ Spec (.of K) := by
        rw [← htoSpec]
        exact hjₛbase
  exact ⟨⟨F, inferInstance, inferInstance, jF, hjF_closed, hjF⟩⟩

/-- An invertible sheaf on a locally Noetherian scheme is coherent as an Oka sheaf of
modules. -/
theorem isCoherent_invertibleSheaf_obj
    {X : Scheme.{u}} [IsLocallyNoetherian X] (L : InvertibleSheaf X) :
    SheafOfModules.IsCoherent L.obj := by
  haveI : Stacks.Ample.IsInvertibleModule X L.obj :=
    HodgeAtoms.invertibleSheaf_isInvertibleModule L
  haveI hrank : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank L.obj 1 :=
    Stacks.InvertibleRankOneScheme.isFiniteLocallyFreeOfRank_one_of_isInvertibleModule X L.obj
  haveI hstacks : Stacks.Root.SheafOfModules.IsCoherent L.obj :=
    Stacks.AlgebraicGeometry.isCoherent_of_isFiniteLocallyFreeOfRank L.obj 1
  exact ⟨hstacks.isFiniteType,
    fun X I _ φ => hstacks.kernel_isFiniteType X I inferInstance φ⟩

/-- The structure sheaf of the geometric fibre of a genus-zero prestable family has Euler
characteristic one. -/
theorem eulerCharBelow_trivial_of_fibre_genusZero
    {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}} (π : X ⟶ S)
    [PrestableFamily π] (hgenus : Stack.GenusZero π) (s : Spec (.of K) ⟶ S) :
    letI : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
    Scheme.Modules.eulerCharBelow K (pullback π s)
      (InvertibleSheaf.trivial (pullback π s)).obj 2 = 1 := by
  let D : Scheme.{0} := pullback π s
  letI : D.Over (Spec (.of K)) := ⟨pullback.snd π s⟩
  haveI : IsProper (D ↘ Spec (.of K)) := by
    change IsProper (pullback.snd π s)
    infer_instance
  change Scheme.Modules.eulerCharBelow K D (InvertibleSheaf.trivial D).obj 2 = 1
  have hpa := (HodgeAtoms.Stack.genusZero_iff_fiber_arithmeticGenus_zero π).mp hgenus K s
  dsimp only at hpa
  let hdim : topologicalKrullDim D ≤ 1 :=
    ((TauCeti.AlgebraicGeometry.familyOfCurves_iff_of_field (pullback.snd π s)).mp
      inferInstance).2
  have h1 : HodgeAtoms.arithmeticGenus K D hdim = 1 -
      Scheme.Modules.eulerCharBelow K D
        (SheafOfModules.unit D.ringCatSheaf) 2 :=
    HodgeAtoms.arithmeticGenus_eq_one_sub K D hdim
  have h2 : Scheme.Modules.eulerCharBelow K D
      (SheafOfModules.unit D.ringCatSheaf) 2 = 1 := by
    have hpa' : HodgeAtoms.arithmeticGenus K D hdim = 0 := by
      change HodgeAtoms.arithmeticGenus K (pullback π s) hdim = 0
      exact hpa
    omega
  have h3 : Scheme.Modules.eulerCharBelow K D (InvertibleSheaf.trivial D).obj 2 = 1 := by
    rw [Scheme.Modules.eulerCharBelow_congr K
      ((eqToIso (InvertibleSheaf.trivial_obj D)).trans
        (TauCeti.SheafOfModules.freePUnitIsoUnit D.ringCatSheaf)) 2]
    exact h2
  exact h3

/-- Euler degree of tensor powers on a pointed prestable curve over a field. -/
theorem eulerDegree_tensorPow
    {K : Type} [Field K] {n : ℕ} (P : PointedPrestableFamily (Spec (.of K)) n)
    (L : InvertibleSheaf P.total) (m : ℕ) :
    InvertibleSheaf.eulerDegree K (TauCeti.tensorPow L m) =
      (m : ℤ) * InvertibleSheaf.eulerDegree K L := by
  induction m with
  | zero =>
      rw [TauCeti.tensorPow]
      have e : (𝟙_ (InvertibleSheaf P.total)).obj ≅
          (InvertibleSheaf.trivial P.total).obj :=
        (ObjectProperty.ι _).mapIso (InvertibleSheaf.trivialIsoTensorUnit P.total).symm
      rw [InvertibleSheaf.eulerDegree_congr K e,
        InvertibleSheaf.eulerDegree_trivial]
      simp
  | succ m ih =>
      rw [TauCeti.tensorPow]
      have e : (MonoidalCategoryStruct.tensorObj L (TauCeti.tensorPow L m)).obj ≅
          (InvertibleSheaf.tensorProduct L (TauCeti.tensorPow L m)).obj :=
        (ObjectProperty.ι _).mapIso
          (InvertibleSheaf.tensorProductIsoTensor L (TauCeti.tensorPow L m)).symm
      rw [InvertibleSheaf.eulerDegree_congr K e,
        HodgeAtoms.stableMapPolarization_eulerDegree_tensorAdd K n P L (TauCeti.tensorPow L m),
        ih]
      push_cast
      ring

/-- Vanishing of coherent cohomology above degree one on a proper curve over a field,
transported from Stacks cohomology over the field. -/
theorem subsingleton_cohomology_of_topologicalKrullDim_le_one
    {K : Type} [Field K] {X : Scheme.{0}} [X.Over (Spec (.of K))]
    [IsProper (X ↘ Spec (.of K))] (hdim : topologicalKrullDim X ≤ 1)
    (F : X.Modules) {i : ℕ} (hi : 2 ≤ i) :
    Subsingleton (Scheme.Modules.Cohomology F i) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hzero : CategoryTheory.Limits.IsZero
      (Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F (n + 1)) :=
    Stacks.AlgebraicGeometry.isZero_cohomologyOverField_two_le K (X ↘ Spec (.of K)) hdim F
      (n + 1) hi
  haveI : Subsingleton
      (Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F (n + 1)) :=
    ModuleCat.subsingleton_of_isZero hzero
  let eH : (Stacks.Hgroup X.ringCatSheaf ⊤ (n + 1) F : Type) ≃+
      Scheme.Modules.Cohomology F (n + 1) :=
    (((Stacks.AlgebraicGeometry.hgroupNatIso (X := X) ⊤ n).app F).addCommGroupIsoToAddEquiv).trans
      ((Scheme.Modules.cohomologyOnTopIso F (n + 1)).addCommGroupIsoToAddEquiv)
  let e : (Stacks.AlgebraicGeometry.cohomologyOverField K (X ↘ Spec (.of K)) F (n + 1)) ≃+
      Scheme.Modules.Cohomology F (n + 1) :=
    (Stacks.AlgebraicGeometry.CohomologyScalars.toHgroup K (X ↘ Spec (.of K)) F (n + 1)).trans eH
  exact ⟨fun a b => by
    have hab : e.symm a = e.symm b := Subsingleton.elim _ _
    calc a = e (e.symm a) := (e.apply_symm_apply a).symm
      _ = e (e.symm b) := by rw [hab]
      _ = b := e.apply_symm_apply b⟩

/-- On every geometric fibre of a stable map of genus zero and degree `d`, the structure
sheaf has the graph polynomial as bihomogeneous Hilbert polynomial for the polarization and
the pullback of the hyperplane class, for any polarization system. -/
theorem exists_fibre_hilbertPolynomial_pol
    {Y : Over Base} {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
      IsVeryAmple K (pullback Y.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj H)}
    {n d : ℕ} {hd : 3 ≤ 3 * d + n}
    (pol : StableMapPolarizationData Y H hH n d hd)
    {S : Over Base} (v : MarkedMapObject Y.hom S.hom n)
    (hStable : PrestableMap.IsStableMap v.of.obj)
    (hDeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let C_s := pullback v.of.obj.curve.toBase s
      let p_C : C_s ⟶ v.of.obj.curve.total := pullback.fst v.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) := ⟨pullback.snd v.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ (v.of.obj.map ≫ pullback.fst _ _))).obj H) = (d : ℤ))
    (K : Type) [Field K] [IsAlgClosed K] (y : Spec (.of K) ⟶ S.left) :
    letI : (pullback v.of.obj.curve.toBase y).Over (Spec (.of K)) :=
      ⟨pullback.snd v.of.obj.curve.toBase y⟩
    ∃ _ : IsGrothendieckProjective (pullback v.of.obj.curve.toBase y ↘ Spec (.of K)),
      HasBihomogeneousHilbertPolynomial K (pullback v.of.obj.curve.toBase y)
        (InvertibleSheaf.trivial _).obj
        ((InvertibleSheaf.pullback (pullback.fst v.of.obj.curve.toBase y)).obj (pol.sheaf S v))
        ((InvertibleSheaf.pullback
          (pullback.fst v.of.obj.curve.toBase y ≫
            v.of.obj.map ≫ pullback.fst Y.hom S.hom)).obj H)
        (graphPolynomial (3 * d + n - 2) d) := by
  classical
  letI : (pullback v.of.obj.curve.toBase y).Over (Spec (.of K)) :=
    ⟨pullback.snd v.of.obj.curve.toBase y⟩
  let P : PointedPrestableFamily (Spec (.of K)) n := (v.of.obj.pullback y).curve
  letI : P.total.Over (Spec (.of K)) := ⟨P.toBase⟩
  have hgenus : Stack.GenusZero P.toBase :=
    v.of.property.of_isPullback (IsPullback.of_hasPullback v.of.obj.curve.toBase y)
  let A : InvertibleSheaf P.total :=
    (InvertibleSheaf.pullback (pullback.fst v.of.obj.curve.toBase y)).obj (pol.sheaf S v)
  let Hs : InvertibleSheaf P.total :=
    (InvertibleSheaf.pullback
      (pullback.fst v.of.obj.curve.toBase y ≫
        v.of.obj.map ≫ pullback.fst Y.hom S.hom)).obj H
  let O : InvertibleSheaf P.total := InvertibleSheaf.trivial P.total
  let e : ℕ := 3 * d + n - 2
  have hVA : IsVeryAmple K P.total A :=
    (pol.fiber_veryAmple_and_degree S v hStable hDeg K y).2.1
  have hdegA : InvertibleSheaf.eulerDegree K A = ((3 * d + n - 2 : ℕ) : ℤ) :=
    (pol.fiber_veryAmple_and_degree S v hStable hDeg K y).2.2
  have hdegH : InvertibleSheaf.eulerDegree K Hs = (d : ℤ) := by
    have h := hDeg K y
    dsimp only at h
    exact h
  haveI : PrestableFamily P.toBase := P.prestableFamily
  haveI : IsLocallyNoetherian P.total :=
    LocallyOfFiniteType.isLocallyNoetherian P.toBase
  haveI : IsProper (P.total ↘ Spec (.of K)) := by
    change IsProper P.toBase
    exact P.prestableFamily.toIsProper
  have hproj : IsGrothendieckProjective (P.total ↘ Spec (.of K)) :=
    isGrothendieckProjective_of_isVeryAmple A hVA
  have hOcoh : SheafOfModules.IsCoherent O.obj := isCoherent_invertibleSheaf_obj O
  have hOchi : Scheme.Modules.eulerCharBelow K P.total O.obj 2 = 1 :=
    eulerCharBelow_trivial_of_fibre_genusZero v.of.obj.curve.toBase v.of.property y
  refine ⟨hproj, hOcoh, 0, fun m1 m2 _ _ => ?_⟩
  let A' := TauCeti.tensorPow A m1
  let B' := TauCeti.tensorPow Hs m2
  let L : InvertibleSheaf P.total := InvertibleSheaf.tensorProduct A' B'
  let eA : TauCeti.SheafOfModules.tensorProduct P.total.sheaf O.obj A'.obj ≅ A'.obj :=
    eqToIso (InvertibleSheaf.tensorProduct_obj O A').symm ≪≫
      InvertibleSheaf.tensorTrivialLeftIsoSheaf A'
  let iso : bihomogeneousTwist P.total O.obj A Hs m1 m2 ≅ L.obj :=
    TauCeti.SheafOfModules.tensorProductCongrLeft P.total.sheaf eA ≪≫
      eqToIso (InvertibleSheaf.tensorProduct_obj A' B').symm
  have hfinL : ∀ i : ℕ, FiniteDimensional K (Scheme.Modules.Cohomology L.obj i) := by
    intro i
    exact HodgeAtoms.finiteDimensional_cohomology_of_isProper K P.total L.obj i
  have hvanL : ∀ i : ℕ, 2 ≤ i → Subsingleton (Scheme.Modules.Cohomology L.obj i) := by
    intro i hi
    have hdim : topologicalKrullDim P.total ≤ 1 := by
      have h := TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE
        (d := 1) P.toBase
      rw [Stacks.AlgebraicGeometry.topologicalKrullDim_spec_field] at h
      simpa using h
    exact subsingleton_cohomology_of_topologicalKrullDim_le_one (K := K) hdim L.obj hi
  have hdegL : InvertibleSheaf.eulerDegree K L =
      (m1 : ℤ) * (e : ℤ) + (m2 : ℤ) * (d : ℤ) := by
    have h1 := HodgeAtoms.stableMapPolarization_eulerDegree_tensorAdd K n P A' B'
    have hA' : InvertibleSheaf.eulerDegree K A' = (m1 : ℤ) * (e : ℤ) := by
      change InvertibleSheaf.eulerDegree K (TauCeti.tensorPow A m1) = _
      rw [eulerDegree_tensorPow P A m1, hdegA]
    have hB' : InvertibleSheaf.eulerDegree K B' = (m2 : ℤ) * (d : ℤ) := by
      change InvertibleSheaf.eulerDegree K (TauCeti.tensorPow Hs m2) = _
      rw [eulerDegree_tensorPow P Hs m2, hdegH]
    change InvertibleSheaf.eulerDegree K (InvertibleSheaf.tensorProduct A' B') = _
    calc InvertibleSheaf.eulerDegree K (InvertibleSheaf.tensorProduct A' B')
        = InvertibleSheaf.eulerDegree K A' + InvertibleSheaf.eulerDegree K B' := h1
      _ = (m1 : ℤ) * (e : ℤ) + (m2 : ℤ) * (d : ℤ) := by rw [hA', hB']
  have hchiL : Scheme.Modules.eulerCharBelow K P.total L.obj 2 =
      (m1 : ℤ) * (e : ℤ) + (m2 : ℤ) * (d : ℤ) + 1 := by
    have hdef := InvertibleSheaf.eulerDegree_def K L
    have hOtriv : Scheme.Modules.eulerCharBelow K P.total
        (InvertibleSheaf.trivial P.total).obj 2 = 1 := hOchi
    omega
  refine ⟨2, ?_, ?_, ?_⟩
  · intro i
    exact (Scheme.Modules.finiteDimensional_cohomology_congr K iso i).mpr (hfinL i)
  · intro i hi
    haveI : Subsingleton (Scheme.Modules.Cohomology L.obj i) := hvanL i hi
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K iso i).injective.subsingleton
  · change (HodgeAtoms.HilbertGraph.graphPolynomial (3 * d + n - 2) d).eval
        ![(m1 : ℚ), (m2 : ℚ)] =
      ↑(Scheme.Modules.eulerCharBelow K P.total
        (bihomogeneousTwist P.total O.obj A Hs m1 m2) 2)
    rw [Scheme.Modules.eulerCharBelow_congr K iso 2, hchiL,
      HodgeAtoms.HilbertGraph.graphPolynomial_eval]
    push_cast
    ring

end HodgeAtoms.HilbertGraph
