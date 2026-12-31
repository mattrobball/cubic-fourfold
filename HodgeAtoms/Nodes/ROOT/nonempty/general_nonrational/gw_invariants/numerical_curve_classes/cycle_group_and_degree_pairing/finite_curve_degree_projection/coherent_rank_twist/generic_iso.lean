module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.euler_additive
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.coherent_rank_twist.generic_iso.oka_helpers
public import TauCeti.AlgebraicGeometry.Modules.SchemeTheoreticSupport
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import Oka.AnalyticSpace.PullbackModulesStalk
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.affine_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.Data.Int.Range
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
public import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.GradedAlgebra.FiniteType
public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

variable (D : Scheme.{0}) [D.Over (Spec (.of ℂ))] [D.IsCurveOver ℂ]

/-- A coherent module on a curve whose generic stalk vanishes keeps its Euler characteristic
when twisted by a line bundle. -/
theorem eulerChar_twist_of_generic_stalk_subsingleton
    (T : D.Modules) (hT : SheafOfModules.IsCoherent T)
    (hη : Subsingleton (T.presheaf.stalk (genericPoint D)))
    (M : InvertibleSheaf D) :
    Scheme.Modules.eulerCharBelow ℂ D (T ⊗ M.obj) 2 = Scheme.Modules.eulerCharBelow ℂ D T 2 := by
  have : SheafOfModules.IsCoherent T := hT
  have : T.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent T
  have : T.IsFiniteType := _root_.SheafOfModules.IsCoherent.isFiniteType T
  have : AlgebraicGeometry.IsNoetherian D := Scheme.IsCurveOver.isNoetherian ℂ D
  have hdim : topologicalKrullDim D ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ).le
  have hfin : {x : D | Nontrivial (T.presheaf.stalk x)}.Finite :=
    Scheme.Modules.finite_setOf_nontrivial_stalk_of_subsingleton_stalk_genericPoint T
      (fun U => Scheme.Modules.finite_sections_of_isAffineOpen T U U.property) hdim hη
  rw [Scheme.Modules.eulerCharBelow_congr ℂ (β_ T M.obj) 2]
  have h := Scheme.Modules.eulerCharBelow_tensor_of_finite_support ℂ
    ((InvertibleSheaf.toFixedRankOne D).obj M) T hfin 2
  simpa using h

/-- The structure map of a curve has fibres of dimension at most one. -/
theorem relativeDimensionLE_one_of_isCurveOver : RelativeDimensionLE 1 (D ↘ Spec (.of ℂ)) := by
  have hdim : topologicalKrullDim D ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ).le
  exact (relativeDimensionLE_iff_topologicalKrullDim_preimage_le _).2 fun y =>
    (Topology.IsInducing.subtypeVal.topologicalKrullDim_le).trans (by simpa using hdim)

/-- On a curve, the twist of a coherent module by a line bundle is coherent. -/
theorem isCoherent_tensor_invertible {G : D.Modules} (hG : SheafOfModules.IsCoherent G) (M : InvertibleSheaf D) :
    (SheafOfModules.IsCoherent (G ⊗ M.obj)) := by
  have : AlgebraicGeometry.IsNoetherian D := Scheme.IsCurveOver.isNoetherian ℂ D
  have : SheafOfModules.IsCoherent G := hG
  have : G.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent G
  have : G.IsFiniteType := _root_.SheafOfModules.IsCoherent.isFiniteType G
  have : (G ⊗ M.obj).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj D G M.obj
  have : (G ⊗ M.obj).IsFiniteType :=
    AlgebraicGeometry.Scheme.Modules.isFiniteType_tensorObj G M.obj
  exact (locally_noetherian_qc_module_iff_coherent _).2 ⟨inferInstance, inferInstance⟩

omit [D.Over (Spec (.of ℂ))] [D.IsCurveOver ℂ] in
/-- Twisting by a line bundle preserves short exact sequences. -/
theorem shortExact_tensor_invertible {S : ShortComplex D.Modules} (hS : S.ShortExact)
    (M : InvertibleSheaf D) : (S.map (tensorRight M.obj)).ShortExact := by
  have : (tensorRight M.obj).IsEquivalence := by
    rw [← InvertibleSheaf.tensorRightDualEquivalence_inverse M]
    infer_instance
  exact hS.map_of_exact _

/-- A map from a vector bundle of rank `r` that is an isomorphism at the generic point computes
the change of Euler characteristic under a line bundle twist. -/
theorem eulerChar_twist_of_generic_iso
    {F : D.Modules} (hF : SheafOfModules.IsCoherent F) (M : InvertibleSheaf D) {r : ℕ}
    (E : FixedRank D r) (φ : E.obj.obj ⟶ F)
    (hK : Subsingleton ((kernel φ).presheaf.stalk (genericPoint D)))
    (hC : Subsingleton ((cokernel φ).presheaf.stalk (genericPoint D))) :
    Scheme.Modules.eulerCharBelow ℂ D (F ⊗ M.obj) 2 - Scheme.Modules.eulerCharBelow ℂ D F 2 =
      r * M.eulerDegree ℂ := by
  have : AlgebraicGeometry.IsNoetherian D := Scheme.IsCurveOver.isNoetherian ℂ D
  have hdim : topologicalKrullDim D ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ).le
  have := relativeDimensionLE_one_of_isCurveOver D
  have hEc : SheafOfModules.IsCoherent E.obj.obj :=
    (locally_noetherian_qc_module_iff_coherent _).2 ⟨inferInstance, inferInstance⟩
  have hOc : SheafOfModules.IsCoherent (InvertibleSheaf.trivial D).obj :=
    (locally_noetherian_qc_module_iff_coherent _).2 ⟨inferInstance, inferInstance⟩
  -- additivity of the Euler characteristic, read off from `euler_additive`
  have eulerAdd : ∀ {S : ShortComplex D.Modules}, S.ShortExact →
      SheafOfModules.IsCoherent S.X₁ → SheafOfModules.IsCoherent S.X₂ →
      SheafOfModules.IsCoherent S.X₃ →
      Scheme.Modules.eulerCharBelow ℂ D S.X₂ 2 =
        Scheme.Modules.eulerCharBelow ℂ D S.X₁ 2 + Scheme.Modules.eulerCharBelow ℂ D S.X₃ 2 := by
    intro S hS h₁ h₂ h₃
    have h := (euler_additive D hdim).2 S hS h₁ h₂ h₃
    simp only [Scheme.Modules.eulerCharBelow_two]
    linarith
  have hfd := fun (G : D.Modules) (hG : SheafOfModules.IsCoherent G) (j : ℕ) =>
    ((euler_additive D hdim).1 G hG).1 j
  have := hfd _ hEc 0
  have := hfd _ hEc 1
  have := hfd _ hOc 0
  have := hfd _ hOc 1
  have : SheafOfModules.IsCoherent F := hF
  have : SheafOfModules.IsCoherent E.obj.obj := hEc
  have : E.obj.obj.IsFiniteType := _root_.SheafOfModules.IsCoherent.isFiniteType _
  have hKc : SheafOfModules.IsCoherent (kernel φ) := GenericIsoOkaHelpers.isCoherent_kernel φ
  have : SheafOfModules.IsCoherent (kernel φ) := hKc
  have : (kernel φ).IsFiniteType := hKc.isFiniteType
  have hCc : SheafOfModules.IsCoherent (cokernel φ) := GenericIsoOkaHelpers.isCoherent_cokernel φ
  have : SheafOfModules.IsCoherent (cokernel φ) := hCc
  have hQc : SheafOfModules.IsCoherent (cokernel (kernel.ι φ)) :=
    @GenericIsoOkaHelpers.isCoherent_cokernel _ _ _ _ (kernel.ι φ) hKc hEc
  have hIc : SheafOfModules.IsCoherent (kernel (cokernel.π φ)) :=
    @GenericIsoOkaHelpers.isCoherent_kernel _ _ _ _ (cokernel.π φ) hF hCc
  -- the two short exact sequences through the image of `φ`
  have hS₁ : (ShortComplex.mk (kernel.ι φ) (cokernel.π (kernel.ι φ))
      (cokernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_cokernel _ }
  have hS₂ : (ShortComplex.mk (kernel.ι (cokernel.π φ)) (cokernel.π φ)
      (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_kernel _ }
  have e : cokernel (kernel.ι φ) ≅ kernel (cokernel.π φ) := Abelian.coimageIsoImage φ
  have a₁ := eulerAdd hS₁ hKc hEc hQc
  have a₂ := eulerAdd hS₂ hIc hF hCc
  have b₁ := eulerAdd (shortExact_tensor_invertible D hS₁ M)
    (isCoherent_tensor_invertible D hKc M) (isCoherent_tensor_invertible D hEc M)
    (isCoherent_tensor_invertible D hQc M)
  have b₂ := eulerAdd (shortExact_tensor_invertible D hS₂ M)
    (isCoherent_tensor_invertible D hIc M) (isCoherent_tensor_invertible D hF M)
    (isCoherent_tensor_invertible D hCc M)
  have c₁ := eulerChar_twist_of_generic_stalk_subsingleton D _ hKc hK M
  have c₂ := eulerChar_twist_of_generic_stalk_subsingleton D _ hCc hC M
  have d₁ := Scheme.Modules.eulerCharBelow_congr ℂ e 2
  have d₂ := Scheme.Modules.eulerCharBelow_congr ℂ (whiskerRightIso e M.obj) 2
  have hE := FixedRank.vectorBundleDegree_twist ℂ E M
  rw [FixedRank.vectorBundleDegree_def, FixedRank.vectorBundleDegree_def,
    FixedRank.twist_obj_obj] at hE
  have a₁' : Scheme.Modules.eulerCharBelow ℂ D E.obj.obj 2 =
      Scheme.Modules.eulerCharBelow ℂ D (kernel φ) 2 +
        Scheme.Modules.eulerCharBelow ℂ D (cokernel (kernel.ι φ)) 2 := a₁
  have a₂' : Scheme.Modules.eulerCharBelow ℂ D F 2 =
      Scheme.Modules.eulerCharBelow ℂ D (kernel (cokernel.π φ)) 2 +
        Scheme.Modules.eulerCharBelow ℂ D (cokernel φ) 2 := a₂
  have b₁' : Scheme.Modules.eulerCharBelow ℂ D (E.obj.obj ⊗ M.obj) 2 =
      Scheme.Modules.eulerCharBelow ℂ D (kernel φ ⊗ M.obj) 2 +
        Scheme.Modules.eulerCharBelow ℂ D (cokernel (kernel.ι φ) ⊗ M.obj) 2 := b₁
  have b₂' : Scheme.Modules.eulerCharBelow ℂ D (F ⊗ M.obj) 2 =
      Scheme.Modules.eulerCharBelow ℂ D (kernel (cokernel.π φ) ⊗ M.obj) 2 +
        Scheme.Modules.eulerCharBelow ℂ D (cokernel φ ⊗ M.obj) 2 := b₂
  have c₁' : Scheme.Modules.eulerCharBelow ℂ D (kernel φ ⊗ M.obj) 2 =
      Scheme.Modules.eulerCharBelow ℂ D (kernel φ) 2 := c₁
  have c₂' : Scheme.Modules.eulerCharBelow ℂ D (cokernel φ ⊗ M.obj) 2 =
      Scheme.Modules.eulerCharBelow ℂ D (cokernel φ) 2 := c₂
  linear_combination b₂' - a₂' + c₂' - d₂ + d₁ - b₁' + a₁' - c₁' + hE

/-- It is enough to have a generic isomorphism from a vector bundle onto a twist `F ⊗ P`. -/
theorem eulerChar_twist_of_twisted_generic_iso
    {F : D.Modules} (hF : SheafOfModules.IsCoherent F) (M P : InvertibleSheaf D) {r : ℕ}
    (E : FixedRank D r) (φ : E.obj.obj ⟶ F ⊗ P.obj)
    (hK : Subsingleton ((kernel φ).presheaf.stalk (genericPoint D)))
    (hC : Subsingleton ((cokernel φ).presheaf.stalk (genericPoint D))) :
    Scheme.Modules.eulerCharBelow ℂ D (F ⊗ M.obj) 2 - Scheme.Modules.eulerCharBelow ℂ D F 2 =
      r * M.eulerDegree ℂ := by
  have := relativeDimensionLE_one_of_isCurveOver D
  let Q := InvertibleSheaf.dual P
  have hF' := isCoherent_tensor_invertible D hF P
  have h₁ := eulerChar_twist_of_generic_iso D hF' (Q ⊗ M) E φ hK hC
  have h₂ := eulerChar_twist_of_generic_iso D hF' Q E φ hK hC
  let e₁ : (F ⊗ P.obj) ⊗ Q.obj ≅ F :=
    α_ _ _ _ ≪≫ whiskerLeftIso F (InvertibleSheaf.evaluationDualIso P) ≪≫ ρ_ F
  let e₂ : (F ⊗ P.obj) ⊗ (Q.obj ⊗ M.obj) ≅ F ⊗ M.obj :=
    (α_ _ Q.obj M.obj).symm ≪≫ whiskerRightIso e₁ M.obj
  have c₁ := Scheme.Modules.eulerCharBelow_congr ℂ e₁ 2
  have c₂ := Scheme.Modules.eulerCharBelow_congr ℂ e₂ 2
  have hdim : topologicalKrullDim D ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ).le
  have : AlgebraicGeometry.IsNoetherian D := Scheme.IsCurveOver.isNoetherian ℂ D
  have hOc : SheafOfModules.IsCoherent (InvertibleSheaf.trivial D).obj :=
    (locally_noetherian_qc_module_iff_coherent _).2 ⟨inferInstance, inferInstance⟩
  have : FiniteDimensional ℂ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial D).obj 0) :=
    ((euler_additive D hdim).1 _ hOc).1 0
  have : FiniteDimensional ℂ (Scheme.Modules.Cohomology (InvertibleSheaf.trivial D).obj 1) :=
    ((euler_additive D hdim).1 _ hOc).1 1
  have hdeg : (Q ⊗ M).eulerDegree ℂ = Q.eulerDegree ℂ + M.eulerDegree ℂ := by
    rw [← LineBundleClass.eulerDegree_mk, LineBundleClass.mk_tensorObj,
      LineBundleClass.eulerDegree_mul_of_isIntegral, LineBundleClass.eulerDegree_mk,
      LineBundleClass.eulerDegree_mk]
  have h₁' : Scheme.Modules.eulerCharBelow ℂ D ((F ⊗ P.obj) ⊗ (Q.obj ⊗ M.obj)) 2 -
      Scheme.Modules.eulerCharBelow ℂ D (F ⊗ P.obj) 2 =
        r * (Q.eulerDegree ℂ + M.eulerDegree ℂ) := by
    rw [← hdeg]; exact h₁
  erw [c₂] at h₁'
  erw [c₁] at h₂
  have h₂' : Scheme.Modules.eulerCharBelow ℂ D F 2 -
      Scheme.Modules.eulerCharBelow ℂ D (F ⊗ P.obj) 2 = r * Q.eulerDegree ℂ := h₂
  linear_combination h₁' - h₂'

/-- Some twist of a coherent module on a curve by a line bundle is generated by finitely many
global sections. -/
theorem exists_twist_generatingSections {F : D.Modules} (hF : SheafOfModules.IsCoherent F) :
    ∃ (P : InvertibleSheaf D) (σ : (F ⊗ P.obj).GeneratingSections), σ.IsFiniteType := by
  have hdim : topologicalKrullDim D ≤ 1 := (Scheme.IsCurveOver.topologicalKrullDim_eq_one ℂ).le
  obtain ⟨N, i, hi, -⟩ := proper_curve_h_projective ℂ D (D ↘ Spec (.of ℂ)) hdim
  have : IsClosedImmersion i := hi
  have : SheafOfModules.IsCoherent F := hF
  have : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
  obtain ⟨n, hn⟩ := ample_twist_evaluation_epimorphism N D i F
    (_root_.SheafOfModules.IsCoherent.isFiniteType F)
  obtain ⟨G, hG⟩ := hn n le_rfl
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
  let O1 : (Proj 𝒜).Modules := Proj.twistingSheaf 𝒜 (1 : ℤ)
  let H1 : D.Modules := (Scheme.Modules.pullback i).obj O1
  have hX (j : Fin (N + 1)) : (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) ℂ) ∈ 𝒜 1 :=
    (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ j)
  have hcov : ⨆ j : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X j) = ⊤ :=
    (closedImmersion_proj_mvPolynomial_affine_charts N (Proj 𝒜) (𝟙 _)).2.2
  have hO : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜) O1 :=
    Proj.isInvertible_twistingSheaf_of_iSup_eq_top (fun j => MvPolynomial.X j) hX hcov 1
  have hH : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible D H1 :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_pullback i O1
  obtain ⟨e⟩ := nonempty_nFoldSheafTensorPower_iso_tensorPow D.sheaf H1 n
  let ε : TauCeti.SheafOfModules.tensorProduct D.sheaf F
      (TauCeti.SheafOfModules.nFoldSheafTensorPower D.sheaf H1 n).1 ≅
        F ⊗ TauCeti.tensorPow H1 n :=
    TauCeti.SheafOfModules.tensorProductCongrRight D.sheaf e ≪≫
      TauCeti.SheafOfModules.tensorProductIso D.sheaf F _ ≪≫
      (F.tensorUnderlyingIso _).symm
  exact ⟨⟨TauCeti.tensorPow H1 n, isInvertible_lineBundleTensorPow ⟨H1, hH⟩ n⟩, _,
    SheafOfModules.GeneratingSections.isFiniteType_equivOfIso ε G⟩

/-- A finite spanning family over a field contains a basis, indexed by a lift of `Fin r`. -/
theorem exists_basis_subfamily_of_span {K V ι : Type} [CommRing K] (hK : IsField K) [AddCommGroup V]
    [Module K V] [Finite ι] (v : ι → V) (hv : Submodule.span K (Set.range v) = ⊤) :
    ∃ (r : ℕ) (J : ULift.{0} (Fin r) → ι), LinearIndependent K (v ∘ J) ∧
      Submodule.span K (Set.range (v ∘ J)) = ⊤ := by
  let := hK.toField
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' K v
  have : Finite κ := Finite.of_injective a ha
  let e : ULift.{0} (Fin (Nat.card κ)) ≃ κ := Equiv.ulift.trans (Finite.equivFin κ).symm
  refine ⟨Nat.card κ, a ∘ e, ?_, ?_⟩
  · exact hli.comp e e.injective
  · have hr : Set.range (v ∘ (a ∘ e)) = Set.range (v ∘ a) := by
      simpa [Function.comp_assoc] using e.surjective.range_comp (v ∘ a)
    rw [hr, hs, hv]

open LocallyRingedSpace Opposite in
/-- If the local ring at `y` is a field, a finite free sheaf maps to `M` by a map that is an
isomorphism on the stalk at `y`, its rank being the dimension of that stalk. -/
theorem exists_free_stalk_iso {Y : LocallyRingedSpace.{0}} (y : Y)
    (hK : IsField (Y.presheaf.stalk y)) {M : SheafOfModules Y.ringSheaf} {I : Type} [Finite I]
    (π : SheafOfModules.free I ⟶ M) [Epi π] :
    ∃ (r : ℕ) (φ : SheafOfModules.free (R := Y.ringSheaf) (ULift.{0} (Fin r)) ⟶ M),
      Subsingleton ((Y.stalkFunctor y).obj (kernel φ)) ∧
      Subsingleton ((Y.stalkFunctor y).obj (cokernel φ)) ∧
      r = Module.finrank (Y.presheaf.stalk y) ((Y.stalkFunctor y).obj M) := by
  exact GenericIsoOkaHelpers.exists_free_stalk_iso_aux y hK π
    (fun v hv => exists_basis_subfamily_of_span hK v hv)

/-- A module with finitely many generating global sections receives a map from a free
module of rank its generic rank that is an isomorphism at the generic point. -/
theorem exists_free_generic_iso {G : D.Modules} (σ : G.GeneratingSections)
    [σ.IsFiniteType] :
    ∃ (r : ℕ) (φ : (FixedRank.free D r).obj.obj ⟶ G),
      Subsingleton ((kernel φ).presheaf.stalk (genericPoint D)) ∧
      Subsingleton ((cokernel φ).presheaf.stalk (genericPoint D)) ∧
      r = Module.finrank (D.presheaf.stalk (genericPoint D))
        (G.presheaf.stalk (genericPoint D)) := by
  have hK : IsField (D.presheaf.stalk (genericPoint D)) := Field.toIsField D.functionField
  have : Finite σ.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  obtain ⟨r, φ, hk, hc, hr⟩ := @exists_free_stalk_iso D.toLocallyRingedSpace
    (genericPoint D) hK G σ.I _ σ.π σ.epi
  let Fr : D.Modules := SheafOfModules.free (R := D.ringCatSheaf) (ULift.{0} (Fin r))
  have hFr : (FixedRank.free D r).obj.obj = Fr := by
    rw [FixedRank.free_obj, FiniteLocallyFreeSheaf.free_obj]
  let ψ : Fr ⟶ G := φ
  have hk' : Subsingleton ((kernel ψ).presheaf.stalk (genericPoint D)) := hk
  have hc' : Subsingleton ((cokernel ψ).presheaf.stalk (genericPoint D)) := hc
  have key : ∀ A : D.Modules, A = Fr → ∃ φ' : A ⟶ G,
      Subsingleton ((kernel φ').presheaf.stalk (genericPoint D)) ∧
      Subsingleton ((cokernel φ').presheaf.stalk (genericPoint D)) := by
    rintro A rfl
    exact ⟨ψ, hk', hc'⟩
  obtain ⟨φ', hk'', hc''⟩ := key _ hFr
  exact ⟨r, φ', hk'', hc'', hr⟩

/-- The map on stalks induced by a morphism of modules on a scheme, linear over the local ring. -/
noncomputable def stalkLinearMap {D : Scheme.{0}} {A B : D.Modules} (φ : A ⟶ B) (x : D) :
    (A.presheaf.stalk x) →ₗ[D.presheaf.stalk x] (B.presheaf.stalk x) :=
  PresheafOfModules.stalkMapCommRing (S := D.presheaf) x
    (N := (A.val : PresheafOfModules (D.presheaf ⋙ forget₂ CommRingCat RingCat)))
    (N' := (B.val : PresheafOfModules (D.presheaf ⋙ forget₂ CommRingCat RingCat))) φ.val

/-- The stalk map sends the germ of a section to the germ of its image. -/
theorem stalkLinearMap_germ {D : Scheme.{0}} {A B : D.Modules} (φ : A ⟶ B) (x : D) (U : D.Opens)
    (hx : x ∈ U) (s : Γ(A, U)) :
    stalkLinearMap φ x (A.presheaf.germ U x hx s) = B.presheaf.germ U x hx (φ.app U s) :=
  PresheafOfModules.stalkMapCommRing_germ (S := D.presheaf) x
    (N := (A.val : PresheafOfModules (D.presheaf ⋙ forget₂ CommRingCat RingCat)))
    (N' := (B.val : PresheafOfModules (D.presheaf ⋙ forget₂ CommRingCat RingCat))) φ.val U hx s

/-- The stalk maps of an isomorphism and its inverse compose to the identity. -/
theorem stalkLinearMap_hom_inv {D : Scheme.{0}} {A B : D.Modules} (e : A ≅ B) (x : D)
    (t : A.presheaf.stalk x) : stalkLinearMap e.inv x (stalkLinearMap e.hom x t) = t := by
  obtain ⟨U, hx, s, rfl⟩ := A.presheaf.exists_germ_eq t
  have h₁ := stalkLinearMap_germ e.hom x U hx s
  have h₂ := stalkLinearMap_germ e.inv x U hx (e.hom.app U s)
  have h : e.inv.app U (e.hom.app U s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
      Scheme.Modules.Hom.id_app]
    rfl
  rw [h₁, h₂, h]

/-- Isomorphic modules have stalks of the same dimension over the local ring. -/
theorem finrank_stalk_congr {D : Scheme.{0}} {A B : D.Modules} (e : A ≅ B) (x : D) :
    Module.finrank (D.presheaf.stalk x) (A.presheaf.stalk x) =
      Module.finrank (D.presheaf.stalk x) (B.presheaf.stalk x) :=
  (LinearEquiv.ofLinearMap (stalkLinearMap e.hom x) (stalkLinearMap e.inv x)
    (LinearMap.ext (stalkLinearMap_hom_inv e.symm x))
    (LinearMap.ext (stalkLinearMap_hom_inv e x))).finrank_eq

/-- Twisting by a line bundle does not change the generic rank. -/
theorem finrank_stalk_tensor_invertible (F : D.Modules) (P : InvertibleSheaf D) :
    Module.finrank (D.presheaf.stalk (genericPoint D))
        ((F ⊗ P.obj).presheaf.stalk (genericPoint D)) =
      Module.finrank (D.presheaf.stalk (genericPoint D))
        (F.presheaf.stalk (genericPoint D)) := by
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible D P.obj := P.property
  obtain ⟨e⟩ := Scheme.Modules.nonempty_linearEquiv_stalk_of_isInvertible P.obj (genericPoint D)
  let S := TopCat.Presheaf.stalk D.sheaf.obj (genericPoint D)
  let e₁ : S ≃ₗ[S] ↑(TopCat.Presheaf.stalk P.obj.val.presheaf (genericPoint D)) := e
  let e₀ := TauCeti.SheafOfModules.tensorStalkEquiv D.sheaf F P.obj (genericPoint D)
  have h := (e₀ ≪≫ₗ TensorProduct.congr (LinearEquiv.refl S _) e₁.symm ≪≫ₗ
    TensorProduct.rid S _).finrank_eq
  exact (finrank_stalk_congr (SheafOfModules.tensorUnderlyingIso (R := D.sheaf) F P.obj ≪≫
    (TauCeti.SheafOfModules.tensorProductIso D.sheaf F P.obj).symm) _).trans h

/-- Some twist of a coherent module on a curve receives a map from a vector bundle that is an
isomorphism at the generic point, the rank of the bundle being the generic rank. -/
theorem exists_twist_generic_iso {F : D.Modules} (hF : SheafOfModules.IsCoherent F) :
    ∃ (P : InvertibleSheaf D) (r : ℕ) (E : FixedRank D r) (φ : E.obj.obj ⟶ F ⊗ P.obj),
      Subsingleton ((kernel φ).presheaf.stalk (genericPoint D)) ∧
      Subsingleton ((cokernel φ).presheaf.stalk (genericPoint D)) ∧
      r = Module.finrank (D.presheaf.stalk (genericPoint D))
        (F.presheaf.stalk (genericPoint D)) := by
  obtain ⟨Pn, σ, hσ⟩ := exists_twist_generatingSections D hF
  obtain ⟨r, φ, hK, hC, hr⟩ := exists_free_generic_iso D σ
  exact ⟨Pn, r, FixedRank.free D r, φ, hK, hC,
    hr.trans (finrank_stalk_tensor_invertible D F Pn)⟩

end HodgeAtoms
