module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.bihomogeneous_hilbert_polynomial
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_object_property
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_map
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.projective_bundle_projection_separated
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.finite_group_quotient.exists_finite_space_quotient.etale_slice_cover.section_closed_of_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_basis_o1
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_cartesian_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_euler_degree_tensor_add
import HodgeAtoms.Nodes.def.concept.bihomogeneous_hilbert_polynomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fibre_segre.segre_twist
import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import Oka.AlgebraicGeometry.Modules.Coherent
import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison.api

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits Scheme.Modules
open scoped MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

namespace HodgeAtoms

/-- The fibre graph has bihomogeneous Hilbert polynomial `(3d + n - 2)u + dv + 1` and its Segre
image has Hilbert polynomial `(4d + n - 2)m + 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fibre_segre"]
theorem boundedPolarizationEmbedding_fibreSegre
    (n : ℕ) (d : ℤ) (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (S : Over (Spec (.of ℂ)))
    (ξ : ObjectProperty.FullSubcategory
      ((Stack.stableMapObjectProperty Y.structureMap n).prop (LocallyDiscrete.mk (Opposite.op S))))
    (hDeg : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      let p := pullback.fst ξ.obj.of.obj.curve.toBase s
      let f := ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
      let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
      letI : (pullback ξ.obj.of.obj.curve.toBase s).Over (Spec (.of K)) :=
        ⟨pullback.snd ξ.obj.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (p ≫ f)).obj H) = d)
    (hd0 : 0 ≤ d) (he1 : 1 ≤ 3 * d + ((n : ℕ) : ℤ) - 2)
    (K : Type) (hField : Field K) (hAlg : IsAlgClosed K) (s : Spec (.of K) ⟶ S.left)
    (b :
      letI : (pullback ξ.obj.of.obj.curve.toBase s).Over (Spec (.of K)) :=
        ⟨pullback.snd ξ.obj.of.obj.curve.toBase s⟩
      Module.Basis (Fin (Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat)) K
        Γ(((InvertibleSheaf.pullback (pullback.fst ξ.obj.of.obj.curve.toBase s)).obj
          (stableMapPolarization ξ.obj.of.obj.curve
            (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)
            ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))).obj, ⊤))
    (jₛ : pullback ξ.obj.of.obj.curve.toBase s ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat)) K))
    (hjₛ : IsClosedImmersion jₛ)
    (hjBase : jₛ ≫ ProjectiveSpace.toSpec (3 * d + ((n : ℕ) : ℤ) - 2).toNat K =
      pullback.snd ξ.obj.of.obj.curve.toBase s)
    (α : (Scheme.Modules.pullback jₛ).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat)) K) 1) ≅
      ((InvertibleSheaf.pullback (pullback.fst ξ.obj.of.obj.curve.toBase s)).obj
        (stableMapPolarization ξ.obj.of.obj.curve
          (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)
          ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))).obj)
    (hα : ∀ a : Fin (Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat), α.hom.app ⊤
      (jₛ.pullbackSectionsLE (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat)) K) 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (Nat.succ (3 * d + ((n : ℕ) : ℤ) - 2).toNat)) K) (n := 1) (j := 1) rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = b a) :
    let e : ℤ := 3 * d + n - 2
    let r : ℕ := Nat.succ e.toNat
    let P : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.C (e : ℚ) * MvPolynomial.X 0 +
        MvPolynomial.C (d : ℚ) * MvPolynomial.X 1 + MvPolynomial.C (1 : ℚ)
    let segreValue : ℕ → ℤ := fun m => (e + d) * (m : ℤ) + 1
    let π := ξ.obj.of.obj.curve.toBase
    let f := ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom
    let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
    let A := stableMapPolarization ξ.obj.of.obj.curve f H
    let T := Spec (.of K)
    let Cₛ := pullback π s
    let p := pullback.fst π s
    let u := pullback.snd π s
    letI : Cₛ.Over T := ⟨u⟩
    let Aₛ := (InvertibleSheaf.pullback p).obj A
    let Hₛ := (InvertibleSheaf.pullback (p ≫ f)).obj H
    let F : T.Modules := (QuasicoherentSheaf.free T (Fin r)).obj
    let G : T.Modules := (QuasicoherentSheaf.free T (Fin (N + 1))).obj
    letI : F.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin r)).property
    letI : G.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin (N + 1))).property
    let bF : Module.Basis (Fin r) Γ(T, ⊤) Γ(F, ⊤) :=
      TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin r) (Opposite.op ⊤)
    let bG : Module.Basis (Fin (N + 1)) Γ(T, ⊤) Γ(G, ⊤) :=
      TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (N + 1)) (Opposite.op ⊤)
    let γ := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    let aF := polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin r) γ ≪≫
      affineBundleBasisComparison T F (Fin r) bF
    let jF := jₛ ≫ aF.hom
    ∃ (hjF : jF ≫ F.projectiveBundleπ = u)
      (ρ : G.projectiveBundle ⟶ (standardProjectiveO1 N).1.left)
      (g : Cₛ ⟶ G.projectiveBundle) (hg : g ≫ G.projectiveBundleπ = u),
    IsPullback G.projectiveBundleπ ρ (s ≫ S.hom) (standardProjectiveO1 N).1.hom ∧
    g ≫ ρ = p ≫ f ≫ i.left ∧
    Nonempty ((Scheme.Modules.pullback g).obj
      ((InvertibleSheaf.pullback ρ).obj (standardProjectiveO1 N).2).obj ≅ Hₛ.obj) ∧
    let graph := pullback.lift jF g (hjF.trans hg.symm)
    IsClosedImmersion graph ∧
    have hjFClosed : IsClosedImmersion jF := by
      have : IsClosedImmersion jₛ := hjₛ
      dsimp only [jF]
      infer_instance
    letI : IsGrothendieckProjective (Cₛ ↘ T) :=
      ⟨⟨F, inferInstance, inferInstance, jF, hjFClosed, hjF⟩⟩
    HasBihomogeneousHilbertPolynomial K Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ P ∧
    let tensorSections := LinearEquiv.ofBijective
      (RelativeSegre.sectionsTensorMap T F G ⊤)
      (RelativeSegre.sections_tensor_bijective T F G ⟨⊤, isAffineOpen_top T⟩)
    let bFG := (bF.tensorProduct bG).map tensorSections
    let a := affineBundleBasisComparison T (F ⊗ G) _ bFG
    let ℬ := MvPolynomial.homogeneousSubmodule (Fin r × Fin (N + 1)) Γ(T, ⊤)
    let segre := graph ≫ (relativeSegreEmbedding T F G).val ≫ a.inv
    IsClosedImmersion segre ∧
    let O := fun m : ℕ =>
      (Scheme.Modules.pullback segre).obj (Proj.twistingSheaf ℬ (m : ℤ))
    (∀ m : ℕ, Nonempty (O m ≅
      bihomogeneousTwist Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m m)) ∧
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∃ q : ℕ,
        (∀ k : ℕ, @FiniteDimensional K (Scheme.Modules.Cohomology (O m) k)
          inferInstance inferInstance
          (Scheme.Modules.cohomologyBaseModule K Cₛ (O m) k)) ∧
        (∀ k : ℕ, q ≤ k → Subsingleton (Scheme.Modules.Cohomology (O m) k)) ∧
        Scheme.Modules.eulerCharBelow K Cₛ (O m) q = segreValue m := by
  intro e r P segreValue π f H A T Cₛ p u Aₛ Hₛ F G bF bG γ aF jF
  classical
  haveI : Nonempty S.left := ⟨s ⟨⊥, inferInstance⟩⟩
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
  have hpoly : (polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin r) γ).hom ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin r) Γ(T, ⊤)) =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫
        Spec.map (CommRingCat.ofHom γ.toRingHom) :=
    hpolyGen Γ(T, ⊤) K (Fin r) γ
  have htoSpec : ProjectiveSpace.toSpec e.toNat K =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin r) K) := by
    rw [Proj.toSpecCoeff_def]
    rfl
  have hjF : jF ≫ F.projectiveBundleπ = u := by
    have haff := affineBundleBasisComparison_hom_comp_projectiveBundleπ F (Fin r) bF
    have hpoly2 : ∀ {Z : Scheme} (h : Spec Γ(T, ⊤) ⟶ Z),
        (polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin r) γ).hom ≫
          (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin r) Γ(T, ⊤)) ≫ h) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin r) K) ≫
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
    have h1 : aF.hom ≫ F.projectiveBundleπ =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin r) K) := by
      show ((polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin r) γ) ≪≫
        affineBundleBasisComparison T F (Fin r) bF).hom ≫ F.projectiveBundleπ = _
      rw [Iso.trans_hom, Category.assoc, haff]
      simp only [Category.assoc]
      rw [hpoly2, htop, hγγ, Category.comp_id]
    calc jF ≫ F.projectiveBundleπ = jₛ ≫ Proj.toSpecCoeff
          (MvPolynomial.homogeneousSubmodule (Fin r) K) := by
            show (jₛ ≫ aF.hom) ≫ F.projectiveBundleπ = _
            rw [Category.assoc, h1]
      _ = u := by
        rw [← htoSpec]
        exact hjBase
  have hjFClosed : IsClosedImmersion jF := by
    have : IsClosedImmersion jₛ := hjₛ
    show IsClosedImmersion (jₛ ≫ aF.hom)
    infer_instance
  let Fℂ : (Spec (.of ℂ)).Modules :=
    (QuasicoherentSheaf.free (Spec (.of ℂ)) (Fin (N + 1))).obj
  letI : Fℂ.IsQuasicoherent :=
    (QuasicoherentSheaf.free (Spec (.of ℂ)) (Fin (N + 1))).property
  let bFℂ : Module.Basis (Fin (N + 1)) Γ(Spec (.of ℂ), ⊤) Γ(Fℂ, ⊤) :=
    TauCeti.SheafOfModules.freeBasis (R := (Spec (.of ℂ)).sheaf) (Fin (N + 1)) (Opposite.op ⊤)
  let γℂ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv
  let aℂ : Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≅
      Fℂ.projectiveBundle :=
    polynomialCoefficientsProjComparison Γ(Spec (.of ℂ), ⊤) ℂ (Fin (N + 1)) γℂ ≪≫
      affineBundleBasisComparison (Spec (.of ℂ)) Fℂ (Fin (N + 1)) bFℂ
  let eFG : (Scheme.Modules.pullback (s ≫ S.hom)).obj Fℂ ≅ G := by
    show (Scheme.Modules.pullback (s ≫ S.hom)).obj
        (SheafOfModules.free (R := (Spec (.of ℂ)).ringCatSheaf) (Fin (N + 1))) ≅
      SheafOfModules.free (R := T.ringCatSheaf) (Fin (N + 1))
    exact SheafOfModules.pullbackObjFreeIso (s ≫ S.hom).toRingCatSheafHom (Fin (N + 1))
  let ρ : G.projectiveBundle ⟶ (standardProjectiveO1 N).1.left :=
    Scheme.Modules.projectiveBundleMap (s ≫ S.hom) Fℂ G eFG.hom ≫ aℂ.inv
  have haℂ : aℂ.hom ≫ Fℂ.projectiveBundleπ = (standardProjectiveO1 N).1.hom := by
    have haffℂ := affineBundleBasisComparison_hom_comp_projectiveBundleπ Fℂ (Fin (N + 1)) bFℂ
    have hpolyℂ := hpolyGen Γ(Spec (.of ℂ), ⊤) ℂ (Fin (N + 1)) γℂ
    have htopℂ : (affineOpens_isAffineOpen
          (⟨⊤, isAffineOpen_top (Spec (.of ℂ))⟩ :
            (Spec (.of ℂ)).affineOpens)).isoSpec.inv ≫ (⊤ : (Spec (.of ℂ)).Opens).ι =
        Spec.map (CommRingCat.ofHom γℂ.symm.toRingHom) := by
      rw [htopGen ℂ]
      congr 1
    have hpoly2ℂ : ∀ {Z : Scheme} (h : Spec Γ(Spec (.of ℂ), ⊤) ⟶ Z),
        (polynomialCoefficientsProjComparison Γ(Spec (.of ℂ), ⊤) ℂ (Fin (N + 1)) γℂ).hom ≫
          (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1))
            Γ(Spec (.of ℂ), ⊤)) ≫ h) =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
          (Spec.map (CommRingCat.ofHom γℂ.toRingHom) ≫ h) := by
      intro Z h
      rw [← Category.assoc, hpolyℂ, Category.assoc]
    have hγγℂ : Spec.map (CommRingCat.ofHom γℂ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom γℂ.symm.toRingHom) = 𝟙 (Spec (.of ℂ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hcc : γℂ.toRingHom.comp γℂ.symm.toRingHom = RingHom.id _ := by
        ext x
        simp
      rw [hcc]
      simp only [CommRingCat.ofHom_id, Spec.map_id]
    show aℂ.hom ≫ Fℂ.projectiveBundleπ =
      Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
    show ((polynomialCoefficientsProjComparison Γ(Spec (.of ℂ), ⊤) ℂ (Fin (N + 1)) γℂ) ≪≫
      affineBundleBasisComparison (Spec (.of ℂ)) Fℂ (Fin (N + 1)) bFℂ).hom ≫
        Fℂ.projectiveBundleπ = _
    rw [Iso.trans_hom, Category.assoc, haffℂ]
    simp only [Category.assoc]
    rw [hpoly2ℂ, htopℂ, hγγℂ, Category.comp_id]
  have hρpull : IsPullback G.projectiveBundleπ ρ (s ≫ S.hom)
      (standardProjectiveO1 N).1.hom := by
    have h1 := Stack.projectiveBundleMap_ofIso_isPullback (s ≫ S.hom) Fℂ G eFG
    have h2 : IsPullback aℂ.inv Fℂ.projectiveBundleπ (standardProjectiveO1 N).1.hom
        (𝟙 (Spec (.of ℂ))) := by
      refine ⟨⟨?_⟩, ?_⟩
      · rw [← haℂ, ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]
      · refine ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ aℂ.hom) ?_ ?_ ?_⟩
        · intro s
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        · intro s
          rw [Category.assoc, haℂ]
          exact (PullbackCone.condition s).trans (Category.comp_id _)
        · intro s m hm _
          rw [← hm]
          simp
    have h3 := h1.paste_horiz h2
    have h4 := h3.flip
    rw [Category.comp_id] at h4
    exact h4
  let x0 : Cₛ ⟶ (standardProjectiveO1 N).1.left := by
    refine (p ≫ f) ≫ ?_
    exact i.left
  have hw : u ≫ (s ≫ S.hom) = x0 ≫ (standardProjectiveO1 N).1.hom := by
    have hmap : ξ.obj.of.obj.map ≫ pullback.snd Y.structureMap S.hom = π := by
      show ξ.obj.of.obj.map ≫ pullback.snd Y.structureMap S.hom =
        ξ.obj.of.obj.curve.toBase
      simp
    have hfY : (p ≫ f) ≫ Y.structureMap = (p ≫ π) ≫ S.hom := by
      show (p ≫ (ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap S.hom)) ≫ Y.structureMap = _
      simp only [Category.assoc]
      rw [pullback.condition,
        ← Category.assoc ξ.obj.of.obj.map (pullback.snd Y.structureMap S.hom) S.hom, hmap]
    have hi : i.left ≫ (standardProjectiveO1 N).1.hom = Y.structureMap := i.w
    show u ≫ (s ≫ S.hom) = ((p ≫ f) ≫ i.left) ≫ (standardProjectiveO1 N).1.hom
    rw [Category.assoc, hi, hfY, pullback.condition]
    simp only [Category.assoc]
    rfl
  let g : Cₛ ⟶ G.projectiveBundle := hρpull.lift u x0 hw
  have hg : g ≫ G.projectiveBundleπ = u := hρpull.lift_fst u x0 hw
  have hgeq : g ≫ ρ = x0 := hρpull.lift_snd u x0 hw
  have hHiso : Nonempty ((Scheme.Modules.pullback g).obj
      ((InvertibleSheaf.pullback ρ).obj (standardProjectiveO1 N).2).obj ≅ Hₛ.obj) :=
    ⟨(Scheme.Modules.pullbackComp g ρ).app _ ≪≫
      (Scheme.Modules.pullbackCongr hgeq).app _ ≪≫
      (Scheme.Modules.pullbackComp (p ≫ f) i.left).symm.app _⟩
  letI : Cₛ.Over T := ⟨u⟩
  letI : IsGrothendieckProjective (Cₛ ↘ T) :=
    ⟨⟨F, inferInstance, inferInstance, jF, hjFClosed, hjF⟩⟩
  have hAdeg : InvertibleSheaf.eulerDegree K Aₛ = e := by
    have hfd := stableMapPolarization_fiberDegree n d Y N i S ξ.obj ξ.property
      ξ.obj.of.property hDeg
    exact (hfd.2.2 K s).2.1
  have hHdeg : InvertibleSheaf.eulerDegree K Hₛ = d := hDeg K s
  have hnodal := prestableFamily_geometricFiber_nodal ξ.obj.of.obj.curve.toBase K s
  have hpure : TauCeti.IsPureDimensional 1 Cₛ :=
    TauCeti.isPureDimensional_iff.mpr (fun Z hZ => hnodal.2.1 Z hZ)
  have hdim : topologicalKrullDim Cₛ ≤ 1 := pure_dimension_one_bound Cₛ hpure
  have hproper : IsProper (Cₛ ↘ T) := by
    show IsProper u
    infer_instance
  haveI : IsProper (Cₛ ↘ T) := hproper
  haveI : ConnectedSpace Cₛ :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := pullback.snd π s)
  haveI : IsReduced Cₛ := hnodal.1
  haveI : IsLocallyNoetherian Cₛ := LocallyOfFiniteType.isLocallyNoetherian (Cₛ ↘ T)
  haveI : AlgebraicGeometry.IsNoetherian Cₛ :=
    TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType u
  have hχO : Scheme.Modules.eulerCharBelow K Cₛ (InvertibleSheaf.trivial Cₛ).obj 2 = 1 := by
    have hH1 : Subsingleton (Scheme.Modules.Cohomology
        (SheafOfModules.unit Cₛ.ringCatSheaf) 1) := ξ.obj.of.property K s
    have hpa := (arithmetic_genus_formula K Cₛ hpure).2.2.mpr hH1
    have hunit : Scheme.Modules.eulerCharBelow K Cₛ
        (SheafOfModules.unit Cₛ.ringCatSheaf) 2 = 1 := by
      have h2 : arithmeticGenus K Cₛ (pure_dimension_one_bound Cₛ hpure) =
          1 - Scheme.Modules.eulerCharBelow K Cₛ
            (SheafOfModules.unit Cₛ.ringCatSheaf) 2 := rfl
      omega
    rw [InvertibleSheaf.trivial_obj,
      Scheme.Modules.eulerCharBelow_congr K
        (TauCeti.SheafOfModules.freePUnitIsoUnit Cₛ.ringCatSheaf) 2]
    exact hunit
  let hP : PointedPrestableFamily (Spec (.of K)) n := (ξ.obj.of.obj.pullback s).curve
  have htadd : ∀ L M : InvertibleSheaf Cₛ,
      InvertibleSheaf.eulerDegree K (InvertibleSheaf.tensorProduct L M) =
        InvertibleSheaf.eulerDegree K L + InvertibleSheaf.eulerDegree K M :=
    fun L M => stableMapPolarization_eulerDegree_tensorAdd K n hP L M
  have htriv : InvertibleSheaf.eulerDegree K (InvertibleSheaf.trivial Cₛ) = 0 := by
    rw [InvertibleSheaf.eulerDegree_def]
    simp
  have hdegCongr : ∀ {L M : InvertibleSheaf Cₛ} (e : L ≅ M),
      InvertibleSheaf.eulerDegree K L = InvertibleSheaf.eulerDegree K M := by
    intro L M e
    have e2 : L.obj ≅ M.obj :=
      (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Cₛ).ι.mapIso e
    rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.eulerDegree_def,
      Scheme.Modules.eulerCharBelow_congr K e2 2]
  have hdegPow : ∀ (L : InvertibleSheaf Cₛ) (m : ℕ),
      InvertibleSheaf.eulerDegree K (TauCeti.tensorPow L m) =
        InvertibleSheaf.eulerDegree K L * (m : ℤ) := by
    intro L m
    induction m with
    | zero =>
      show InvertibleSheaf.eulerDegree K (𝟙_ (InvertibleSheaf Cₛ)) = _
      rw [hdegCongr (InvertibleSheaf.trivialIsoTensorUnit Cₛ).symm, htriv]
      simp
    | succ m ih =>
      show InvertibleSheaf.eulerDegree K (L ⊗ TauCeti.tensorPow L m) = _
      rw [hdegCongr (InvertibleSheaf.tensorProductIsoTensor L (TauCeti.tensorPow L m)).symm,
        htadd, ih]
      push_cast
      ring
  have htwist : ∀ m₁ m₂ : ℕ, Nonempty (bihomogeneousTwist Cₛ
        (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m₁ m₂ ≅
      (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct
        (InvertibleSheaf.trivial Cₛ) (TauCeti.tensorPow Aₛ m₁))
        (TauCeti.tensorPow Hₛ m₂)).obj) := by
    intro m₁ m₂
    refine ⟨?_⟩
    show TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf
        (TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf (InvertibleSheaf.trivial Cₛ).obj
          (TauCeti.tensorPow Aₛ m₁).obj) (TauCeti.tensorPow Hₛ m₂).obj ≅ _
    rw [← InvertibleSheaf.tensorProduct_obj, ← InvertibleSheaf.tensorProduct_obj]
    exact Iso.refl _
  have heuler : ∀ m₁ m₂ : ℕ,
      Scheme.Modules.eulerCharBelow K Cₛ
        (bihomogeneousTwist Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m₁ m₂) 2 =
        e * (m₁ : ℤ) + d * (m₂ : ℤ) + 1 := by
    intro m₁ m₂
    have hdeg : InvertibleSheaf.eulerDegree K (InvertibleSheaf.tensorProduct
        (InvertibleSheaf.tensorProduct (InvertibleSheaf.trivial Cₛ)
          (TauCeti.tensorPow Aₛ m₁)) (TauCeti.tensorPow Hₛ m₂)) =
        InvertibleSheaf.eulerDegree K Aₛ * (m₁ : ℤ) +
          InvertibleSheaf.eulerDegree K Hₛ * (m₂ : ℤ) := by
      rw [htadd, htadd, hdegPow, hdegPow, htriv, zero_add]
    calc Scheme.Modules.eulerCharBelow K Cₛ
          (bihomogeneousTwist Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m₁ m₂) 2 =
        Scheme.Modules.eulerCharBelow K Cₛ (InvertibleSheaf.tensorProduct
          (InvertibleSheaf.tensorProduct (InvertibleSheaf.trivial Cₛ)
            (TauCeti.tensorPow Aₛ m₁)) (TauCeti.tensorPow Hₛ m₂)).obj 2 :=
        Scheme.Modules.eulerCharBelow_congr K (htwist m₁ m₂).some 2
      _ = InvertibleSheaf.eulerDegree K (InvertibleSheaf.tensorProduct
            (InvertibleSheaf.tensorProduct (InvertibleSheaf.trivial Cₛ)
              (TauCeti.tensorPow Aₛ m₁)) (TauCeti.tensorPow Hₛ m₂)) +
          Scheme.Modules.eulerCharBelow K Cₛ (InvertibleSheaf.trivial Cₛ).obj 2 := by
        rw [InvertibleSheaf.eulerDegree_def]
        ring
      _ = e * (m₁ : ℤ) + d * (m₂ : ℤ) + 1 := by rw [hdeg, hAdeg, hHdeg, hχO]
  have hcohTriv : SheafOfModules.IsCoherent (InvertibleSheaf.trivial Cₛ).obj :=
    (HodgeAtoms.locally_noetherian_qc_module_iff_coherent _).2 ⟨inferInstance, inferInstance⟩
  have hqcPow : ∀ (L : InvertibleSheaf Cₛ) (m : ℕ),
      (TauCeti.tensorPow L m).obj.IsQuasicoherent := by
    intro L m
    haveI : TauCeti.SheafOfModules.IsInvertible (TauCeti.tensorPow L m).obj :=
      (TauCeti.tensorPow L m).property
    infer_instance
  have hfinPow : ∀ (L : InvertibleSheaf Cₛ) (m : ℕ),
      (TauCeti.tensorPow L m).obj.IsFiniteType := by
    intro L m
    induction m with
    | zero => infer_instance
    | succ m ih =>
      haveI := ih
      haveI : L.obj.IsFiniteType := inferInstance
      exact AlgebraicGeometry.Scheme.Modules.isFiniteType_tensorObj L.obj
        (TauCeti.tensorPow L m).obj
  have htensorIso : ∀ (M N : Cₛ.Modules), (M ⊗ N) ≅
      TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf M N :=
    fun M N => SheafOfModules.tensorUnderlyingIso M N ≪≫
      (TauCeti.SheafOfModules.tensorProductIso Cₛ.sheaf M N).symm
  have hcohTwist : ∀ m₁ m₂ : ℕ, SheafOfModules.IsCoherent
      (bihomogeneousTwist Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m₁ m₂) := by
    intro m₁ m₂
    refine (HodgeAtoms.locally_noetherian_qc_module_iff_coherent _).2 ⟨?_, ?_⟩
    · show (TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf
        (TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf (InvertibleSheaf.trivial Cₛ).obj
          (TauCeti.tensorPow Aₛ m₁).obj) (TauCeti.tensorPow Hₛ m₂).obj).IsQuasicoherent
      haveI := hqcPow Aₛ m₁
      haveI := hqcPow Hₛ m₂
      haveI : ((InvertibleSheaf.trivial Cₛ).obj ⊗ (TauCeti.tensorPow Aₛ m₁).obj).IsQuasicoherent :=
        AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj Cₛ _ _
      haveI : (((InvertibleSheaf.trivial Cₛ).obj ⊗ (TauCeti.tensorPow Aₛ m₁).obj) ⊗
          (TauCeti.tensorPow Hₛ m₂).obj).IsQuasicoherent :=
        AlgebraicGeometry.Scheme.Modules.isQuasicoherent_tensorObj Cₛ _ _
      have eiso : (((InvertibleSheaf.trivial Cₛ).obj ⊗ (TauCeti.tensorPow Aₛ m₁).obj) ⊗
          (TauCeti.tensorPow Hₛ m₂).obj) ≅
        TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf
          (TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf (InvertibleSheaf.trivial Cₛ).obj
            (TauCeti.tensorPow Aₛ m₁).obj) (TauCeti.tensorPow Hₛ m₂).obj :=
        htensorIso _ _ ≪≫ TauCeti.SheafOfModules.tensorProductCongrLeft Cₛ.sheaf
          (N := (TauCeti.tensorPow Hₛ m₂).obj)
          (htensorIso (InvertibleSheaf.trivial Cₛ).obj (TauCeti.tensorPow Aₛ m₁).obj)
      exact Stacks.Descent.isQuasicoherent_of_iso eiso inferInstance
    · show (TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf
        (TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf (InvertibleSheaf.trivial Cₛ).obj
          (TauCeti.tensorPow Aₛ m₁).obj) (TauCeti.tensorPow Hₛ m₂).obj).IsFiniteType
      haveI := hfinPow Aₛ m₁
      haveI := hfinPow Hₛ m₂
      haveI : ((InvertibleSheaf.trivial Cₛ).obj ⊗
          (TauCeti.tensorPow Aₛ m₁).obj).IsFiniteType :=
        AlgebraicGeometry.Scheme.Modules.isFiniteType_tensorObj _ _
      haveI : (((InvertibleSheaf.trivial Cₛ).obj ⊗ (TauCeti.tensorPow Aₛ m₁).obj) ⊗
          (TauCeti.tensorPow Hₛ m₂).obj).IsFiniteType :=
        AlgebraicGeometry.Scheme.Modules.isFiniteType_tensorObj _ _
      have eiso : (((InvertibleSheaf.trivial Cₛ).obj ⊗ (TauCeti.tensorPow Aₛ m₁).obj) ⊗
          (TauCeti.tensorPow Hₛ m₂).obj) ≅
        TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf
          (TauCeti.SheafOfModules.tensorProduct Cₛ.sheaf (InvertibleSheaf.trivial Cₛ).obj
            (TauCeti.tensorPow Aₛ m₁).obj) (TauCeti.tensorPow Hₛ m₂).obj :=
        htensorIso ((InvertibleSheaf.trivial Cₛ).obj ⊗ (TauCeti.tensorPow Aₛ m₁).obj)
          (TauCeti.tensorPow Hₛ m₂).obj ≪≫
          TauCeti.SheafOfModules.tensorProductCongrLeft Cₛ.sheaf
            (N := (TauCeti.tensorPow Hₛ m₂).obj)
            (htensorIso (InvertibleSheaf.trivial Cₛ).obj (TauCeti.tensorPow Aₛ m₁).obj)
      exact SheafOfModules.IsFiniteType.of_iso eiso
  haveI := IsNoetherian.noetherianSpace (X := Cₛ)
  have hfin : ∀ m₁ m₂ i : ℕ, FiniteDimensional K
      (Scheme.Modules.Cohomology
        (bihomogeneousTwist Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m₁ m₂) i) := by
    intro m₁ m₂ i
    exact (proper_curve_cohomology K Cₛ u hdim _ (hcohTwist m₁ m₂)).1 i
  have hvan : ∀ m₁ m₂ i : ℕ, 2 ≤ i → Subsingleton
      (Scheme.Modules.Cohomology
        (bihomogeneousTwist Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m₁ m₂) i) := by
    intro m₁ m₂ i hi
    exact (proper_curve_cohomology K Cₛ u hdim _ (hcohTwist m₁ m₂)).2 i (by omega)
  have hbihom : HasBihomogeneousHilbertPolynomial K Cₛ
      (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ P := by
    refine ⟨hcohTriv, 0, fun m₁ m₂ _ _ => ⟨2, fun i => hfin m₁ m₂ i,
      fun i hi => hvan m₁ m₂ i hi, ?_⟩⟩
    rw [heuler m₁ m₂]
    show ((MvPolynomial.C (e : ℚ) * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C (d : ℚ) * MvPolynomial.X (1 : Fin 2) + MvPolynomial.C (1 : ℚ)).eval
        ![(m₁ : ℚ), (m₂ : ℚ)]) = _
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    push_cast
    ring
  have hgraph : IsClosedImmersion (pullback.lift jF g (hjF.trans hg.symm)) := by
    haveI : IsSeparated G.projectiveBundleπ := projectiveBundleProjectionSeparated G
    set γ' : Cₛ ⟶ pullback jF (pullback.fst F.projectiveBundleπ G.projectiveBundleπ) :=
      pullback.lift (𝟙 Cₛ) (pullback.lift jF g (hjF.trans hg.symm)) (by simp) with hγ'def
    have hγ' : IsClosedImmersion γ' := by
      apply Stack.isClosedImmersion_of_isSeparated_section
        (pullback.fst jF (pullback.fst F.projectiveBundleπ G.projectiveBundleπ))
      rw [hγ'def]
      exact pullback.lift_fst _ _ _
    have hψ : IsClosedImmersion
        (pullback.snd jF (pullback.fst F.projectiveBundleπ G.projectiveBundleπ)) := by
      haveI : IsClosedImmersion jF := hjFClosed
      infer_instance
    have hcomp : pullback.lift jF g (hjF.trans hg.symm) =
        γ' ≫ pullback.snd jF (pullback.fst F.projectiveBundleπ G.projectiveBundleπ) := by
      apply pullback.hom_ext
      · simp only [hγ'def, pullback.lift_fst, pullback.lift_snd, pullback.condition,
          Category.assoc, Category.id_comp]
      · simp only [hγ'def, pullback.lift_fst, pullback.lift_snd, Category.assoc]
    haveI := hγ'
    haveI := hψ
    rw [hcomp]
    infer_instance
  let tensorSections :=
    LinearEquiv.ofBijective (RelativeSegre.sectionsTensorMap T F G ⊤)
      (RelativeSegre.sections_tensor_bijective T F G ⟨⊤, isAffineOpen_top T⟩)
  let bFG : Module.Basis (Fin r × Fin (N + 1)) Γ(T, ⊤) Γ(F ⊗ G, ⊤) :=
    (bF.tensorProduct bG).map tensorSections
  let a : Proj (MvPolynomial.homogeneousSubmodule (Fin r × Fin (N + 1)) Γ(T, ⊤)) ≅
      (F ⊗ G).projectiveBundle :=
    affineBundleBasisComparison T (F ⊗ G) _ bFG
  let ℬ : ℕ → Submodule Γ(T, ⊤) (MvPolynomial (Fin r × Fin (N + 1)) Γ(T, ⊤)) :=
    MvPolynomial.homogeneousSubmodule (Fin r × Fin (N + 1)) Γ(T, ⊤)
  let segreMap : Cₛ ⟶ Proj ℬ :=
    pullback.lift jF g (hjF.trans hg.symm) ≫ (relativeSegreEmbedding T F G).val ≫ a.inv
  have hsegreTwistIso : ∀ m : ℕ, Nonempty
      ((Scheme.Modules.pullback segreMap).obj (Proj.twistingSheaf ℬ (m : ℤ)) ≅
        bihomogeneousTwist Cₛ (InvertibleSheaf.trivial Cₛ).obj Aₛ Hₛ m m) := by
    have hjFinv : jF ≫ (affineBundleBasisComparison T F (Fin r) bF).inv =
        jₛ ≫ (polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin r) γ).hom := by
      rw [Iso.comp_inv_eq]
      exact (Category.assoc _ _ _).symm
    have hA : Nonempty ((Scheme.Modules.pullback (jF ≫
        (affineBundleBasisComparison T F (Fin r) bF).inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin r) Γ(T, ⊤)) 1) ≅
          Aₛ.obj) := by
      rw [hjFinv]
      exact nonempty_polynomialCoefficients_pullback_twist_iso Γ(T, ⊤) K (Fin r) γ jₛ Aₛ ⟨α⟩
    have hH : Nonempty ((Scheme.Modules.pullback (g ≫
        (affineBundleBasisComparison T G (Fin (N + 1)) bG).inv)).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) Γ(T, ⊤)) 1) ≅
          Hₛ.obj) := by
      refine nonempty_projectiveBundleMap_pullback_twist_iso (s ≫ S.hom) Fℂ G eFG bFℂ bG γℂ g
        Hₛ ?_
      obtain ⟨e₀⟩ := hHiso
      refine ⟨(Scheme.Modules.pullbackComp g ρ).symm.app _ ≪≫
        (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.pullback ρ).mapIso
          (eqToIso (standardProjectiveO1_snd_obj N).symm)) ≪≫ ?_⟩
      exact e₀
    exact fun m => nonempty_segreGraph_pullback_twist_iso F G bF bG jF g (hjF.trans hg.symm)
      Aₛ Hₛ hA hH m
  refine ⟨hjF, ρ, g, hg, hρpull, hgeq, hHiso, ?_, ?_, ?_, ?_, ?_⟩
  · exact hgraph
  · exact hbihom
  ·
    haveI : IsClosedImmersion (pullback.lift jF g (hjF.trans hg.symm)) := hgraph
    haveI : IsClosedImmersion (relativeSegreEmbedding T F G).val :=
      (relativeSegreEmbedding T F G).property.1
    show IsClosedImmersion (pullback.lift jF g (hjF.trans hg.symm) ≫
      (relativeSegreEmbedding T F G).val ≫ a.inv)
    infer_instance
  · exact hsegreTwistIso
  · obtain ⟨-, N, hN⟩ := hbihom
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨q, hfin', hvan', heval⟩ := hN m m hm hm
    obtain ⟨e_m⟩ := hsegreTwistIso m
    refine ⟨q, fun k => (Scheme.Modules.finiteDimensional_cohomology_congr K e_m k).mpr
      (hfin' k), ?_, ?_⟩
    · intro k hk
      haveI := hvan' k hk
      exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K e_m k).injective.subsingleton
    show Scheme.Modules.eulerCharBelow K Cₛ
        ((Scheme.Modules.pullback segreMap).obj (Proj.twistingSheaf ℬ (m : ℤ))) q =
      segreValue m
    rw [Scheme.Modules.eulerCharBelow_congr K e_m q]
    apply Int.cast_injective (α := ℚ)
    rw [← heval]
    show ((MvPolynomial.C (e : ℚ) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (d : ℚ) * MvPolynomial.X (1 : Fin 2) +
        MvPolynomial.C (1 : ℚ)).eval ![(m : ℚ), (m : ℚ)]) =
      (((e + d) * (m : ℤ) + 1 : ℤ) : ℚ)
    simp only [MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    push_cast
    ring

end HodgeAtoms
