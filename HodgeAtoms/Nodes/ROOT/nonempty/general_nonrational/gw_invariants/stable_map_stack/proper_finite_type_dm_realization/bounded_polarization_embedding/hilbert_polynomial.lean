module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.bihomogeneous_hilbert_polynomial
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_groupoids
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding.sections_tensor_map
public import Hironaka.AnalyticSpace.KSpace
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Criterion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fibre_segre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.fiber_rank_and_very_ampleness
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
import HodgeAtoms.Nodes.def.parameter_space_of_cubics.cubic_hypersurface.relative_proj.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison.api
import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.affine_o1_section

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Scheme.Modules
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The polynomial-coefficients step of a basis-change comparison sends the pulled-back
coordinate section to the corresponding coordinate section. -/
theorem twistIso_section_formula {K : Type} [Field K] (e₀ : ℕ)
    (γ : Γ(Spec (.of K), ⊤) ≃+* K) (a : Fin (e₀ + 1)) :
    let 𝒜_F := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) Γ(Spec (.of K), ⊤)
    let 𝒜_K := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K
    let fgrad : 𝒜_F →+*ᵍ 𝒜_K :=
      ⟨(MvPolynomial.mapEquiv (Fin (e₀ + 1)) γ).toRingHom,
        fun h => MvPolynomial.IsHomogeneous.map h γ.toRingHom⟩
    let hfgrad : HomogeneousIdeal.irrelevant 𝒜_K ≤
        HomogeneousIdeal.map fgrad (HomogeneousIdeal.irrelevant 𝒜_F) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (MvPolynomial.mapEquiv (Fin (e₀ + 1)) γ).surjective
    let haF : ∀ i : Fin (e₀ + 1), MvPolynomial.X i ∈ 𝒜_F 1 :=
      fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X _ i)
    let hcoverF : ⨆ i, Proj.basicOpen 𝒜_F (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top 𝒜_F MvPolynomial.X
        (MvPolynomial.irrelevant_eq_span_X (Fin (e₀ + 1)) Γ(Spec (.of K), ⊤)).le
    let c : Proj 𝒜_K ≅ Proj 𝒜_F :=
      polynomialCoefficientsProjComparison Γ(Spec (.of K), ⊤) K (Fin (e₀ + 1)) γ
    let twistIso : (Scheme.Modules.pullback c.hom).obj (Proj.twistingSheaf 𝒜_F 1) ≅
        Proj.twistingSheaf 𝒜_K 1 :=
      (Scheme.Modules.pullbackCongr
        (polynomialCoefficientsProjComparison_hom_eq Γ(Spec (.of K), ⊤) K (Fin (e₀ + 1)) γ)).app _ ≪≫
        Proj.pullbackTwistingSheafIso fgrad hfgrad (fun i => MvPolynomial.X i) haF hcoverF 1
    twistIso.hom.app ⊤
      (c.hom.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜_F rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) =
      Proj.toTwistingSheaf 𝒜_K rfl ⊤
        ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ := by
  intro 𝒜_F 𝒜_K fgrad hfgrad haF hcoverF c twistIso
  have hcongr := Scheme.Hom.pullbackSectionsLE_congr (g := c.hom)
    (M := Proj.twistingSheaf 𝒜_F 1) (U := ⊤) (V := ⊤) (hV := by simp)
    (h := polynomialCoefficientsProjComparison_hom_eq Γ(Spec (.of K), ⊤) K (Fin (e₀ + 1)) γ)
    (s := Proj.toTwistingSheaf 𝒜_F rfl ⊤
      ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)
  calc twistIso.hom.app ⊤ (c.hom.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜_F rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))
    = (Proj.pullbackTwistingSheafIso fgrad hfgrad (fun a => MvPolynomial.X a) haF
        hcoverF 1).hom.app ⊤ ((Proj.map fgrad hfgrad).pullbackSectionsLE
        (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜_F rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) := by
        show (((Scheme.Modules.pullbackCongr
              (polynomialCoefficientsProjComparison_hom_eq Γ(Spec (.of K), ⊤) K (Fin (e₀ + 1)) γ)).app
              (Proj.twistingSheaf 𝒜_F 1) ≪≫
              Proj.pullbackTwistingSheafIso fgrad hfgrad (fun a => MvPolynomial.X a) haF
              hcoverF 1).hom).app ⊤ (c.hom.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
              (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) =
            (Proj.pullbackTwistingSheafIso fgrad hfgrad (fun a => MvPolynomial.X a) haF
              hcoverF 1).hom.app ⊤ ((Proj.map fgrad hfgrad).pullbackSectionsLE
              (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
              (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))
        simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Iso.app_hom]
        rw [hcongr]
  _ = Proj.toTwistingSheaf 𝒜_K rfl ⊤
        ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ :=
      (pullbackTwistingSheafIso_hom_app_toTwistingSheaf_top fgrad hfgrad
        (fun a => MvPolynomial.X a) haF hcoverF
        (⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ : 𝒜_F 1)).trans
          (congrArg (Proj.toTwistingSheaf 𝒜_K rfl ⊤) (by
            apply Subtype.ext
            show (MvPolynomial.mapEquiv (Fin (e₀ + 1)) γ) (MvPolynomial.X a) =
              MvPolynomial.X a
            simp))

/-- Pulling a section back along an isomorphism and then its inverse, through the
composition and identity comparisons, returns the original section. -/
theorem inner_section_formula {R : Type} [CommRing R] {W : Scheme.{0}} (e₀ : ℕ)
    (a_F : Proj (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) R) ≅ W)
    (a : Fin (e₀ + 1)) :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) R
    let O_F := (Scheme.Modules.pullback a_F.inv).obj (Proj.twistingSheaf 𝒜 1)
    let inner : (Scheme.Modules.pullback a_F.hom).obj O_F ≅ Proj.twistingSheaf 𝒜 1 :=
      (Scheme.Modules.pullbackComp a_F.hom a_F.inv).app _ ≪≫
        (Scheme.Modules.pullbackCongr (Iso.hom_inv_id a_F)).app _ ≪≫
        (Scheme.Modules.pullbackId _).app _
    inner.hom.app ⊤
      (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
        (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜 rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) =
      Proj.toTwistingSheaf 𝒜 rfl ⊤
        ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ := by
  intro 𝒜 O_F inner
  have hcomp : ((Scheme.Modules.pullbackComp a_F.hom a_F.inv).inv.app
      (Proj.twistingSheaf 𝒜 1)).app ⊤
      ((a_F.hom ≫ a_F.inv).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜 rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) =
    a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
      (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜 rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) :=
    Scheme.Hom.pullbackSectionsLE_comp a_F.inv (Proj.twistingSheaf 𝒜 1) ⊤ a_F.hom ⊤
      (by simp) (by simp) _
  have hcancel : ((Scheme.Modules.pullbackComp a_F.hom a_F.inv).app
      (Proj.twistingSheaf 𝒜 1)).hom.app ⊤
      (((Scheme.Modules.pullbackComp a_F.hom a_F.inv).app
        (Proj.twistingSheaf 𝒜 1)).inv.app ⊤
        ((a_F.hom ≫ a_F.inv).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜 rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) =
      ((a_F.hom ≫ a_F.inv).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜 rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) := by
    have h2 : (((Scheme.Modules.pullbackComp a_F.hom a_F.inv).app
        (Proj.twistingSheaf 𝒜 1)).inv ≫
      ((Scheme.Modules.pullbackComp a_F.hom a_F.inv).app
        (Proj.twistingSheaf 𝒜 1)).hom).app ⊤
      ((a_F.hom ≫ a_F.inv).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜 rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) =
      ((a_F.hom ≫ a_F.inv).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜 rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) := by
      rw [Iso.inv_hom_id]
      simp
    exact h2
  have hLE : ∀ (h : (⊤ : (Proj 𝒜).Opens) ≤ (𝟙 (Proj 𝒜)) ⁻¹ᵁ ⊤)
      (u : Γ(Proj.twistingSheaf 𝒜 1, ⊤)),
      Scheme.Hom.pullbackSectionsLE (𝟙 (Proj 𝒜)) (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ h u =
        Scheme.Hom.pullbackSections (𝟙 (Proj 𝒜)) (Proj.twistingSheaf 𝒜 1) ⊤ u := by
    intro h u
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    have e0 : homOfLE h = 𝟙 (⊤ : (Proj 𝒜).Opens) := Subsingleton.elim _ _
    rw [e0]
    simp
    exact AddMonoidHom.id_apply _ _
  calc inner.hom.app ⊤ (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
        (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜 rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)))
    = ((Scheme.Modules.pullbackId _).app (Proj.twistingSheaf 𝒜 1)).hom.app ⊤
        (((Scheme.Modules.pullbackCongr (Iso.hom_inv_id a_F)).app _).hom.app ⊤
          (((Scheme.Modules.pullbackComp a_F.hom a_F.inv).app
            (Proj.twistingSheaf 𝒜 1)).hom.app ⊤
            (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
              (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
                (Proj.toTwistingSheaf 𝒜 rfl ⊤
                  ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))) := by
        show (((Scheme.Modules.pullbackComp a_F.hom a_F.inv).app
          (Proj.twistingSheaf 𝒜 1) ≪≫
        (Scheme.Modules.pullbackCongr (Iso.hom_inv_id a_F)).app _ ≪≫
        (Scheme.Modules.pullbackId _).app _).hom).app ⊤ (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
          (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜 rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) =
        ((Scheme.Modules.pullbackId _).app (Proj.twistingSheaf 𝒜 1)).hom.app ⊤
          (((Scheme.Modules.pullbackCongr (Iso.hom_inv_id a_F)).app _).hom.app ⊤
            (((Scheme.Modules.pullbackComp a_F.hom a_F.inv).app
              (Proj.twistingSheaf 𝒜 1)).hom.app ⊤
              (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
                (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
                  (Proj.toTwistingSheaf 𝒜 rfl ⊤
                    ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)))))
        simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Iso.app_hom]
        rfl
  _ = ((Scheme.Modules.pullbackId _).app (Proj.twistingSheaf 𝒜 1)).hom.app ⊤
        (((Scheme.Modules.pullbackCongr (Iso.hom_inv_id a_F)).app _).hom.app ⊤
          ((a_F.hom ≫ a_F.inv).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤
            (by simp)
            (Proj.toTwistingSheaf 𝒜 rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) :=
      congrArg _ (congrArg _ ((congrArg _ hcomp.symm).trans hcancel))
  _ = ((Scheme.Modules.pullbackId _).app (Proj.twistingSheaf 𝒜 1)).hom.app ⊤
        (Scheme.Hom.pullbackSectionsLE (𝟙 (Proj 𝒜)) (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜 rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) :=
      congrArg _ (Scheme.Hom.pullbackSectionsLE_congr (a_F.hom ≫ a_F.inv)
        (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp) (Iso.hom_inv_id a_F) _)
  _ = Proj.toTwistingSheaf 𝒜 rfl ⊤
        ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩ := by
      rw [hLE]
      exact Scheme.Hom.pullbackSections_id _ _ _

/-- The assembled comparison isomorphism for the transported evaluation embedding sends
each pulled-back coordinate section to the corresponding basis section. -/
theorem alpha_section_formula {K : Type} [Field K] {e₀ : ℕ} {C_s : Scheme}
    [C_s.Over (Spec (.of K))]
    {Aobj : C_s.Modules} {F : (Spec (.of K)).Modules}
    (a_F : Proj (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) Γ(Spec (.of K), ⊤)) ≅
      F.projectiveBundle)
    (jₛ : C_s ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K))
    (αₛ : (Scheme.Modules.pullback jₛ).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K) 1) ≅ Aobj)
    (b : Module.Basis (Fin (e₀ + 1)) K Γ(Aobj, ⊤)) :
    let 𝒜_F := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) Γ(Spec (.of K), ⊤)
    let 𝒜_K := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K
    let γ := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    let c : Proj 𝒜_K ≅ Proj 𝒜_F :=
      polynomialCoefficientsProjComparison Γ(Spec (.of K), ⊤) K (Fin (e₀ + 1)) γ
    let fgrad : 𝒜_F →+*ᵍ 𝒜_K :=
      ⟨(MvPolynomial.mapEquiv (Fin (e₀ + 1)) γ).toRingHom,
        fun h => MvPolynomial.IsHomogeneous.map h γ.toRingHom⟩
    let hfgrad : HomogeneousIdeal.irrelevant 𝒜_K ≤
        HomogeneousIdeal.map fgrad (HomogeneousIdeal.irrelevant 𝒜_F) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (MvPolynomial.mapEquiv (Fin (e₀ + 1)) γ).surjective
    let haF : ∀ i : Fin (e₀ + 1), MvPolynomial.X i ∈ 𝒜_F 1 :=
      fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X _ i)
    let hcoverF : ⨆ i, Proj.basicOpen 𝒜_F (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top 𝒜_F MvPolynomial.X
        (MvPolynomial.irrelevant_eq_span_X (Fin (e₀ + 1)) Γ(Spec (.of K), ⊤)).le
    let twistIso : (Scheme.Modules.pullback c.hom).obj (Proj.twistingSheaf 𝒜_F 1) ≅
        Proj.twistingSheaf 𝒜_K 1 :=
      (Scheme.Modules.pullbackCongr
        (polynomialCoefficientsProjComparison_hom_eq Γ(Spec (.of K), ⊤) K (Fin (e₀ + 1)) γ)).app _ ≪≫
        Proj.pullbackTwistingSheafIso fgrad hfgrad (fun i => MvPolynomial.X i) haF hcoverF 1
    let O_F := (Scheme.Modules.pullback a_F.inv).obj (Proj.twistingSheaf 𝒜_F 1)
    let inner : (Scheme.Modules.pullback a_F.hom).obj O_F ≅ Proj.twistingSheaf 𝒜_F 1 :=
      (Scheme.Modules.pullbackComp a_F.hom a_F.inv).app _ ≪≫
        (Scheme.Modules.pullbackCongr (Iso.hom_inv_id a_F)).app _ ≪≫
        (Scheme.Modules.pullbackId _).app _
    let jF : C_s ⟶ F.projectiveBundle := jₛ ≫ (c ≪≫ a_F).hom
    let α : (Scheme.Modules.pullback jF).obj O_F ≅ Aobj :=
      ((Scheme.Modules.pullbackComp jₛ (c.hom ≫ a_F.hom)).app O_F).symm ≪≫
        (Scheme.Modules.pullback jₛ).mapIso
          (((Scheme.Modules.pullbackComp c.hom a_F.hom).app O_F).symm ≪≫
            (Scheme.Modules.pullback c.hom).mapIso inner ≪≫ twistIso) ≪≫
        αₛ
    (∀ a : Fin (e₀ + 1), twistIso.hom.app ⊤
        (c.hom.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜_F rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) =
        Proj.toTwistingSheaf 𝒜_K rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩) →
    (∀ a : Fin (e₀ + 1), inner.hom.app ⊤
        (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
          (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜_F rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) =
        Proj.toTwistingSheaf 𝒜_F rfl ⊤
          ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩) →
    (∀ a : Fin (e₀ + 1), αₛ.hom.app ⊤
        (jₛ.pullbackSectionsLE (Proj.twistingSheaf 𝒜_K 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜_K (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) = b a) →
    ∀ a : Fin (e₀ + 1), α.hom.app ⊤
        (jF.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
          (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜_F (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) = b a := by
  intro 𝒜_F 𝒜_K γ c fgrad hfgrad haF hcoverF twistIso O_F inner jF α htwist hinner hαₛ a
  show (((Scheme.Modules.pullbackComp jₛ (c.hom ≫ a_F.hom)).app O_F).symm ≪≫
      (Scheme.Modules.pullback jₛ).mapIso
        (((Scheme.Modules.pullbackComp c.hom a_F.hom).app O_F).symm ≪≫
          (Scheme.Modules.pullback c.hom).mapIso inner ≪≫ twistIso) ≪≫
      αₛ).hom.app ⊤ ((jₛ ≫ (c.hom ≫ a_F.hom)).pullbackSectionsLE O_F ⊤ ⊤ (by simp)
        (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜_F rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) = b a
  calc (((Scheme.Modules.pullbackComp jₛ (c.hom ≫ a_F.hom)).app O_F).symm ≪≫
        (Scheme.Modules.pullback jₛ).mapIso
          (((Scheme.Modules.pullbackComp c.hom a_F.hom).app O_F).symm ≪≫
            (Scheme.Modules.pullback c.hom).mapIso inner ≪≫ twistIso) ≪≫
        αₛ).hom.app ⊤ ((jₛ ≫ (c.hom ≫ a_F.hom)).pullbackSectionsLE O_F ⊤ ⊤ (by simp)
          (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜_F rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)))
      = αₛ.hom.app ⊤ (((Scheme.Modules.pullback jₛ).map
            ((pullbackComp c.hom a_F.hom).inv.app O_F ≫
              (Scheme.Modules.pullback c.hom).map inner.hom ≫ twistIso.hom)).app ⊤
          (((Scheme.Modules.pullbackComp jₛ (c.hom ≫ a_F.hom)).inv.app O_F).app ⊤
            ((jₛ ≫ (c.hom ≫ a_F.hom)).pullbackSectionsLE O_F ⊤ ⊤ (by simp)
              (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
                (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                  ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))) := by
        simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
  _ = αₛ.hom.app ⊤ (((Scheme.Modules.pullback jₛ).map
            ((pullbackComp c.hom a_F.hom).inv.app O_F ≫
              (Scheme.Modules.pullback c.hom).map inner.hom ≫ twistIso.hom)).app ⊤
          (jₛ.pullbackSectionsLE ((Scheme.Modules.pullback (c.hom ≫ a_F.hom)).obj O_F)
            ⊤ ⊤ (by simp)
            ((c.hom ≫ a_F.hom).pullbackSectionsLE O_F ⊤ ⊤ (by simp)
              (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
                (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                  ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))) :=
        congrArg _ (congrArg _
          (Scheme.Hom.pullbackSectionsLE_comp (c.hom ≫ a_F.hom) O_F ⊤ jₛ ⊤ (by simp) (by simp)
            (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
              (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))
  _ = αₛ.hom.app ⊤ (jₛ.pullbackSectionsLE (Proj.twistingSheaf 𝒜_K 1) ⊤ ⊤ (by simp)
          (((pullbackComp c.hom a_F.hom).inv.app O_F ≫
              (Scheme.Modules.pullback c.hom).map inner.hom ≫ twistIso.hom).app ⊤
            ((c.hom ≫ a_F.hom).pullbackSectionsLE O_F ⊤ ⊤ (by simp)
              (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
                (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                  ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))) :=
        congrArg _
          (Scheme.Hom.pullbackSectionsLE_naturality jₛ _ ⊤ ⊤ (by simp)
            ((pullbackComp c.hom a_F.hom).inv.app O_F ≫
              (Scheme.Modules.pullback c.hom).map inner.hom ≫ twistIso.hom)
            ((c.hom ≫ a_F.hom).pullbackSectionsLE O_F ⊤ ⊤ (by simp)
              (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
                (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                  ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))
  _ = αₛ.hom.app ⊤ (jₛ.pullbackSectionsLE (Proj.twistingSheaf 𝒜_K 1) ⊤ ⊤ (by simp)
          (twistIso.hom.app ⊤ (((Scheme.Modules.pullback c.hom).map inner.hom).app ⊤
            (((pullbackComp c.hom a_F.hom).inv.app O_F).app ⊤
              ((c.hom ≫ a_F.hom).pullbackSectionsLE O_F ⊤ ⊤ (by simp)
                (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
                  (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                    ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))))) := by
        simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  _ = αₛ.hom.app ⊤ (jₛ.pullbackSectionsLE (Proj.twistingSheaf 𝒜_K 1) ⊤ ⊤ (by simp)
          (twistIso.hom.app ⊤ (((Scheme.Modules.pullback c.hom).map inner.hom).app ⊤
            (c.hom.pullbackSectionsLE ((Scheme.Modules.pullback a_F.hom).obj O_F)
              ⊤ ⊤ (by simp)
              (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
                (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
                  (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                    ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))))) :=
        congrArg _ (congrArg _ (congrArg _ (congrArg _
          (Scheme.Hom.pullbackSectionsLE_comp a_F.hom O_F ⊤ c.hom ⊤ (by simp) (by simp)
            (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
              (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))))
  _ = αₛ.hom.app ⊤ (jₛ.pullbackSectionsLE (Proj.twistingSheaf 𝒜_K 1) ⊤ ⊤ (by simp)
          (twistIso.hom.app ⊤ (c.hom.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1)
            ⊤ ⊤ (by simp)
            (inner.hom.app ⊤ (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
              (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
                (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                  ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))))) :=
        congrArg _ (congrArg _ (congrArg _
          (Scheme.Hom.pullbackSectionsLE_naturality c.hom _ ⊤ ⊤ (by simp) inner.hom
            (a_F.hom.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
              (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
                (Proj.toTwistingSheaf 𝒜_F rfl ⊤
                  ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))))))
  _ = αₛ.hom.app ⊤ (jₛ.pullbackSectionsLE (Proj.twistingSheaf 𝒜_K 1) ⊤ ⊤ (by simp)
          (twistIso.hom.app ⊤ (c.hom.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1)
            ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜_F rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)))) :=
        congrArg _ (congrArg _ (congrArg _ (congrArg _ (hinner a))))
  _ = αₛ.hom.app ⊤ (jₛ.pullbackSectionsLE (Proj.twistingSheaf 𝒜_K 1) ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf 𝒜_K rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) :=
        congrArg _ (congrArg _ (htwist a))
  _ = b a := hαₛ a

/-- Transporting the complete linear series embedding along the polynomial-coefficients
comparison and the affine bundle basis comparison gives a closed immersion into the
projective bundle of `F` whose pulled-back coordinate sections are the chosen basis. -/
theorem transportedEvaluationEmbedding {K : Type} [Field K] {e₀ : ℕ} {C_s : Scheme}
    [C_s.Over (Spec (.of K))] {Aobj : C_s.Modules} {F : (Spec (.of K)).Modules}
    (a_F : Proj (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) Γ(Spec (.of K), ⊤)) ≅
      F.projectiveBundle)
    (jₛ : C_s ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K))
    (hjₛ : IsClosedImmersion jₛ)
    (αₛ : (Scheme.Modules.pullback jₛ).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K) 1) ≅ Aobj)
    (b : Module.Basis (Fin (e₀ + 1)) K Γ(Aobj, ⊤))
    (hαₛ : ∀ a : Fin (e₀ + 1), αₛ.hom.app ⊤
        (jₛ.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K)
            (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩)) = b a) :
    let 𝒜_F := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) Γ(Spec (.of K), ⊤)
    let 𝒜_K := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K
    let γ := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    let c : Proj 𝒜_K ≅ Proj 𝒜_F :=
      polynomialCoefficientsProjComparison Γ(Spec (.of K), ⊤) K (Fin (e₀ + 1)) γ
    let fgrad : 𝒜_F →+*ᵍ 𝒜_K :=
      ⟨(MvPolynomial.mapEquiv (Fin (e₀ + 1)) γ).toRingHom,
        fun h => MvPolynomial.IsHomogeneous.map h γ.toRingHom⟩
    let hfgrad : HomogeneousIdeal.irrelevant 𝒜_K ≤
        HomogeneousIdeal.map fgrad (HomogeneousIdeal.irrelevant 𝒜_F) :=
      HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (MvPolynomial.mapEquiv (Fin (e₀ + 1)) γ).surjective
    let haF : ∀ i : Fin (e₀ + 1), MvPolynomial.X i ∈ 𝒜_F 1 :=
      fun i => (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X _ i)
    let hcoverF : ⨆ i, Proj.basicOpen 𝒜_F (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top 𝒜_F MvPolynomial.X
        (MvPolynomial.irrelevant_eq_span_X (Fin (e₀ + 1)) Γ(Spec (.of K), ⊤)).le
    let twistIso : (Scheme.Modules.pullback c.hom).obj (Proj.twistingSheaf 𝒜_F 1) ≅
        Proj.twistingSheaf 𝒜_K 1 :=
      (Scheme.Modules.pullbackCongr
        (polynomialCoefficientsProjComparison_hom_eq Γ(Spec (.of K), ⊤) K (Fin (e₀ + 1)) γ)).app _ ≪≫
        Proj.pullbackTwistingSheafIso fgrad hfgrad (fun i => MvPolynomial.X i) haF hcoverF 1
    let O_F := (Scheme.Modules.pullback a_F.inv).obj (Proj.twistingSheaf 𝒜_F 1)
    let inner : (Scheme.Modules.pullback a_F.hom).obj O_F ≅ Proj.twistingSheaf 𝒜_F 1 :=
      (Scheme.Modules.pullbackComp a_F.hom a_F.inv).app _ ≪≫
        (Scheme.Modules.pullbackCongr (Iso.hom_inv_id a_F)).app _ ≪≫
        (Scheme.Modules.pullbackId _).app _
    let jF : C_s ⟶ F.projectiveBundle := jₛ ≫ (c ≪≫ a_F).hom
    let α : (Scheme.Modules.pullback jF).obj O_F ≅ Aobj :=
      ((Scheme.Modules.pullbackComp jₛ (c.hom ≫ a_F.hom)).app O_F).symm ≪≫
        (Scheme.Modules.pullback jₛ).mapIso
          (((Scheme.Modules.pullbackComp c.hom a_F.hom).app O_F).symm ≪≫
            (Scheme.Modules.pullback c.hom).mapIso inner ≪≫ twistIso) ≪≫
        αₛ
    IsClosedImmersion jF ∧
    ∃ (b' : Module.Basis (Fin (e₀ + 1)) K Γ(Aobj, ⊤))
      (α' : (Scheme.Modules.pullback jF).obj O_F ≅ Aobj),
      ∀ a : Fin (e₀ + 1), α'.hom.app ⊤
          (jF.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
            (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
              (Proj.toTwistingSheaf 𝒜_F (n := 1) (j := 1) rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) = b' a := by
  intro 𝒜_F 𝒜_K γ c fgrad hfgrad haF hcoverF twistIso O_F inner jF α
  refine ⟨?_, b, α, ?_⟩
  · haveI := hjₛ
    exact inferInstanceAs (IsClosedImmersion (jₛ ≫ (c ≪≫ a_F).hom))
  · exact alpha_section_formula a_F jₛ αₛ b
      (fun a => twistIso_section_formula e₀ γ a) (fun a => inner_section_formula e₀ a_F a) hαₛ

/-- The polarized geometric fibre of a stable genus-zero map, presented as its closed image
in a projective product and then under Segre, has Hilbert polynomials determined by the
marking number and target degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.hilbert_polynomial"]
theorem boundedPolarizationHilbertPolynomial
    (n d : ℕ) (hd : 3 ≤ 3 * d + n)
    (Y : SmoothProjectiveComplexVariety)
    (N : ℕ) (i : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (S : Over (Spec (.of ℂ)))
    (ξ : MarkedMapObject Y.structureMap S.hom n)
    (hStable : PrestableMap.IsStableMap ξ.of.obj)
    (hGenus : GenusZero ξ.of.obj.curve.toBase)
    (hDeg : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback ξ.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξ.of.obj.curve.total :=
        Limits.pullback.fst ξ.of.obj.curve.toBase s
      let f := ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap S.hom
      let H := (InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2
      letI : C_s.Over (Spec (.of K)) :=
        ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
      InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback (p_C ≫ f)).obj H) = (d : ℤ)) :
    ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ S.left),
      let C_s := Limits.pullback ξ.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξ.of.obj.curve.total :=
        Limits.pullback.fst ξ.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) :=
        ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
      let A_s := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback p_C).obj
        (stableMapPolarization ξ.of.obj.curve
          (ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap S.hom)
          ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))
      let H_s := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (p_C ≫ (ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap S.hom))).obj
          ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
      let e := 3 * d + n - 2
      let T := Spec (.of K)
      let t := s ≫ S.hom
      let u := pullback.snd ξ.of.obj.curve.toBase s
      let f_s := p_C ≫ ξ.of.obj.map ≫ pullback.fst Y.structureMap S.hom
      let F : T.Modules := (QuasicoherentSheaf.free T (Fin (e + 1))).obj
      let G : T.Modules := (QuasicoherentSheaf.free T (Fin (N + 1))).obj
      letI : F.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin (e + 1))).property
      letI : G.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin (N + 1))).property
      let b_F : Module.Basis (Fin (e + 1)) Γ(T, ⊤) Γ(F, ⊤) :=
        TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (e + 1)) (Opposite.op ⊤)
      let a_F := affineBundleBasisComparison T F _ b_F
      let 𝒜_F := MvPolynomial.homogeneousSubmodule (Fin (e + 1)) Γ(T, ⊤)
      let O_F := (Scheme.Modules.pullback a_F.inv).obj (Proj.twistingSheaf 𝒜_F 1)
      let H_N := (standardProjectiveO1 N).2
      let P : MvPolynomial (Fin 2) ℚ :=
        MvPolynomial.C (e : ℚ) * MvPolynomial.X 0 +
          MvPolynomial.C (d : ℚ) * MvPolynomial.X 1 +
          MvPolynomial.C (1 : ℚ)
      ∃ (j : C_s ⟶ F.projectiveBundle) (hj : IsClosedImmersion j)
        (hjBase : j ≫ F.projectiveBundleπ = u)
        (ρ : G.projectiveBundle ⟶ (standardProjectiveO1 N).1.left),
      IsPullback G.projectiveBundleπ ρ t (standardProjectiveO1 N).1.hom ∧
      (∃ (b : Module.Basis (Fin (e + 1)) K Γ(A_s.obj, ⊤))
        (α : (Scheme.Modules.pullback j).obj O_F ≅ A_s.obj),
        ∀ a : Fin (e + 1), α.hom.app ⊤
          (j.pullbackSectionsLE O_F ⊤ ⊤ (by simp)
            (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ (by simp)
              (Proj.toTwistingSheaf 𝒜_F (n := 1) (j := 1) rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) = b a) ∧
      ∃ (g : C_s ⟶ G.projectiveBundle) (hgBase : g ≫ G.projectiveBundleπ = u),
      g ≫ ρ = f_s ≫ i.left ∧
      Nonempty ((Scheme.Modules.pullback g).obj ((InvertibleSheaf.pullback ρ).obj H_N).obj ≅
        H_s.obj) ∧
      let graph := pullback.lift j g (hjBase.trans hgBase.symm)
      IsClosedImmersion graph ∧
      letI : IsGrothendieckProjective (C_s ↘ Spec (.of K)) :=
        ⟨⟨F, inferInstance, inferInstance, j, hj, hjBase⟩⟩
      HasBihomogeneousHilbertPolynomial K C_s
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C_s).obj A_s H_s P ∧
      let b_G : Module.Basis (Fin (N + 1)) Γ(T, ⊤) Γ(G, ⊤) :=
        TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (N + 1)) (Opposite.op ⊤)
      let tensorSections := LinearEquiv.ofBijective (RelativeSegre.sectionsTensorMap T F G ⊤)
        (RelativeSegre.sections_tensor_bijective T F G ⟨⊤, isAffineOpen_top T⟩)
      let b := (b_F.tensorProduct b_G).map tensorSections
      let a := affineBundleBasisComparison T (F ⊗ G) _ b
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (e + 1) × Fin (N + 1)) Γ(T, ⊤)
      let segre := graph ≫ (relativeSegreEmbedding T F G).val ≫ a.inv
      IsClosedImmersion segre ∧
      let O := fun m : ℕ => (Scheme.Modules.pullback segre).obj (Proj.twistingSheaf 𝒜 (m : ℤ))
      (∀ m : ℕ, Nonempty (O m ≅ bihomogeneousTwist C_s
        (InvertibleSheaf.trivial C_s).obj A_s H_s m m)) ∧
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ∃ q : ℕ,
          (∀ r : ℕ,
            @FiniteDimensional K (Scheme.Modules.Cohomology (O m) r)
              inferInstance inferInstance (Scheme.Modules.cohomologyBaseModule K C_s (O m) r)) ∧
          (∀ r : ℕ, q ≤ r → Subsingleton (Scheme.Modules.Cohomology (O m) r)) ∧
          ((((e + d) * m + 1 : ℕ) : ℤ) = Scheme.Modules.eulerCharBelow K C_s (O m) q) := by
  intro K _ _ s
  have he0 : (3 * (d : ℤ) + (n : ℤ) - 2).toNat = 3 * d + n - 2 := by omega
  change let C_s := Limits.pullback ξ.of.obj.curve.toBase s
      let p_C : C_s ⟶ ξ.of.obj.curve.total :=
        Limits.pullback.fst ξ.of.obj.curve.toBase s
      letI : C_s.Over (Spec (.of K)) :=
        ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
      let A_s := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback p_C).obj
        (stableMapPolarization ξ.of.obj.curve
          (ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap S.hom)
          ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))
      let H_s := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (p_C ≫ (ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap S.hom))).obj
          ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
      let e := 3 * d + n - 2
      let T := Spec (.of K)
      let t := s ≫ S.hom
      let u := pullback.snd ξ.of.obj.curve.toBase s
      let f_s := p_C ≫ ξ.of.obj.map ≫ pullback.fst Y.structureMap S.hom
      let F : T.Modules := (QuasicoherentSheaf.free T (Fin (e + 1))).obj
      let G : T.Modules := (QuasicoherentSheaf.free T (Fin (N + 1))).obj
      letI : F.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin (e + 1))).property
      letI : G.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin (N + 1))).property
      let b_F : Module.Basis (Fin (e + 1)) Γ(T, ⊤) Γ(F, ⊤) :=
        TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (e + 1)) (Opposite.op ⊤)
      let a_F := affineBundleBasisComparison T F _ b_F
      let 𝒜_F := MvPolynomial.homogeneousSubmodule (Fin (e + 1)) Γ(T, ⊤)
      let O_F := (Scheme.Modules.pullback a_F.inv).obj (Proj.twistingSheaf 𝒜_F 1)
      let H_N := (standardProjectiveO1 N).2
      let P : MvPolynomial (Fin 2) ℚ :=
        MvPolynomial.C (e : ℚ) * MvPolynomial.X 0 +
          MvPolynomial.C (d : ℚ) * MvPolynomial.X 1 +
          MvPolynomial.C (1 : ℚ)
      ∃ (j : C_s ⟶ F.projectiveBundle) (hj : IsClosedImmersion j)
        (hjBase : j ≫ F.projectiveBundleπ = u)
        (ρ : G.projectiveBundle ⟶ (standardProjectiveO1 N).1.left),
      IsPullback G.projectiveBundleπ ρ t (standardProjectiveO1 N).1.hom ∧
      (∃ (b : Module.Basis (Fin (e + 1)) K Γ(A_s.obj, ⊤))
        (α : (Scheme.Modules.pullback j).obj O_F ≅ A_s.obj),
        ∀ a : Fin (e + 1), α.hom.app ⊤
          (j.pullbackSectionsLE O_F ⊤ ⊤ j.preimage_top.ge
            (a_F.inv.pullbackSectionsLE (Proj.twistingSheaf 𝒜_F 1) ⊤ ⊤ a_F.inv.preimage_top.ge
              (Proj.toTwistingSheaf 𝒜_F (n := 1) (j := 1) rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X _ a⟩))) = b a) ∧
      ∃ (g : C_s ⟶ G.projectiveBundle) (hgBase : g ≫ G.projectiveBundleπ = u),
      g ≫ ρ = f_s ≫ i.left ∧
      Nonempty ((Scheme.Modules.pullback g).obj ((InvertibleSheaf.pullback ρ).obj H_N).obj ≅
        H_s.obj) ∧
      let graph := pullback.lift j g (hjBase.trans hgBase.symm)
      IsClosedImmersion graph ∧
      letI : IsGrothendieckProjective (C_s ↘ Spec (.of K)) :=
        ⟨⟨F, inferInstance, inferInstance, j, hj, hjBase⟩⟩
      HasBihomogeneousHilbertPolynomial K C_s
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C_s).obj A_s H_s P ∧
      let b_G : Module.Basis (Fin (N + 1)) Γ(T, ⊤) Γ(G, ⊤) :=
        TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (N + 1)) (Opposite.op ⊤)
      let tensorSections := LinearEquiv.ofBijective (RelativeSegre.sectionsTensorMap T F G ⊤)
        (RelativeSegre.sections_tensor_bijective T F G ⟨⊤, isAffineOpen_top T⟩)
      let b := (b_F.tensorProduct b_G).map tensorSections
      let a := affineBundleBasisComparison T (F ⊗ G) _ b
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (e + 1) × Fin (N + 1)) Γ(T, ⊤)
      let segre := graph ≫ (relativeSegreEmbedding T F G).val ≫ a.inv
      IsClosedImmersion segre ∧
      let O := fun m : ℕ => (Scheme.Modules.pullback segre).obj (Proj.twistingSheaf 𝒜 (m : ℤ))
      (∀ m : ℕ, Nonempty (O m ≅ bihomogeneousTwist C_s
        (InvertibleSheaf.trivial C_s).obj A_s H_s m m)) ∧
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ∃ q : ℕ,
          (∀ r : ℕ,
            @FiniteDimensional K (Scheme.Modules.Cohomology (O m) r)
              inferInstance inferInstance (Scheme.Modules.cohomologyBaseModule K C_s (O m) r)) ∧
          (∀ r : ℕ, q ≤ r → Subsingleton (Scheme.Modules.Cohomology (O m) r)) ∧
          ((((e + d) * m + 1 : ℕ) : ℤ) = Scheme.Modules.eulerCharBelow K C_s (O m) q)
  rw [← he0]
  let e₀ : ℕ := (3 * (d : ℤ) + (n : ℤ) - 2).toNat
  let C_s := Limits.pullback ξ.of.obj.curve.toBase s
  let p_C : C_s ⟶ ξ.of.obj.curve.total := Limits.pullback.fst ξ.of.obj.curve.toBase s
  letI : C_s.Over (Spec (.of K)) := ⟨Limits.pullback.snd ξ.of.obj.curve.toBase s⟩
  let A_s := (InvertibleSheaf.pullback p_C).obj
    (stableMapPolarization ξ.of.obj.curve
      (ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap S.hom)
      ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2))
  let H_s := (InvertibleSheaf.pullback
    (p_C ≫ (ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap S.hom))).obj
    ((InvertibleSheaf.pullback i.left).obj (standardProjectiveO1 N).2)
  let T : Scheme := Spec (.of K)
  let F : T.Modules := (QuasicoherentSheaf.free T (Fin (e₀ + 1))).obj
  letI : F.IsQuasicoherent := (QuasicoherentSheaf.free T (Fin (e₀ + 1))).property
  let b_F : Module.Basis (Fin (e₀ + 1)) Γ(T, ⊤) Γ(F, ⊤) :=
    TauCeti.SheafOfModules.freeBasis (R := T.sheaf) (Fin (e₀ + 1)) (Opposite.op ⊤)
  let a_F := affineBundleBasisComparison T F _ b_F
  let 𝒜_F := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) Γ(T, ⊤)
  let O_F := (Scheme.Modules.pullback a_F.inv).obj (Proj.twistingSheaf 𝒜_F 1)
  have hι : i.left ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℂ
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ 0))) = Y.structureMap := by
    have hStd : (standardProjectiveO1 N).1.hom =
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
      relativeProjOverComplex_hom _ _
    have hw : i.left ≫ (standardProjectiveO1 N).1.hom = Y.structureMap := i.w
    rw [hStd, Proj.toSpecCoeff_def] at hw
    exact hw
  haveI hιinst : IsClosedImmersion
      (i.left : Y.scheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)) :=
    inferInstanceAs (IsClosedImmersion i.left)
  have hRankVery := @stableMapPolarization_fiberRankAndVeryAmple Y N i.left hιinst hι
    S.left S.hom n ξ hStable (d : ℤ) (Int.natCast_nonneg d) (by omega) hDeg
  obtain ⟨_, hRank, hVery⟩ := hRankVery K s
  haveI : Module.Finite K Γ(A_s.obj, ⊤) := Module.finite_of_finrank_eq_succ hRank
  let b := Module.finBasisOfFinrankEq K Γ(A_s.obj, ⊤) hRank
  obtain ⟨jₛ, hjₛ, hjₛbase, αₛ, hαₛ⟩ :=
    veryAmple_basisCompleteLinearSeries (K := K) (X := C_s) A_s e₀ hRank hVery b
  let ξ' : ObjectProperty.FullSubcategory
      ((Stack.stableMapObjectProperty Y.structureMap n).prop
        (LocallyDiscrete.mk (Opposite.op S))) := ⟨ξ, hStable⟩
  have hfibre := boundedPolarizationEmbedding_fibreSegre n (d : ℤ) Y N i S ξ'
    (fun K' _ _ s' => hDeg K' s') (Int.natCast_nonneg d) (by omega) K inferInstance
    inferInstance s b jₛ hjₛ hjₛbase αₛ hαₛ
  obtain ⟨hjF, ρ, g, hgBase, hρ, hgρ, hgiso, hgraph, hbihomo, hsegreclosed,
    hsegretwist, hM⟩ := hfibre
  let 𝒜_K := MvPolynomial.homogeneousSubmodule (Fin (e₀ + 1)) K
  let γ := (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
  let c : Proj 𝒜_K ≅ Proj 𝒜_F :=
    polynomialCoefficientsProjComparison Γ(T, ⊤) K (Fin (e₀ + 1)) γ
  let jF : C_s ⟶ F.projectiveBundle := jₛ ≫ (c ≪≫ a_F).hom
  obtain ⟨hjFclosed, b', α, hα⟩ :=
    transportedEvaluationEmbedding a_F jₛ hjₛ αₛ b hαₛ
  refine ⟨jF, hjFclosed, hjF, ρ, hρ, ⟨b', α, hα⟩, g, hgBase, ?_, hgiso, hgraph,
    ?_, hsegreclosed, hsegretwist, ?_⟩
  · show g ≫ ρ =
      (p_C ≫ ξ.of.obj.map ≫ Limits.pullback.fst Y.structureMap S.hom) ≫ i.left
    rw [hgρ]
    simp only [Category.assoc] <;> rfl
  · have hcast_e : (((3 * (d : ℤ) + (n : ℤ) - 2).toNat : ℚ)) =
        ((3 * (d : ℤ) + (n : ℤ) - 2 : ℤ) : ℚ) := by
      have h1 : (((3 * (d : ℤ) + (n : ℤ) - 2).toNat : ℤ)) =
          3 * (d : ℤ) + (n : ℤ) - 2 :=
        Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    haveI : IsGrothendieckProjective (C_s ↘ Spec (.of K)) :=
      ⟨⟨F, inferInstance, inferInstance, jF, hjFclosed, hjF⟩⟩
    convert hbihomo using 2
    rw [hcast_e, Int.cast_natCast]
  · obtain ⟨M, hM⟩ := hM
    refine ⟨M, fun m hm => ?_⟩
    obtain ⟨q, hfin, hvan, heuler⟩ := hM m hm
    refine ⟨q, hfin, hvan, ?_⟩
    have hval : ((((3 * (d : ℤ) + (n : ℤ) - 2).toNat + d) * m + 1 : ℕ) : ℤ) =
        (3 * (d : ℤ) + (n : ℤ) - 2 + (d : ℤ)) * (m : ℤ) + 1 := by
      rw [he0]
      push_cast [Nat.cast_sub (show 2 ≤ 3 * d + n by omega)]
      ring
    rw [hval]
    exact heuler.symm

end HodgeAtoms
