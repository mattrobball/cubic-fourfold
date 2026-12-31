module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.ProjectiveHyperplane_public.projectiveHyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.CoordinateSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.affine_o1_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.disjoint_union_ideal
import StacksFrontier.AlgebraicGeometry.ProjQuotientChartIdeal.Basic
import StacksFrontier.AlgebraicGeometry.HomogeneousAwayMapCriteria.Basic
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import Mathlib.Basic.Complex.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section.zero_scheme_eq_zero_ideal_sheaf
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.ZeroSchemeIdeal

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

attribute [local instance] MvPolynomial.gradedAlgebra


namespace HodgeAtoms.Stack

/-- The pullback of the hyperplane section along the hyperplane inclusion is
zero: under the pullback-twisting isomorphism it is the twisting section of
the image of `F` in the quotient ring, which is zero. -/
theorem pullback_toTwistingSheaf_projectiveHyperplane (r : ℕ)
    (F : MvPolynomial (Fin (r + 1)) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ 1) :
    ((Scheme.Modules.pullbackPushforwardAdjunction
        (projectiveHyperplane ℂ r F hF hhom).1).unit.app
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) 1)).app ⊤
        (Proj.toTwistingSheaf _ rfl ⊤ ⟨F, hhom⟩) = 0 := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin (r + 1)) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ
  letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
  let I : Ideal (MvPolynomial (Fin (r + 1)) ℂ) := Ideal.span {F}
  have hI : Ideal.IsHomogeneous 𝒜 I :=
    Ideal.homogeneous_span 𝒜 {F} (fun x hx => ⟨1, by
      rw [Set.mem_singleton_iff.mp hx]; exact hhom⟩)
  let ℬ : ℕ → Submodule ℂ ((MvPolynomial (Fin (r + 1)) ℂ) ⧸ I) :=
    fun n => TauCeti.GradedAlgebra.quotientPiece 𝒜 I n
  letI : GradedRing ℬ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  let q := Ideal.Quotient.mkₐ ℂ I
  let f : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := q.toRingHom
      map_mem := by
        intro i x hx
        change q.toLinearMap x ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I i
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).2 ⟨x, hx, rfl⟩ }
  have hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
    show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, hq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
    rw [← hq]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  have hEq : (projectiveHyperplane ℂ r F hF hhom).1 = Proj.map f hf := rfl
  rw [hEq, ← Scheme.Hom.pullbackSections_apply, ← Scheme.Hom.pullbackSectionsLE_top]
  have hiso := pullbackTwistingSheafIso_hom_app_toTwistingSheaf_top f hf MvPolynomial.X
    (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
    (Proj.iSup_basicOpen_X_eq_top ℂ (Fin (r + 1))) ⟨F, hhom⟩
  have hfF : (⟨f (↑⟨F, hhom⟩ : 𝒜 1), Graded.map_mem f hhom⟩ : ℬ 1) = 0 := by
    apply Subtype.ext
    show f.toRingHom F = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)
  rw [hfF] at hiso
  have hz : Proj.toTwistingSheaf ℬ rfl ⊤ (0 : ℬ 1) = 0 := by
    apply Proj.twistingSheaf.ext
    intro y
    rw [Proj.toTwistingSheaf_apply_apply]
    exact Localization.mk_zero _
  rw [hz] at hiso
  have h2 := congrArg
    ((Proj.pullbackTwistingSheafIso f hf MvPolynomial.X
      (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
      (Proj.iSup_basicOpen_X_eq_top ℂ (Fin (r + 1))) 1).inv.app ⊤) hiso
  have h4 : (Proj.pullbackTwistingSheafIso f hf MvPolynomial.X
        (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
        (Proj.iSup_basicOpen_X_eq_top ℂ (Fin (r + 1))) 1).inv.app ⊤
        ((Proj.pullbackTwistingSheafIso f hf MvPolynomial.X
          (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
          (Proj.iSup_basicOpen_X_eq_top ℂ (Fin (r + 1))) 1).hom.app ⊤
          ((Proj.map f hf).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩))) =
      (Proj.map f hf).pullbackSectionsLE (Proj.twistingSheaf 𝒜 1) ⊤ ⊤ (by simp)
        (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩) := by
    simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  rw [h4, map_zero] at h2
  exact h2


/-- The zero-scheme ideal of a section of an invertible sheaf on an affine open is generated by
the values of all functionals. -/
theorem sectionZeroSchemeIdeal_ideal {X : Scheme.{0}} (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) (U : X.affineOpens) :
    (HodgeAtoms.sectionZeroSchemeIdeal X L.obj s).ideal U =
      Ideal.span (Set.range fun φ : Module.Dual Γ(X, U.1) Γ(L.obj, U.1) =>
        φ (L.obj.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op s)) := by
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj
      X.ringCatSheaf.property L.obj :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry
      X.presheaf X.ringCatSheaf.property L.obj
      (HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible L)
  have hset : ∀ V : X.affineOpens,
      (Set.range fun φ : Module.Dual Γ(X, V.1) Γ(L.obj, V.1) =>
        φ (L.obj.presheaf.map (homOfLE (show V.1 ≤ ⊤ from le_top)).op s)) =
      {a : Γ(X, V.1) | ∃ φ : Γ(L.obj, V.1) →ₗ[Γ(X, V.1)] Γ(X, V.1),
        a = φ (L.obj.presheaf.map (homOfLE le_top).op s)} := by
    intro V
    ext a
    exact ⟨fun ⟨φ, h⟩ => ⟨φ, h.symm⟩, fun ⟨φ, h⟩ => ⟨φ, h.symm⟩⟩
  have h : HodgeAtoms.sectionZeroSchemeIdeal X L.obj s = Stacks.Divisors.zeroScheme X L.obj s := by
    rw [HodgeAtoms.sectionZeroSchemeIdeal_def]
    exact congrArg Scheme.IdealSheafData.ofIdeals (funext fun V => congrArg Ideal.span (hset V))
  rw [h, Stacks.Divisors.zeroScheme_ideal, hset]

/-- The two zero-scheme ideals of a section of an invertible sheaf agree. -/
theorem sectionZeroSchemeIdeal_eq_zeroIdealSheaf {X : Scheme.{0}} (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) :
    HodgeAtoms.sectionZeroSchemeIdeal X L.obj s = L.zeroIdealSheaf s := by
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj
      X.ringCatSheaf.property L.obj :=
    Stacks.SheafOfModules.IsInvertible.toAlgebraicGeometry
      X.presheaf X.ringCatSheaf.property L.obj
      (HodgeAtoms.BlowupCoefficientRings.invertibleSheafStacksIsInvertible L)
  refine Eq.trans ?_ (HodgeAtoms.zeroScheme_eq_zeroIdealSheaf L.obj L (Iso.refl _) s)
  apply Scheme.IdealSheafData.ext
  funext U
  rw [sectionZeroSchemeIdeal_ideal, Stacks.Divisors.zeroScheme_ideal]
  congr 1
  ext a
  exact ⟨fun ⟨φ, h⟩ => ⟨φ, h.symm⟩, fun ⟨φ, h⟩ => ⟨φ, h.symm⟩⟩

/-- The zero-scheme ideal commutes with pullback of the section. -/
theorem sectionZeroSchemeIdeal_pullbackSections {X Y : Scheme.{0}} (L : InvertibleSheaf X)
    (f : Y ⟶ X) (s : Γ(L.obj, ⊤)) :
    HodgeAtoms.sectionZeroSchemeIdeal Y ((InvertibleSheaf.pullback f).obj L).obj
        (f.pullbackSections L.obj ⊤ s) =
      (HodgeAtoms.sectionZeroSchemeIdeal X L.obj s).comap f := by
  exact (sectionZeroSchemeIdeal_eq_zeroIdealSheaf ((InvertibleSheaf.pullback f).obj L)
    (f.pullbackSections L.obj ⊤ s)).trans ((L.zeroIdealSheaf_pullbackSections f s).trans
      (congrArg (fun I => I.comap f) (sectionZeroSchemeIdeal_eq_zeroIdealSheaf L s).symm))

/-- The kernel ideal of the hyperplane inclusion is the zero-scheme ideal of
the hyperplane section. The inclusion has zero pullback section, giving one
inclusion; the other is checked on the standard charts, where both ideals are
generated by `F / X_l`. -/
theorem ker_projectiveHyperplane (r : ℕ)
    (F : MvPolynomial (Fin (r + 1)) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ 1) :
    (projectiveHyperplane ℂ r F hF hhom).1.ker =
      HodgeAtoms.sectionZeroSchemeIdeal _
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) 1)
        (Proj.toTwistingSheaf _ rfl ⊤ ⟨F, hhom⟩) := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin (r + 1)) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ
  letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
  let I : Ideal (MvPolynomial (Fin (r + 1)) ℂ) := Ideal.span {F}
  have hI : Ideal.IsHomogeneous 𝒜 I :=
    Ideal.homogeneous_span 𝒜 {F} (fun x hx => ⟨1, by
      rw [Set.mem_singleton_iff.mp hx]; exact hhom⟩)
  let ℬ : ℕ → Submodule ℂ ((MvPolynomial (Fin (r + 1)) ℂ) ⧸ I) :=
    fun n => TauCeti.GradedAlgebra.quotientPiece 𝒜 I n
  letI : GradedRing ℬ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  let q := Ideal.Quotient.mkₐ ℂ I
  let f : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := q.toRingHom
      map_mem := by
        intro i x hx
        change q.toLinearMap x ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I i
        exact (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).2 ⟨x, hx, rfl⟩ }
  have hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f := by
    show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, hq⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).1 hy
    rw [← hq]
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  have hEq : (projectiveHyperplane ℂ r F hF hhom).1 = Proj.map f hf := rfl
  have h𝒯inv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj 𝒜)
      (Proj.twistingSheaf 𝒜 1) :=
    inferInstanceAs (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ))
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) 1))
  have hInv : ∀ x : Proj 𝒜, ∃ U : (Proj 𝒜).affineOpens, x ∈ U.1 ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.1.ι).obj
          (Proj.twistingSheaf 𝒜 1) ≅
        SheafOfModules.unit U.1.toScheme.ringCatSheaf) := by
    intro x
    obtain ⟨ι, W, hW, hTriv⟩ :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp h𝒯inv
    have hxCover : x ∈ ⨆ i, W i := by
      rw [hW]
      exact TopologicalSpace.Opens.mem_top x
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxCover
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
      (Proj 𝒜).isBasis_affineOpens.exists_subset_of_mem_open hxi (W i).2
    let U : (Proj 𝒜).affineOpens := ⟨V, hV⟩
    have hRange : Set.range (U.1.ι : (U : Scheme) ⟶ Proj 𝒜) ⊆
        Set.range ((W i).ι : (W i : Scheme) ⟶ Proj 𝒜) := by
      rintro y ⟨z, rfl⟩
      exact ⟨⟨z.1, hVW z.2⟩, rfl⟩
    let k : (U : Scheme) ⟶ (W i : Scheme) :=
      IsOpenImmersion.lift (W i).ι U.1.ι hRange
    have hComp : k ≫ (W i).ι = U.1.ι :=
      IsOpenImmersion.lift_fac (W i).ι U.1.ι hRange
    have hTrivialization :
        SheafOfModules.unit U.1.toScheme.ringCatSheaf ≅
          (Scheme.Modules.restrictFunctor U.1.ι).obj (Proj.twistingSheaf 𝒜 1) := by
      exact (Scheme.Modules.restrictUnitIso k).symm ≪≫
        ((Scheme.Modules.restrictFunctor k).mapIso (hTriv i).some) ≪≫
          (((Scheme.Modules.restrictFunctorComp k (W i).ι).app _).symm) ≪≫
            ((Scheme.Modules.restrictFunctorCongr hComp).app _)
    exact ⟨U, hxV, ⟨hTrivialization.symm⟩⟩
  have hIsec : ∀ U : (Proj 𝒜).affineOpens,
      (HodgeAtoms.sectionZeroSchemeIdeal _ (Proj.twistingSheaf 𝒜 1)
          (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩)).ideal U =
        Ideal.span (Set.range fun φ : Module.Dual Γ(Proj 𝒜, U.1)
            Γ((Proj.twistingSheaf 𝒜 1), U.1) =>
          φ ((Proj.twistingSheaf 𝒜 1).presheaf.map
            (homOfLE (show U.1 ≤ ⊤ from le_top)).op
            (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩))) := by
    exact fun U => sectionZeroSchemeIdeal_ideal
      (⟨Proj.twistingSheaf 𝒜 1, h𝒯inv⟩ : InvertibleSheaf (Proj 𝒜)) _ U
  apply le_antisymm
  · -- `ker incl ≤ sectionZero`: check on the standard charts.
    rw [← Scheme.IdealSheafData.ker_subschemeι (HodgeAtoms.sectionZeroSchemeIdeal
      (Proj 𝒜) (Proj.twistingSheaf 𝒜 1) (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩))]
    haveI : IsClosedImmersion (projectiveHyperplane ℂ r F hF hhom).1 :=
      (projectiveHyperplane ℂ r F hF hhom).2
    apply Stacks.ProjQuotientChartIdeal.ker_le_ker_of_app_awayMk 𝒜 _ _
      MvPolynomial.X (fun _ => 1) (fun i => MvPolynomial.X_mem_homogeneousSubmodule i)
      (fun _ => one_pos) (Proj.iSup_basicOpen_X_eq_top ℂ (Fin (r + 1)))
    intro l z hz
    rw [hEq] at hz
    obtain ⟨n, a, ha, rfl⟩ :=
      HomogeneousLocalization.Away.mk_surjective 𝒜
        (MvPolynomial.X_mem_homogeneousSubmodule l) z
    have hzker : HomogeneousLocalization.Away.mk 𝒜
          (MvPolynomial.X_mem_homogeneousSubmodule l) n a ha ∈
        RingHom.ker (HomogeneousLocalization.Away.map f (MvPolynomial.X l)) :=
      (Stacks.ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff f hf
        (MvPolynomial.X_mem_homogeneousSubmodule l) one_pos _).mp
        (RingHom.mem_ker.mpr hz)
    obtain ⟨k, hk⟩ := (Stacks.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff
      f (MvPolynomial.X_mem_homogeneousSubmodule l) n a ha).mp hzker
    have hk' : (MvPolynomial.X l) ^ (k + 1) * a ∈ Ideal.span {F} := by
      have hmem : (MvPolynomial.X l) ^ k * a ∈ Ideal.span {F} := by
        rw [RingHom.mem_ker] at hk
        exact Ideal.Quotient.eq_zero_iff_mem.mp hk
      have hmul : (MvPolynomial.X l) ^ (k + 1) * a =
          (MvPolynomial.X l) * ((MvPolynomial.X l) ^ k * a) := by ring
      rw [hmul]
      exact Ideal.mul_mem_left _ _ hmem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hk'
    have hFhom : F.IsHomogeneous 1 := hhom
    have haHom : a.IsHomogeneous n := by
      rw [smul_eq_mul, mul_one] at ha
      exact ha
    have hb' : MvPolynomial.homogeneousComponent (n + k) b * F =
        (MvPolynomial.X l) ^ (k + 1) * a := by
      have hcomp : MvPolynomial.homogeneousComponent (n + k + 1) (b * F) =
          MvPolynomial.homogeneousComponent (n + k) b * F := by
        rw [hFhom.homogeneousComponent_mul_right b (n + k + 1), if_pos (by omega)]
        exact rfl
      have hcomp2 : MvPolynomial.homogeneousComponent (n + k + 1)
            ((MvPolynomial.X l) ^ (k + 1) * a) =
          (MvPolynomial.X l) ^ (k + 1) * a := by
        apply MvPolynomial.homogeneousComponent_eq_self
        have h1 : ((MvPolynomial.X l : MvPolynomial (Fin (r + 1)) ℂ) ^ (k + 1)).IsHomogeneous (k + 1) := by
          simpa using (MvPolynomial.isHomogeneous_X (σ := Fin (r + 1)) (R := ℂ) l).pow (k + 1)
        have h2 := h1.mul haHom
        rwa [add_comm (k + 1) n] at h2
      rw [← hcomp, ← hcomp2, mul_comm b F, hb]
    have hcoord : Proj.polynomialCoordinateSection (Proj.basicOpen 𝒜 (MvPolynomial.X l)) l =
        Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X l)
          (MvPolynomial.X_mem_homogeneousSubmodule l)
          (Proj.basicOpen 𝒜 (MvPolynomial.X l)) le_rfl := by
      rw [Proj.polynomialCoordinateSection_def]
      exact Proj.twistingSheaf.toTwistingSheaf_eq_chartGenerator_one (MvPolynomial.X l)
        (MvPolynomial.X_mem_homogeneousSubmodule l)
        (Proj.basicOpen 𝒜 (MvPolynomial.X l)) le_rfl
    have htF : (Proj.twistingSheaf 𝒜 1).presheaf.map
          (homOfLE (show Proj.basicOpen 𝒜 (MvPolynomial.X l) ≤ ⊤ from le_top)).op
          (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩) =
        (Proj.awayToSection 𝒜 (MvPolynomial.X l))
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule l)
              1 F (by rw [smul_eq_mul, mul_one]; exact hhom)) •
          Proj.polynomialCoordinateSection (Proj.basicOpen 𝒜 (MvPolynomial.X l)) l := by
      rw [Proj.res_toTwistingSheaf,
        Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator 1 ⟨F, hhom⟩
          (MvPolynomial.X_mem_homogeneousSubmodule l), hcoord]
      exact rfl
    have hspan : Ideal.span (Set.range fun φ : Module.Dual
          Γ(Proj 𝒜, Proj.basicOpen 𝒜 (MvPolynomial.X l))
          Γ((Proj.twistingSheaf 𝒜 1), Proj.basicOpen 𝒜 (MvPolynomial.X l)) =>
        φ ((Proj.twistingSheaf 𝒜 1).presheaf.map
          (homOfLE (show Proj.basicOpen 𝒜 (MvPolynomial.X l) ≤ ⊤ from le_top)).op
          (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩))) =
        Ideal.span {(Proj.awayToSection 𝒜 (MvPolynomial.X l)
          (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule l)
            1 F (by rw [smul_eq_mul, mul_one]; exact hhom)))} := by
      apply le_antisymm
      · apply Ideal.span_le.mpr
        rintro _ ⟨φ, rfl⟩
        rw [htF]
        dsimp only
        rw [map_smul,
          smul_eq_mul ((Proj.awayToSection 𝒜 (MvPolynomial.X l))
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule l)
              1 F (by rw [smul_eq_mul, mul_one]; exact hhom)))
            (φ (Proj.polynomialCoordinateSection (Proj.basicOpen 𝒜 (MvPolynomial.X l)) l)),
          mul_comm ((Proj.awayToSection 𝒜 (MvPolynomial.X l))
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule l)
              1 F (by rw [smul_eq_mul, mul_one]; exact hhom)))]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · rw [Ideal.span_singleton_le_iff_mem]
        refine Ideal.subset_span ⟨(Proj.twistingSheaf.chartSectionsLinearEquiv 1
          (MvPolynomial.X l) (MvPolynomial.X_mem_homogeneousSubmodule l)
          (Proj.basicOpen 𝒜 (MvPolynomial.X l)) le_rfl).symm.toLinearMap, ?_⟩
        have hφe : (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X l)
              (MvPolynomial.X_mem_homogeneousSubmodule l)
              (Proj.basicOpen 𝒜 (MvPolynomial.X l)) le_rfl).symm
            (Proj.polynomialCoordinateSection (Proj.basicOpen 𝒜 (MvPolynomial.X l)) l) = 1 := by
          rw [LinearEquiv.symm_apply_eq, Proj.twistingSheaf.chartSectionsLinearEquiv_one, hcoord]
        simp only [LinearEquiv.coe_toLinearMap]
        rw [htF, map_smul, hφe,
          smul_eq_mul (Proj.awayToSection 𝒜 (MvPolynomial.X l)
            (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule l)
              1 F (by rw [smul_eq_mul, mul_one]; exact hhom))) (1 : Γ(Proj 𝒜,
                Proj.basicOpen 𝒜 (MvPolynomial.X l))), mul_one]
    have hAwayEq : HomogeneousLocalization.Away.mk 𝒜
          (MvPolynomial.X_mem_homogeneousSubmodule l) n a ha =
        HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule l)
            1 F (by rw [smul_eq_mul, mul_one]; exact hhom) *
          HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule l) (n + k)
            (MvPolynomial.homogeneousComponent (n + k) b)
            (by rw [smul_eq_mul, mul_one]; exact MvPolynomial.homogeneousComponent_mem _ _) := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk,
        HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.val_mk,
        Localization.mk_mul]
      apply Localization.mk_eq_mk_iff.mpr
      apply Localization.r_of_eq
      dsimp only
      simp only [Submonoid.coe_mul]
      rw [← pow_add, show 1 + (n + k) = n + (k + 1) from by omega, pow_add,
        mul_comm F (MvPolynomial.homogeneousComponent (n + k) b), hb']
      ring
    have hker := Scheme.Hom.ker_apply
      (HodgeAtoms.sectionZeroSchemeIdeal (Proj 𝒜) (Proj.twistingSheaf 𝒜 1)
        (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩)).subschemeι
      ⟨Proj.basicOpen 𝒜 (MvPolynomial.X l),
        Proj.isAffineOpen_basicOpen 𝒜 _ (MvPolynomial.X_mem_homogeneousSubmodule l) one_pos⟩
    rw [← RingHom.mem_ker, ← hker, Scheme.IdealSheafData.ker_subschemeι]
    rw [hIsec]
    rw [hspan, hAwayEq, map_mul,
      mul_comm ((Proj.awayToSection 𝒜 (MvPolynomial.X l))
        (HomogeneousLocalization.Away.mk 𝒜 (MvPolynomial.X_mem_homogeneousSubmodule l)
          1 F (by rw [smul_eq_mul, mul_one]; exact hhom)))]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · -- `sectionZero ≤ ker incl`: the pullback section vanishes along `incl`.
    exact («ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_restriction_section.zero_scheme_pullback.pullback_section_ideal_kernel»
      (Proj 𝒜) (Proj.twistingSheaf 𝒜 1) hInv
      (Proj.toTwistingSheaf 𝒜 rfl ⊤ ⟨F, hhom⟩) _ (projectiveHyperplane ℂ r F hF hhom).1
      _ hIsec).mp (pullback_toTwistingSheaf_projectiveHyperplane r F hF hhom)

end HodgeAtoms.Stack
