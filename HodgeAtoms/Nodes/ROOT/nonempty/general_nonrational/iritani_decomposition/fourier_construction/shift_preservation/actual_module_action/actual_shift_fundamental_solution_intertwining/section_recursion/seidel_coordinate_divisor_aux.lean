module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_chart
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.chart_map
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.CoordinateChange
public import TauCeti.AlgebraicGeometry.Modules.Gluing
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection_chart
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
public import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
public import Hironaka.Algebra.Proj.Dehomogenize
public import StacksFrontier.AlgebraicGeometry.Chow.AffineBundleInjective.AffineLineFibreStalk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value.zero.lift.api
import StacksFrontier.AlgebraicGeometry.ModuleLimits.MapDescentGlue

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicGeometry.ComplexProjectiveSpace
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

open SeidelVarietyHelpers

local notation "S" => Spec (CommRingCat.of ℂ)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Rescaling homogeneous coordinates by a cross-multiplication identity does not change
the complex point represented. -/
theorem sdcd_vectorToComplexPoint_eq_of_forall_mul {n : ℕ} {u u' : CoordinateSpace n}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (i : Fin (n + 1)) (hi : u i ≠ 0)
    (h : ∀ j, u' j * u i = u j * u' i) :
    vectorToComplexPoint (n := n) u hu = vectorToComplexPoint (n := n) u' hu' := by
  have hi' : u' i ≠ 0 := by
    by_contra hi0
    apply hu'
    funext j
    have hj := h j
    rw [hi0, mul_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_right hi
  have heq : u' = (u' i / u i) • u := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    exact (h j).trans (mul_comm _ _)
  obtain ⟨a, ha0, heq'⟩ : ∃ a : ℂ, a ≠ 0 ∧ u' = a • u :=
    ⟨u' i / u i, div_ne_zero hi' hi, heq⟩
  subst heq'
  exact (vectorToComplexPoint_smul u hu a ha0).symm

/-- Evaluation of the degree-zero localization away from `X_i` at a coordinate vector
with `i`-th coordinate nonzero. -/
noncomputable def sdcdAwayEval {n : ℕ} (u : Fin (n + 1) → ℂ) (i : Fin (n + 1))
    (hi : u i ≠ 0) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      (MvPolynomial.X i) →+* ℂ :=
  (IsLocalization.Away.lift (g := MvPolynomial.eval u) (MvPolynomial.X i) (by
    rw [isUnit_iff_ne_zero]
    simp [hi])).comp (algebraMap
      (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X i))
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ)))

/-- The chart point of `ℙⁿ` defined by homogeneous coordinates lies in the `j`-th
standard basic open exactly when the `j`-th coordinate is nonzero. -/
theorem sdcd_chart_mem_basicOpen_iff {n : ℕ} (u : Fin (n + 1) → ℂ) (i j : Fin (n + 1))
    (hi : u i ≠ 0) :
    (Spec.map (CommRingCat.ofHom (sdcdAwayEval u i hi)) ≫
      Proj.awayι _ (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ i))
        one_pos) (default : S) ∈
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X j) ↔
    u j ≠ 0 := by
  have hφ : sdcdAwayEval u i hi (TauCeti.MvPolynomial.awayXRatio i j) =
      u j * (u i)⁻¹ := by
    rw [sdcdAwayEval, RingHom.comp_apply, TauCeti.MvPolynomial.val_awayXRatio, map_mul]
    simp [IsLocalization.Away.lift, IsLocalization.lift_eq, IsLocalization.Away.invSelf,
      IsLocalization.lift_mk', IsUnit.liftRight, MvPolynomial.eval_X]
    exact mul_comm _ _
  have hpre := Proj.preimage_basicOpen_X (R := ℂ) i j
    (Spec.map (CommRingCat.ofHom (sdcdAwayEval u i hi)))
  show (default : S) ∈ (Spec.map (CommRingCat.ofHom (sdcdAwayEval u i hi)) ≫
      Proj.awayι _ (MvPolynomial.X i)
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X ℂ i))
        one_pos) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X j) ↔ u j ≠ 0
  rw [hpre]
  have hval : ((Scheme.ΓSpecIso _).inv ≫
        (Spec.map (CommRingCat.ofHom (sdcdAwayEval u i hi))).appTop).hom
        (TauCeti.MvPolynomial.awayXRatio i j) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (u j * (u i)⁻¹) := by
    have h2 := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (sdcdAwayEval u i hi))).symm
      (TauCeti.MvPolynomial.awayXRatio i j)
    calc ((Scheme.ΓSpecIso _).inv ≫
          (Spec.map (CommRingCat.ofHom (sdcdAwayEval u i hi))).appTop).hom
          (TauCeti.MvPolynomial.awayXRatio i j)
        = ((Scheme.ΓSpecIso _).inv ≫
            (Spec.map (CommRingCat.ofHom (sdcdAwayEval u i hi))).appTop)
            (TauCeti.MvPolynomial.awayXRatio i j) := rfl
      _ = (CommRingCat.ofHom (sdcdAwayEval u i hi) ≫
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv)
            (TauCeti.MvPolynomial.awayXRatio i j) := h2
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (u j * (u i)⁻¹) := by
          rw [CategoryTheory.ConcreteCategory.comp_apply]
          exact congrArg (⇑(Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv) hφ
  rw [hval, Scheme.mem_basicOpen_top]
  show IsUnit (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Spec (CommRingCat.of ℂ)).presheaf.germ ⊤ (default : S) trivial) (u j * (u i)⁻¹)) ↔ _
  rw [Stacks.Chow.isUnit_germ_ΓSpecIso_inv_iff]
  simp [hi]

/-- The two standard opens of a scheme form a colimit cocone for their span diagram
together with the intersection open. -/
theorem sdcd_colimit_span_opens_iso {Z : Scheme.{0}} (U V : Z.Opens) (h : U ⊔ V = ⊤) :
    ∃ e : colimit (span (Z.homOfLE (inf_le_left : U ⊓ V ≤ U))
        (Z.homOfLE (inf_le_right : U ⊓ V ≤ V))) ≅ Z,
      colimit.ι _ WalkingSpan.left ≫ e.hom = U.ι ∧
      colimit.ι _ WalkingSpan.right ≫ e.hom = V.ι ∧
      colimit.ι _ WalkingSpan.zero ≫ e.hom = (U ⊓ V).ι := by
  let F : WalkingSpan ⥤ Scheme.{0} :=
    span (Z.homOfLE (inf_le_left : U ⊓ V ≤ U)) (Z.homOfLE (inf_le_right : U ⊓ V ≤ V))
  let c : Cocone F := Cocone.mk Z {
    app := fun j => match j with
      | .zero => (U ⊓ V).ι
      | .some .left => U.ι
      | .some .right => V.ι
    naturality := by
      intro i j f
      cases f with
      | id _ => simp
      | init b =>
        cases b
        · show Z.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ U.ι = (U ⊓ V).ι
          exact Scheme.homOfLE_ι Z _
        · show Z.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ V.ι = (U ⊓ V).ι
          exact Scheme.homOfLE_ι Z _ }
  have key : ∀ s : Cocone F, ∃ k : Z ⟶ s.pt,
      U.ι ≫ k = s.ι.app WalkingSpan.left ∧ V.ι ≫ k = s.ι.app WalkingSpan.right := by
    intro s
    exact exists_hom_of_two_opens U V h _ _
      ((s.w (WidePushoutShape.Hom.init WalkingPair.left)).trans
        (s.w (WidePushoutShape.Hom.init WalkingPair.right)).symm)
  have hc : IsColimit c := by
    refine IsColimit.mk (fun s => Classical.choose (key s)) ?_ ?_
    · intro s j
      cases j with
      | none =>
        have hspec := Classical.choose_spec (key s)
        calc (U ⊓ V).ι ≫ Classical.choose (key s)
            = Z.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ U.ι ≫ Classical.choose (key s) := by
                rw [← Category.assoc, Scheme.homOfLE_ι]
          _ = Z.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ s.ι.app WalkingSpan.left := by
                rw [hspec.1]
          _ = s.ι.app WalkingSpan.zero :=
                s.w (WidePushoutShape.Hom.init WalkingPair.left)
      | some b =>
        cases b
        · exact (Classical.choose_spec (key s)).1
        · exact (Classical.choose_spec (key s)).2
    · intro s m hm
      apply Scheme.hom_ext_of_forall
      intro x
      have hx : x ∈ U ⊔ V := h.symm ▸ trivial
      rcases hx with hx | hx
      · refine ⟨U, hx, ?_⟩
        have h1 : U.ι ≫ m = s.ι.app WalkingSpan.left := hm WalkingSpan.left
        have h2 : U.ι ≫ Classical.choose (key s) = s.ι.app WalkingSpan.left :=
          (Classical.choose_spec (key s)).1
        rw [h1, h2]
      · refine ⟨V, hx, ?_⟩
        have h1 : V.ι ≫ m = s.ι.app WalkingSpan.right := hm WalkingSpan.right
        have h2 : V.ι ≫ Classical.choose (key s) = s.ι.app WalkingSpan.right :=
          (Classical.choose_spec (key s)).2
        rw [h1, h2]
  refine ⟨(colimit.isColimit F).coconePointUniqueUpToIso hc, ?_, ?_, ?_⟩
  · exact colimit.comp_coconePointUniqueUpToIso_hom hc WalkingSpan.left
  · exact colimit.comp_coconePointUniqueUpToIso_hom hc WalkingSpan.right
  · exact colimit.comp_coconePointUniqueUpToIso_hom hc WalkingSpan.zero

/-- The Serre twisting sheaf `𝒪(1)` on `ℙ^d` in the `ProjectiveSpace.toBase` model,
transported from the `Proj` model. -/
noncomputable def sdcdO1 (d : ℕ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf
      (ProjectiveSpace (Fin (d + 1)) S) :=
  (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (standardProjectiveComparison d).inv).obj
    (standardProjectiveO1 d).2

/-- The `j`-th homogeneous coordinate section of `𝒪(1)` on `ℙ^d` in the `toBase` model. -/
noncomputable def sdcdCoordSection (d : ℕ) (j : Fin (d + 1)) :
    Γ((sdcdO1 d).obj, ⊤) :=
  (standardProjectiveComparison d).inv.pullbackSectionsLE
    (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) 1) ⊤ ⊤
    ((standardProjectiveComparison d).inv.preimage_top).ge
    (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (d + 1)) ⊤ j)

/-- Evaluation of the degree-zero localization away from `X_i` at a homogeneous fraction. -/
theorem sdcdAwayEval_mk {n : ℕ} (u : Fin (n + 1) → ℂ) (i : Fin (n + 1)) (hi : u i ≠ 0)
    (d : ℕ) (r : MvPolynomial (Fin (n + 1)) ℂ)
    (hr : r ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ d) :
    sdcdAwayEval u i hi
      (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.isHomogeneous_X ℂ i) d r (by simpa using hr)) =
      MvPolynomial.eval u r * (u i)⁻¹ ^ d := by
  simp only [sdcdAwayEval, RingHom.coe_comp, Function.comp_apply]
  change (Localization.awayLift (MvPolynomial.eval u) (MvPolynomial.X i) _)
      (Localization.mk r ⟨MvPolynomial.X i ^ d, ⟨d, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (MvPolynomial.eval u) (MvPolynomial.X i) r (u i)⁻¹]
  rw [MvPolynomial.eval_X]
  exact mul_inv_cancel₀ hi

/-- The nonvanishing locus of a transported coordinate section is the preimage of the
corresponding standard open of `Proj ℂ[X₀,…,X_d]`. -/
theorem sdcd_nonvanishingLocus_coordSection (d : ℕ) (j : Fin (d + 1)) :
    (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) =
      (standardProjectiveComparison d).inv ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X j) := by
  have h := Scheme.Hom.nonvanishingLocus_pullbackSectionsLE
    (standardProjectiveComparison d).inv
    (M := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) 1)
    (U := ⊤) (V := ⊤) ((standardProjectiveComparison d).inv.preimage_top).ge
    (Proj.polynomialCoordinateSection ⊤ j)
  simp only [Proj.nonvanishingLocus_polynomialCoordinateSection, top_inf_eq] at h
  exact h

/-- Evaluation at a coordinate vector of the degree-zero localization away from a
degree-one element `f` with nonzero value, on a homogeneous fraction. -/
theorem sdcd_awayLift_mk {n : ℕ} (v : Fin (n + 1) → ℂ)
    (f : MvPolynomial (Fin (n + 1)) ℂ)
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 1)
    (uf : IsUnit (MvPolynomial.eval v f)) (d : ℕ) (r : MvPolynomial (Fin (n + 1)) ℂ)
    (hr : r ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ (d • 1)) :
    ((IsLocalization.Away.lift (g := MvPolynomial.eval v) f uf).comp (algebraMap
        (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) f)
        (Localization.Away f)))
      (HomogeneousLocalization.Away.mk
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) hf d r hr) =
      MvPolynomial.eval v r * (MvPolynomial.eval v f)⁻¹ ^ d := by
  rw [RingHom.comp_apply]
  change (Localization.awayLift (MvPolynomial.eval v) f uf)
      (Localization.mk r ⟨f ^ d, ⟨d, rfl⟩⟩) = _
  rw [Localization.awayLift_mk (MvPolynomial.eval v) f r (MvPolynomial.eval v f)⁻¹]
  exact mul_inv_cancel₀ uf.ne_zero

/-- The point of the affine chart away from `f` given by evaluation at a coordinate vector
depends only on the element `f`. -/
theorem sdcd_specMap_awayι_congr {n : ℕ} (v : Fin (n + 1) → ℂ)
    {f g : MvPolynomial (Fin (n + 1)) ℂ} (hfg : f = g)
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 1)
    (hg : g ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 1)
    (uf : IsUnit (MvPolynomial.eval v f)) (ug : IsUnit (MvPolynomial.eval v g)) :
    Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.lift (g := MvPolynomial.eval v) f uf).comp (algebraMap
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) f)
          (Localization.Away f)))) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) f hf one_pos =
    Spec.map (CommRingCat.ofHom
        ((IsLocalization.Away.lift (g := MvPolynomial.eval v) g ug).comp (algebraMap
          (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) g)
          (Localization.Away g)))) ≫
      Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) g hg one_pos := by
  subst hfg
  rfl

/-- Evaluation at a coordinate vector, precomposed with the coefficient algebra map,
is the identity. -/
theorem sdcdAwayEval_comp_algebraMap {n : ℕ} (v : CoordinateSpace n) (i : Fin (n + 1))
    (hi : v i ≠ 0) :
    (sdcdAwayEval v i hi).comp
        (algebraMap ℂ (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))) =
      RingHom.id ℂ := by
  have h1 : (algebraMap (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))
      (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ))).comp
      (algebraMap ℂ (HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))) =
      algebraMap ℂ (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ)) := by
    ext a
    simp [← IsScalarTower.algebraMap_apply]
  have h2 : algebraMap ℂ (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ)) =
      (algebraMap (MvPolynomial (Fin (n + 1)) ℂ)
        (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ))).comp
        (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ)) :=
    (by ext a; simp only [RingHom.comp_apply]; rw [← IsScalarTower.algebraMap_apply])
  calc (sdcdAwayEval v i hi).comp
        (algebraMap ℂ (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)))
      = ((IsLocalization.Away.lift (g := MvPolynomial.eval v) (MvPolynomial.X i)
          (isUnit_iff_ne_zero.mpr (by rw [MvPolynomial.eval_X]; exact hi))).comp
        (algebraMap (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))
          (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ)))).comp
        (algebraMap ℂ (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))) := rfl
    _ = (IsLocalization.Away.lift (g := MvPolynomial.eval v) (MvPolynomial.X i)
          (isUnit_iff_ne_zero.mpr (by rw [MvPolynomial.eval_X]; exact hi))).comp
        ((algebraMap (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i))
          (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ))).comp
        (algebraMap ℂ (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)))) :=
        RingHom.comp_assoc _ _ _
    _ = (IsLocalization.Away.lift (g := MvPolynomial.eval v) (MvPolynomial.X i)
          (isUnit_iff_ne_zero.mpr (by rw [MvPolynomial.eval_X]; exact hi))).comp
        (algebraMap ℂ (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ))) := by
        congr 1
    _ = (IsLocalization.Away.lift (g := MvPolynomial.eval v) (MvPolynomial.X i)
          (isUnit_iff_ne_zero.mpr (by rw [MvPolynomial.eval_X]; exact hi))).comp
        ((algebraMap (MvPolynomial (Fin (n + 1)) ℂ)
          (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ))).comp
        (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ))) := by
        congr 1
    _ = ((IsLocalization.Away.lift (g := MvPolynomial.eval v) (MvPolynomial.X i)
          (isUnit_iff_ne_zero.mpr (by rw [MvPolynomial.eval_X]; exact hi))).comp
        (algebraMap (MvPolynomial (Fin (n + 1)) ℂ)
          (Localization.Away (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ)))).comp
        (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ)) :=
        (RingHom.comp_assoc _ _ _).symm
    _ = (MvPolynomial.eval v).comp (algebraMap ℂ (MvPolynomial (Fin (n + 1)) ℂ)) := by
        rw [IsLocalization.Away.lift_comp]
    _ = RingHom.id ℂ := by
        ext a
        simp

/-- The comparison inverse sends the projective point of a coordinate vector to the chart
point of `Proj ℂ[X₀,…,X_n]` defined by evaluating the coordinates. -/
theorem sdcd_inv_vectorToProjectiveSpace {n : ℕ} (v : CoordinateSpace n) (hv : v ≠ 0)
    (i : Fin (n + 1)) (hi : v i ≠ 0) :
    vectorToProjectiveSpace v hv ≫ (standardProjectiveComparison n).inv =
      Spec.map (CommRingCat.ofHom (sdcdAwayEval v i hi)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ i)) one_pos := by
  apply (cancel_mono (standardProjectiveComparison n).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply Limits.pullback.hom_ext
  · have h1 : vectorToProjectiveSpace v hv ≫
        Limits.pullback.fst (Limits.terminal.from S) (Limits.terminal.from _) =
        𝟙 (Spec (CommRingCat.of ℂ)) :=
      vectorToProjectiveSpace_toBase v hv
    have hcomp : (standardProjectiveComparison n).hom ≫
          ProjectiveSpace.toBase (Fin (n + 1)) S =
        Proj.projToSpec (Fin (n + 1)) ℂ := by
      show (standardProjectiveComparison n).hom ≫
          ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ) =
        Proj.projToSpec (Fin (n + 1)) ℂ
      unfold standardProjectiveComparison ProjectiveSpace.toBase
      exact IsPullback.isoPullback_hom_fst _
    have hcomp' : (standardProjectiveComparison n).hom ≫
          Limits.pullback.fst (Limits.terminal.from S) (Limits.terminal.from _) =
        Proj.projToSpec (Fin (n + 1)) ℂ := hcomp
    have h2 : ((Spec.map (CommRingCat.ofHom (sdcdAwayEval v i hi)) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X ℂ i)) one_pos) ≫
        (standardProjectiveComparison n).hom) ≫
        Limits.pullback.fst (Limits.terminal.from S) (Limits.terminal.from _) =
        𝟙 (Spec (CommRingCat.of ℂ)) := by
      calc ((Spec.map (CommRingCat.ofHom (sdcdAwayEval v i hi)) ≫
            Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X ℂ i)) one_pos) ≫
          (standardProjectiveComparison n).hom) ≫
          Limits.pullback.fst (Limits.terminal.from S) (Limits.terminal.from _)
          = (Spec.map (CommRingCat.ofHom (sdcdAwayEval v i hi)) ≫
            Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X ℂ i)) one_pos) ≫
            ((standardProjectiveComparison n).hom ≫
              Limits.pullback.fst (Limits.terminal.from S) (Limits.terminal.from _)) :=
            Category.assoc _ _ _
        _ = (Spec.map (CommRingCat.ofHom (sdcdAwayEval v i hi)) ≫
            Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
                (MvPolynomial.isHomogeneous_X ℂ i)) one_pos) ≫
            Proj.projToSpec (Fin (n + 1)) ℂ :=
            congrArg _ hcomp'
        _ = Spec.map (CommRingCat.ofHom ((sdcdAwayEval v i hi).comp
              (algebraMap ℂ (HomogeneousLocalization.Away
                (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
                (MvPolynomial.X i))))) := by
            rw [Category.assoc, Proj.awayι_projToSpec, ← Spec.map_comp,
              ← CommRingCat.ofHom_comp]
        _ = 𝟙 (Spec (CommRingCat.of ℂ)) := by
            have hθ := sdcdAwayEval_comp_algebraMap v i hi
            rw [hθ]
            simp
    exact h1.trans h2.symm
  · have hsnd' : (standardProjectiveComparison n).hom ≫
        Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from _) =
        @Proj.projMap (Fin (n + 1)) (ULift ℤ) _ ℂ _
          (((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra) :=
      standardProjectiveComparison_hom_snd n
    letI : Algebra (ULift ℤ) ℂ :=
      ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
    have hfX : Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i) =
        (MvPolynomial.X i : MvPolynomial (Fin (n + 1)) ℂ) := Proj.gradedMap_X _ _ _
    have hfm : Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i) ∈
        MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 1 :=
      (Proj.gradedMap (ULift ℤ) ℂ).map_mem (MvPolynomial.X_mem_homogeneousSubmodule i)
    have uX : IsUnit (MvPolynomial.eval v (MvPolynomial.X i)) := by
      rw [MvPolynomial.eval_X]
      exact isUnit_iff_ne_zero.mpr hi
    have uf : IsUnit (MvPolynomial.eval v
        (Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i))) := by
      rw [hfX]
      exact uX
    let E : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i)) →+* ℂ :=
      (IsLocalization.Away.lift (g := MvPolynomial.eval v) _ uf).comp (algebraMap
        (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
          (Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i)))
        (Localization.Away (Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i))))
    have hE : E.comp (HomogeneousLocalization.Away.map (Proj.gradedMap (ULift ℤ) ℂ)
          (MvPolynomial.X i)) =
        awayCoordinateEvaluation v i hi := by
      apply RingHom.ext
      intro x
      obtain ⟨dd, r, hr, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift ℤ))
        (MvPolynomial.X_mem_homogeneousSubmodule i) x
      have hr' : r ∈ UniversalGrading n dd := by simpa using hr
      have hev : (MvPolynomial.eval v).comp
          (MvPolynomial.map (algebraMap (ULift ℤ) ℂ)) =
          coordinateEvaluationHom v := by
        apply MvPolynomial.ringHom_ext
        · intro a
          simp [coordinateEvaluationHom, coordinateGlobalSectionsHom]
          rfl
        · intro j
          simp
      rw [RingHom.comp_apply, HomogeneousLocalization.Away.map_mk]
      refine (sdcd_awayLift_mk v _ hfm uf dd _
        ((Proj.gradedMap (ULift ℤ) ℂ).map_mem hr)).trans ?_
      rw [awayCoordinateEvaluation_mk v i hi dd r hr', hfX, MvPolynomial.eval_X]
      exact congrArg (· * (v i)⁻¹ ^ dd) (DFunLike.congr_fun hev r)
    have hchart : Spec.map (CommRingCat.ofHom (sdcdAwayEval v i hi)) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) (MvPolynomial.X i)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X ℂ i)) one_pos =
        Spec.map (CommRingCat.ofHom E) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            (Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i)) hfm one_pos :=
      sdcd_specMap_awayι_congr v hfX.symm _ hfm uX uf
    have hpb := (Proj.isPullback_awayι_projMap (Fin (n + 1)) (ULift ℤ) ℂ i).w
    have h2 : (Spec.map (CommRingCat.ofHom E) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            (Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i)) hfm one_pos) ≫
          Proj.projMap (Fin (n + 1)) (ULift ℤ) ℂ =
        chartIntegralProjAt v i hi := by
      rw [Category.assoc]
      refine (congrArg (Spec.map (CommRingCat.ofHom E) ≫ ·) hpb.symm).trans ?_
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hE]
      rfl
    have h3 : ((Spec.map (CommRingCat.ofHom E) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
            (Proj.gradedMap (ULift ℤ) ℂ (MvPolynomial.X i)) hfm one_pos) ≫
          (standardProjectiveComparison n).hom) ≫
          Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from _) =
        chartIntegralProjAt v i hi :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hsnd').trans h2)
    rw [hchart]
    exact ((Limits.pullback.lift_snd (𝟙 (Spec ↧ℂ)) (chartIntegralProj v hv)
      (Limits.terminal.hom_ext _ _)).trans
      (chartIntegralProj_eq_chartIntegralProjAt v hv i hi)).trans h3.symm

/-- Evaluation at a coordinate vector sends the chart ratio `Xⱼ / Xᵢ` to the ratio of the
coordinates. -/
theorem sdcdAwayEval_awayXRatio {n : ℕ} (u : Fin (n + 1) → ℂ) (i j : Fin (n + 1))
    (hi : u i ≠ 0) :
    sdcdAwayEval u i hi (TauCeti.MvPolynomial.awayXRatio i j) = u j * (u i)⁻¹ := by
  rw [sdcdAwayEval, RingHom.comp_apply, TauCeti.MvPolynomial.val_awayXRatio, map_mul]
  simp [IsLocalization.Away.lift, IsLocalization.lift_eq, IsLocalization.Away.invSelf,
    IsLocalization.lift_mk', IsUnit.liftRight, MvPolynomial.eval_X]
  exact mul_comm _ _

/-- Pullback of a chart function through a point of an affine chart given by evaluation
at a coordinate vector. -/
theorem sdcd_appLE_awayEval_chart {d : ℕ} (u : CoordinateSpace d) (l j : Fin (d + 1))
    (hu : u l ≠ 0)
    (hh : (⊤ : (S).Opens) ≤ (Spec.map (CommRingCat.ofHom (sdcdAwayEval u l hu)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
        (MvPolynomial.X l)) :
    (Spec.map (CommRingCat.ofHom (sdcdAwayEval u l hu)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos).appLE
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
        (MvPolynomial.X l)) ⊤ hh
      (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
        (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (u j * (u l)⁻¹) := by
  refine (Proj.comp_awayι_appLE_awayToSection _ _ _ hh _).trans ?_
  have h2 := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (sdcdAwayEval u l hu))).symm
    (TauCeti.MvPolynomial.awayXRatio l j)
  refine h2.trans ?_
  rw [ConcreteCategory.comp_apply]
  exact congrArg _ (sdcdAwayEval_awayXRatio u l j hu)

/-- Pulling a function back in two steps is pulling it back along the composite. -/
theorem sdcd_appLE_appLE_of_comp {X Y Z : Scheme.{0}} (p : X ⟶ Y) (g : Y ⟶ Z) (q : X ⟶ Z)
    (h : p ≫ g = q) (U : Z.Opens) (V : Y.Opens) (W : X.Opens) (hV : V ≤ g ⁻¹ᵁ U)
    (hW : W ≤ p ⁻¹ᵁ V) (hq : W ≤ q ⁻¹ᵁ U) (r : Γ(Z, U)) :
    p.appLE V W hW (g.appLE U V hV r) = q.appLE U W hq r := by
  subst h
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE p g U V W hV hW) r

/-- A complex point whose chart ratios of a generating family are those of a coordinate
vector, rescaled by units, maps to the point of the rescaled coordinate vector. -/
theorem sdcd_point_projectiveMap_of_ratio {Z : Over S} {d : ℕ}
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.left)
    (s : Fin (d + 1) → Γ(L.obj, ⊤)) (c : ℂ →+* Γ(Z.left, ⊤))
    (hc : Z.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = Z.hom)
    (hs : ⨆ j, L.obj.nonvanishingLocus (s j) = ⊤)
    (g : Z.left ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ))
    (a : Fin (d + 1) → Γ(Z.left, ⊤)ˣ)
    (p : ComplexPoint Z) (w w' : CoordinateSpace d) (l : Fin (d + 1))
    (hl : w l ≠ 0) (hl' : w' l ≠ 0)
    (hpg : (p.left : S ⟶ Z.left) ≫ g =
      Spec.map (CommRingCat.ofHom (sdcdAwayEval w l hl)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos)
    (hgle : L.obj.nonvanishingLocus (s l) ≤
      g ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
        (MvPolynomial.X l))
    (hle : (⊤ : (S).Opens) ≤ p.left ⁻¹ᵁ L.obj.nonvanishingLocus (s l))
    (hratio : ∀ j, L.sectionRatio s l j =
      Z.left.presheaf.map (homOfLE le_top).op
          ((a j : Γ(Z.left, ⊤)) * (((a l)⁻¹ : Γ(Z.left, ⊤)ˣ) : Γ(Z.left, ⊤))) *
        g.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X l)) (L.obj.nonvanishingLocus (s l)) hgle
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
            (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)))
    (haw : ∀ j, w' j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (Scheme.Hom.appTop p.left (a j : Γ(Z.left, ⊤))) * w j) :
    p.left ≫ L.projectiveMap s c hs =
      Spec.map (CommRingCat.ofHom (sdcdAwayEval w' l hl')) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos := by
  let e : Fin (d + 1) → ℂ := fun j => (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
    (Scheme.Hom.appTop p.left (a j : Γ(Z.left, ⊤)))
  have he : ∀ j, e j ≠ 0 := fun j =>
    (((a j).isUnit.map (Scheme.Hom.appTop p.left).hom).map
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom).ne_zero
  have hbaseL : ((p.left : S ⟶ Z.left) ≫ L.projectiveMap s c hs) ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) = 𝟙 S := by
    rw [Category.assoc, L.projectiveMap_toSpecCoeff, hc]
    exact Over.w p
  have hbaseR : (Spec.map (CommRingCat.ofHom (sdcdAwayEval w' l hl')) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos) ≫
        Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) = 𝟙 S := by
    rw [Category.assoc, Proj.awayι_toSpecCoeff, ← Spec.map_comp]
    refine (congrArg (fun φ => Spec.map (CommRingCat.ofHom φ))
      (sdcdAwayEval_comp_algebraMap w' l hl')).trans ?_
    exact Spec.map_id _
  let V : Fin (d + 1) → (S).Opens := fun j => if j = l then ⊤ else ⊥
  have hV : ⨆ j, V j = ⊤ := by
    refine eq_top_iff.mpr (le_iSup_of_le l ?_)
    simp [V]
  have hVl : V l = ⊤ := by simp [V]
  have hL : (⊤ : (S).Opens) ≤ ((p.left : S ⟶ Z.left) ≫ L.projectiveMap s c hs) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
        (MvPolynomial.X l) := by
    rw [Scheme.Hom.comp_preimage, L.projectiveMap_preimage_basicOpen]
    exact hle
  have hR : (⊤ : (S).Opens) ≤ (Spec.map (CommRingCat.ofHom (sdcdAwayEval w' l hl')) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
        (MvPolynomial.X l) := by
    intro x _
    rw [Subsingleton.elim x (default : S)]
    exact (sdcd_chart_mem_basicOpen_iff w' l l hl').mpr hl'
  refine Scheme.Hom.ext_of_appLE_awayXRatio _ _ (hbaseL.trans hbaseR.symm) V hV
    (fun j => ?_) (fun j => ?_) (fun i' j => ?_)
  · by_cases hj : j = l
    · subst j
      exact hVl ▸ hL
    · simp [V, hj]
  · by_cases hj : j = l
    · subst j
      exact hVl ▸ hR
    · simp [V, hj]
  by_cases hi' : i' = l
  swap
  · have hbot : V i' = ⊥ := by simp [V, hi']
    have hsub : ∀ (W : (S).Opens), W = ⊥ → ∀ x y : Γ(S, W), x = y := by
      intro W hW x y
      subst hW
      exact Subsingleton.elim _ _
    exact hsub _ hbot _ _
  subst i'
  have htop : ((p.left : S ⟶ Z.left) ≫ L.projectiveMap s c hs).appLE _ ⊤ hL
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)) =
      (Spec.map (CommRingCat.ofHom (sdcdAwayEval w' l hl')) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos).appLE _ ⊤ hR
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)) := by
    have hp' : (⊤ : (S).Opens) ≤ (Spec.map (CommRingCat.ofHom (sdcdAwayEval w l hl)) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X ℂ l)) one_pos) ⁻¹ᵁ
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
            (MvPolynomial.X l) := by
      intro x _
      rw [Subsingleton.elim x (default : S)]
      exact (sdcd_chart_mem_basicOpen_iff w l l hl).mpr hl
    have hleft : ((p.left : S ⟶ Z.left) ≫ L.projectiveMap s c hs).appLE _ ⊤ hL
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
            (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)) =
        Scheme.Hom.appLE p.left (L.obj.nonvanishingLocus (s l)) ⊤ hle
          (L.sectionRatio s l j) := by
      rw [← L.projectiveMap_appLE_awayXRatio s c hs l j]
      exact (sdcd_appLE_appLE_of_comp p.left (L.projectiveMap s c hs) _ rfl _ _ ⊤
        (L.projectiveMap_preimage_basicOpen s c hs l).ge hle hL _).symm
    have hgp : Scheme.Hom.appLE p.left (L.obj.nonvanishingLocus (s l)) ⊤ hle
          (g.appLE (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
            (MvPolynomial.X l)) (L.obj.nonvanishingLocus (s l)) hgle
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
              (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j))) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (w j * (w l)⁻¹) := by
      exact (sdcd_appLE_appLE_of_comp p.left g _ hpg _ _ ⊤ hgle hle hp' _).trans
        (sdcd_appLE_awayEval_chart w l j hl hp')
    let ψ : Γ(Z.left, ⊤) →+* ℂ :=
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom.comp
        (Scheme.Hom.appTop (p.left : S ⟶ Z.left)).hom
    have hψ : ∀ x : Γ(Z.left, ⊤), Scheme.Hom.appLE p.left (L.obj.nonvanishingLocus (s l)) ⊤ hle
          (Z.left.presheaf.map (homOfLE le_top).op x) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (ψ x) := by
      intro x
      have h1 : Z.left.presheaf.map
            (homOfLE (le_top : L.obj.nonvanishingLocus (s l) ≤ ⊤)).op ≫
          Scheme.Hom.appLE p.left (L.obj.nonvanishingLocus (s l)) ⊤ hle =
          Scheme.Hom.appTop p.left := by
        rw [Scheme.Hom.map_appLE]
        exact Scheme.Hom.appLE_eq_app _
      rw [← ConcreteCategory.comp_apply, h1]
      exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of ℂ)) _).symm
    have hap : ∀ k, Scheme.Hom.appLE p.left (L.obj.nonvanishingLocus (s l)) ⊤ hle
          (Z.left.presheaf.map (homOfLE le_top).op (a k : Γ(Z.left, ⊤))) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (e k) := fun k => hψ _
    have hinv : Scheme.Hom.appLE p.left (L.obj.nonvanishingLocus (s l)) ⊤ hle
          (Z.left.presheaf.map (homOfLE le_top).op
            (((a l)⁻¹ : Γ(Z.left, ⊤)ˣ) : Γ(Z.left, ⊤))) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv (e l)⁻¹ := by
      refine (hψ _).trans (congrArg _ (eq_inv_of_mul_eq_one_left ?_))
      show ψ _ * ψ (a l : Γ(Z.left, ⊤)) = 1
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hleft, sdcd_appLE_awayEval_chart w' l j hl' hR, hratio j, map_mul, map_mul, map_mul,
      hap j, hinv, hgp, ← map_mul, ← map_mul]
    congr 1
    rw [haw j, haw l]
    show e j * (e l)⁻¹ * (w j * (w l)⁻¹) = e j * w j * (e l * w l)⁻¹
    rw [mul_inv]
    ring
  have hgen : ∀ (W : (S).Opens) (hW : W = ⊤) (x y),
      ((p.left : S ⟶ Z.left) ≫ L.projectiveMap s c hs).appLE _ W x
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
            (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)) =
        (Spec.map (CommRingCat.ofHom (sdcdAwayEval w' l hl')) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
            ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_X ℂ l)) one_pos).appLE _ W y
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
            (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)) := by
    intro W hW x y
    subst hW
    exact htop
  exact hgen (V l) hVl _ _

/-- The chart ratio times the pulled back denominator coordinate section is the pulled back
numerator coordinate section, on any open mapping into the denominator chart. -/
theorem sdcd_ratio_smul_coordSection {Z : Scheme.{0}} {d : ℕ}
    (h : Z ⟶ ProjectiveSpace (Fin (d + 1)) S) (l j : Fin (d + 1)) (W : Z.Opens)
    (hW : W ≤ (h ≫ (standardProjectiveComparison d).inv) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
        (MvPolynomial.X l)) :
    (h ≫ (standardProjectiveComparison d).inv).appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X l)) W hW
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)) •
        ((Scheme.Modules.pullback h).obj (sdcdO1 d).obj).presheaf.map
          (homOfLE (le_top : W ≤ ⊤)).op
          (h.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ h.preimage_top.ge
            (sdcdCoordSection d l)) =
      ((Scheme.Modules.pullback h).obj (sdcdO1 d).obj).presheaf.map
        (homOfLE (le_top : W ≤ ⊤)).op
        (h.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ h.preimage_top.ge
          (sdcdCoordSection d j)) := by
  let D := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
    (MvPolynomial.X l)
  let inv := (standardProjectiveComparison d).inv
  let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) 1
  let r : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ), D) :=
    Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
      (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)
  have hW' : W ≤ h ⁻¹ᵁ (inv ⁻¹ᵁ D) := hW
  let y : Fin (d + 1) → Γ((sdcdO1 d).obj, inv ⁻¹ᵁ D) := fun k =>
    inv.pullbackSectionsLE T D (inv ⁻¹ᵁ D) le_rfl
      (Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (d + 1)) D k)
  have hy : inv.appLE D (inv ⁻¹ᵁ D) le_rfl r • y l = y j := by
    refine (map_smulₛₗ (inv.pullbackSectionsLE T D (inv ⁻¹ᵁ D) le_rfl) r _).symm.trans ?_
    exact congrArg _ (Proj.awayXRatio_smul_polynomialCoordinateSection (R := ℂ) l j)
  have hz : ∀ k, h.pullbackSectionsLE (sdcdO1 d).obj (inv ⁻¹ᵁ D) W hW' (y k) =
      ((Scheme.Modules.pullback h).obj (sdcdO1 d).obj).presheaf.map
        (homOfLE (le_top : W ≤ ⊤)).op
        (h.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ h.preimage_top.ge
          (sdcdCoordSection d k)) := by
    intro k
    have h1 : Proj.polynomialCoordinateSection (R := ℂ) (I := Fin (d + 1)) D k =
        T.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op
          (Proj.polynomialCoordinateSection ⊤ k) :=
      (Proj.res_polynomialCoordinateSection (homOfLE (le_top : D ≤ ⊤)) k).symm
    have hyk : y k = (sdcdO1 d).obj.presheaf.map
        (homOfLE (le_top : inv ⁻¹ᵁ D ≤ ⊤)).op (sdcdCoordSection d k) :=
      (congrArg (inv.pullbackSectionsLE T D (inv ⁻¹ᵁ D) le_rfl) h1).trans
        ((Scheme.Hom.pullbackSectionsLE_map inv T ⊤ (inv ⁻¹ᵁ D) le_top
          (homOfLE (le_top : D ≤ ⊤)) le_rfl _).trans
          (Scheme.Hom.presheaf_map_pullbackSectionsLE inv T ⊤ ⊤ inv.preimage_top.ge
            (homOfLE (le_top : inv ⁻¹ᵁ D ≤ ⊤)) _).symm)
    exact (congrArg (h.pullbackSectionsLE (sdcdO1 d).obj (inv ⁻¹ᵁ D) W hW') hyk).trans
      ((Scheme.Hom.pullbackSectionsLE_map h (sdcdO1 d).obj ⊤ W le_top
        (homOfLE (le_top : inv ⁻¹ᵁ D ≤ ⊤)) hW' _).trans
        (Scheme.Hom.presheaf_map_pullbackSectionsLE h (sdcdO1 d).obj ⊤ ⊤ h.preimage_top.ge
          (homOfLE (le_top : W ≤ ⊤)) _).symm)
  have happ : h.appLE (inv ⁻¹ᵁ D) W hW' (inv.appLE D (inv ⁻¹ᵁ D) le_rfl r) =
      (h ≫ inv).appLE D W hW r :=
    ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_comp_appLE h inv D (inv ⁻¹ᵁ D) W le_rfl hW') r
  rw [← hz l, ← hz j, ← happ, ← hy]
  exact (map_smulₛₗ (h.pullbackSectionsLE (sdcdO1 d).obj (inv ⁻¹ᵁ D) W hW') _ _).symm

/-- Multiplying the pulled back coordinate sections of a morphism to projective space by
units multiplies the homogeneous coordinates of every complex point by the values of the
units. -/
theorem sdcd_point_projectiveMap_smul {Z : Over S} {d : ℕ}
    (h : Z.left ⟶ ProjectiveSpace (Fin (d + 1)) S)
    (c : ℂ →+* Γ(Z.left, ⊤))
    (hc : Z.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) = Z.hom)
    (a : Fin (d + 1) → Γ(Z.left, ⊤)ˣ)
    (s : Fin (d + 1) →
      Γ(((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj (sdcdO1 d)).obj, ⊤))
    (hsdef : ∀ j, s j = (a j : Γ(Z.left, ⊤)) •
      h.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ h.preimage_top.ge (sdcdCoordSection d j))
    (hs : ⨆ j, ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
      (sdcdO1 d)).obj.nonvanishingLocus (s j) = ⊤)
    (p : ComplexPoint Z) (w w' : CoordinateSpace d) (hw : w ≠ 0) (hw' : w' ≠ 0)
    (hpw : (p.left : S ⟶ Z.left) ≫ h = vectorToProjectiveSpace w hw)
    (haw : ∀ j, w' j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      (Scheme.Hom.appTop p.left (a j : Γ(Z.left, ⊤))) * w j) :
    p.left ≫ (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
        (sdcdO1 d)).projectiveMap s c hs ≫ (standardProjectiveComparison d).hom) =
      vectorToProjectiveSpace w' hw' := by
  obtain ⟨l, hl⟩ := exists_coordinate_ne_zero w hw
  have hl' : w' l ≠ 0 := by
    rw [haw]
    exact mul_ne_zero (((a l).isUnit.map (Scheme.Hom.appTop p.left).hom).map
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom).ne_zero hl
  have hpg : (p.left : S ⟶ Z.left) ≫ h ≫ (standardProjectiveComparison d).inv =
      Spec.map (CommRingCat.ofHom (sdcdAwayEval w l hl)) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos := by
    rw [← Category.assoc, hpw]
    exact sdcd_inv_vectorToProjectiveSpace w hw l hl
  have htarget : vectorToProjectiveSpace w' hw' =
      (Spec.map (CommRingCat.ofHom (sdcdAwayEval w' l hl')) ≫
        Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X l)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr
            (MvPolynomial.isHomogeneous_X ℂ l)) one_pos) ≫
        (standardProjectiveComparison d).hom := by
    refine Eq.trans ?_ (congrArg (· ≫ (standardProjectiveComparison d).hom)
      (sdcd_inv_vectorToProjectiveSpace w' hw' l hl'))
    exact ((Category.assoc _ _ _).trans
      ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))).symm
  have hNV : ∀ j, ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
        (sdcdO1 d)).obj.nonvanishingLocus (s j) =
      (h ≫ (standardProjectiveComparison d).inv) ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X j) := by
    intro j
    rw [hsdef j]
    refine (Scheme.Modules.nonvanishingLocus_smul _ _).trans ?_
    rw [Scheme.basicOpen_of_isUnit _ (a j).isUnit, top_inf_eq]
    refine (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE h h.preimage_top.ge
      (sdcdCoordSection d j)).trans ?_
    rw [top_inf_eq, sdcd_nonvanishingLocus_coordSection]
    rfl
  have hle : (⊤ : (S).Opens) ≤ p.left ⁻¹ᵁ
      ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
        (sdcdO1 d)).obj.nonvanishingLocus (s l) := by
    intro x _
    have h1 : ((p.left : S ⟶ Z.left) ≫ h ≫ (standardProjectiveComparison d).inv)
        (default : S) ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X l) := by
      rw [hpg]
      exact (sdcd_chart_mem_basicOpen_iff w l l hl).mpr hl
    rw [Subsingleton.elim x (default : S), hNV l]
    exact h1
  have hratio : ∀ j, ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
        (sdcdO1 d)).sectionRatio s l j =
      Z.left.presheaf.map (homOfLE le_top).op
          ((a j : Γ(Z.left, ⊤)) * (((a l)⁻¹ : Γ(Z.left, ⊤)ˣ) : Γ(Z.left, ⊤))) *
        (h ≫ (standardProjectiveComparison d).inv).appLE
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
          (MvPolynomial.X l)) _ (hNV l).le
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
            (MvPolynomial.X l) (TauCeti.MvPolynomial.awayXRatio l j)) := by
    intro j
    symm
    rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.eq_sectionRatio_iff,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionOnNonvanishing_def,
      TauCeti.AlgebraicGeometry.InvertibleSheaf.sectionOnNonvanishing_def]
    have hz' := sdcd_ratio_smul_coordSection h l j _ (hNV l).le
    have hmap : ∀ k, ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
          (sdcdO1 d)).obj.presheaf.map
          (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
            (sdcdO1 d)).obj.nonvanishingLocus (s l)).leTop.op (s k) =
        Z.left.presheaf.map (homOfLE (le_top :
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
              (sdcdO1 d)).obj.nonvanishingLocus (s l) ≤ ⊤)).op (a k : Γ(Z.left, ⊤)) •
          ((Scheme.Modules.pullback h).obj (sdcdO1 d).obj).presheaf.map
            (homOfLE (le_top :
              ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
                (sdcdO1 d)).obj.nonvanishingLocus (s l) ≤ ⊤)).op
            (h.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ h.preimage_top.ge
              (sdcdCoordSection d k)) := by
      intro k
      conv_lhs => rw [hsdef k]
      exact Scheme.Modules.map_smul _ _ _ _
    have hunit : Z.left.presheaf.map (homOfLE (le_top :
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
            (sdcdO1 d)).obj.nonvanishingLocus (s l) ≤ ⊤)).op
          (((a l)⁻¹ : Γ(Z.left, ⊤)ˣ) : Γ(Z.left, ⊤)) *
        Z.left.presheaf.map (homOfLE (le_top :
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback h).obj
            (sdcdO1 d)).obj.nonvanishingLocus (s l) ≤ ⊤)).op
          (a l : Γ(Z.left, ⊤)) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have key : ∀ {R Mo : Type} [CommRing R] [AddCommGroup Mo] [Module R Mo]
        (u v t w : R) (x y : Mo), u * v = 1 → t • x = y →
        (w * u * t) • (v • x) = w • y := by
      intro R Mo _ _ _ u v t w x y h1 h2
      rw [← h2, smul_smul, smul_smul]
      congr 1
      linear_combination (w * t) * h1
    refine (congrArg _ (hmap l)).trans (Eq.trans ?_ (hmap j).symm)
    rw [map_mul]
    exact key _ _ _ _ _ _ hunit hz'
  rw [htarget]
  refine (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (standardProjectiveComparison d).hom) ?_)
  exact sdcd_point_projectiveMap_of_ratio _ s c hc hs
    (h ≫ (standardProjectiveComparison d).inv) a p w w' l hl hl' hpg (hNV l).le hle
    hratio haw

/-- At the point of a coordinate vector, a coordinate section of `𝒪(1)` generates the stalk
exactly when the corresponding coordinate is nonzero. -/
theorem sdcd_vector_mem_coord_iff {d : ℕ} (w : CoordinateSpace d) (hw : w ≠ 0)
    (j : Fin (d + 1)) :
    (vectorToProjectiveSpace w hw) (default : S) ∈
      (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) ↔ w j ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero w hw
  rw [sdcd_nonvanishingLocus_coordSection]
  show (vectorToProjectiveSpace w hw ≫ (standardProjectiveComparison d).inv) (default : S) ∈
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) (MvPolynomial.X j) ↔ _
  rw [sdcd_inv_vectorToProjectiveSpace w hw i hi]
  exact sdcd_chart_mem_basicOpen_iff w i j hi

/-- Restricting a global section to an open subscheme is pulling it back, under the
comparison of restriction with pullback. -/
theorem sdcd_restrict_eq {A B : Scheme.{0}} (j : A ⟶ B) [IsOpenImmersion j]
    (M : B.Modules) (t : Γ(M, ⊤)) :
    M.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op t =
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M).app ⊤
        (j.pullbackSectionsLE M ⊤ ⊤ j.preimage_top.ge t) := by
  have h := Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv M j ⊤
    (M.presheaf.map (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)).op t)
  rw [Stacks.AlgebraicGeometry.ModuleLimits.restrictAppIso_eq_refl] at h
  have h' := h.trans (Scheme.Hom.pullbackSectionsLE_map j M ⊤ ⊤ j.preimage_top.ge
    (homOfLE (le_top : j ''ᵁ ⊤ ≤ ⊤)) (j.preimage_image_eq ⊤).ge t)
  let e := (Scheme.Modules.restrictFunctorIsoPullback j).app M
  have hid : ∀ x : Γ(M.restrict j, ⊤), e.inv.app ⊤ (e.hom.app ⊤ x) = x := fun x =>
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.app ⊤) e.hom_inv_id) x
  exact (hid _).symm.trans (congrArg (fun y => e.inv.app ⊤ y) h')

/-- When the second chart morphism is the morphism of the first one's coordinate sections
rescaled by units, the two pullbacks of `𝒪(1)` are isomorphic on the overlap, with the
coordinate sections matching up to those units. -/
theorem sdcd_exists_transition {W A₀ A₁ : Scheme.{0}} (j₀ : W ⟶ A₀) (j₁ : W ⟶ A₁)
    [IsOpenImmersion j₀] [IsOpenImmersion j₁] {d : ℕ}
    (Φ₀ : A₀ ⟶ ProjectiveSpace (Fin (d + 1)) S) (Φ₁ : A₁ ⟶ ProjectiveSpace (Fin (d + 1)) S)
    (a : Fin (d + 1) → Γ(W, ⊤)ˣ) (c : ℂ →+* Γ(W, ⊤))
    (s : Fin (d + 1) → Γ(((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (j₀ ≫ Φ₀)).obj
      (sdcdO1 d)).obj, ⊤))
    (hsdef : ∀ i, s i = (a i : Γ(W, ⊤)) •
      (j₀ ≫ Φ₀).pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ (j₀ ≫ Φ₀).preimage_top.ge
        (sdcdCoordSection d i))
    (hs : ⨆ i, ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (j₀ ≫ Φ₀)).obj
      (sdcdO1 d)).obj.nonvanishingLocus (s i) = ⊤)
    (hΦ : j₁ ≫ Φ₁ = ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (j₀ ≫ Φ₀)).obj
      (sdcdO1 d)).projectiveMap s c hs ≫ (standardProjectiveComparison d).hom) :
    ∃ α : ((Scheme.Modules.pullback Φ₁).obj (sdcdO1 d).obj).restrict j₁ ≅
        ((Scheme.Modules.pullback Φ₀).obj (sdcdO1 d).obj).restrict j₀,
      ∀ i, α.hom.app ⊤
          (((Scheme.Modules.restrictFunctorIsoPullback j₁).inv.app
              ((Scheme.Modules.pullback Φ₁).obj (sdcdO1 d).obj)).app ⊤
            (j₁.pullbackSectionsLE _ ⊤ ⊤ j₁.preimage_top.ge
              (Φ₁.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ Φ₁.preimage_top.ge
                (sdcdCoordSection d i)))) =
        (a i : Γ(W, ⊤)) •
          ((Scheme.Modules.restrictFunctorIsoPullback j₀).inv.app
              ((Scheme.Modules.pullback Φ₀).obj (sdcdO1 d).obj)).app ⊤
            (j₀.pullbackSectionsLE _ ⊤ ⊤ j₀.preimage_top.ge
              (Φ₀.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ Φ₀.preimage_top.ge
                (sdcdCoordSection d i))) := by
  let M := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (j₀ ≫ Φ₀)).obj (sdcdO1 d)
  let pm := M.projectiveMap s c hs
  have hinv : (j₁ ≫ Φ₁) ≫ (standardProjectiveComparison d).inv = pm := by
    rw [hΦ]
    exact (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id _)).trans
      (Category.comp_id _))
  let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ) 1
  let e : (Scheme.Modules.pullback (j₁ ≫ Φ₁)).obj (sdcdO1 d).obj ≅ M.obj :=
    (Scheme.Modules.pullbackComp (j₁ ≫ Φ₁) (standardProjectiveComparison d).inv).app T ≪≫
      (Scheme.Modules.pullbackCongr hinv).app T ≪≫
      M.projectiveMapPullbackTwistingSheafIso s c hs
  have he : ∀ i, e.hom.app ⊤
        ((j₁ ≫ Φ₁).pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ (j₁ ≫ Φ₁).preimage_top.ge
          (sdcdCoordSection d i)) = s i := by
    intro i
    have h1 := Scheme.Hom.pullbackSectionsLE_comp_hom
      (standardProjectiveComparison d).inv T ⊤ (j₁ ≫ Φ₁) ⊤
      (standardProjectiveComparison d).inv.preimage_top.ge (W := ⊤)
      (j₁ ≫ Φ₁).preimage_top.ge (Proj.polynomialCoordinateSection ⊤ i)
    have h2 := Scheme.Hom.pullbackSectionsLE_congr
      ((j₁ ≫ Φ₁) ≫ (standardProjectiveComparison d).inv) T ⊤ ⊤
      (by simp) hinv (Proj.polynomialCoordinateSection ⊤ i)
    have h3 := M.projectiveMapPullbackTwistingSheafIso_hom_coordinate_top s c hs i
    refine (congrArg (fun x => (M.projectiveMapPullbackTwistingSheafIso s c hs).hom.app ⊤
      (((Scheme.Modules.pullbackCongr hinv).hom.app T).app ⊤ x)) h1).trans ?_
    refine (congrArg _ h2).trans ?_
    exact (congrArg _ (Scheme.Hom.pullbackSectionsLE_top _ _ _)).trans h3
  let r₀ := (Scheme.Modules.restrictFunctorIsoPullback j₀).app
    ((Scheme.Modules.pullback Φ₀).obj (sdcdO1 d).obj)
  let r₁ := (Scheme.Modules.restrictFunctorIsoPullback j₁).app
    ((Scheme.Modules.pullback Φ₁).obj (sdcdO1 d).obj)
  let c₀ := (Scheme.Modules.pullbackComp j₀ Φ₀).app (sdcdO1 d).obj
  let c₁ := (Scheme.Modules.pullbackComp j₁ Φ₁).app (sdcdO1 d).obj
  refine ⟨r₁ ≪≫ c₁ ≪≫ e ≪≫ c₀.symm ≪≫ r₀.symm, fun i => ?_⟩
  have hc : ∀ {A : Scheme.{0}} (j : W ⟶ A) [IsOpenImmersion j]
      (Φ : A ⟶ ProjectiveSpace (Fin (d + 1)) S),
      ((Scheme.Modules.pullbackComp j Φ).hom.app (sdcdO1 d).obj).app ⊤
          (j.pullbackSectionsLE _ ⊤ ⊤ j.preimage_top.ge
            (Φ.pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ Φ.preimage_top.ge
              (sdcdCoordSection d i))) =
        (j ≫ Φ).pullbackSectionsLE (sdcdO1 d).obj ⊤ ⊤ (j ≫ Φ).preimage_top.ge
          (sdcdCoordSection d i) := by
    intro A j _ Φ
    exact Scheme.Hom.pullbackSectionsLE_comp_hom Φ (sdcdO1 d).obj ⊤ j ⊤ Φ.preimage_top.ge
      (W := ⊤) j.preimage_top.ge (sdcdCoordSection d i)
  apply (ConcreteCategory.bijective_of_isIso (r₀.hom.app ⊤)).injective
  apply (ConcreteCategory.bijective_of_isIso (c₀.hom.app ⊤)).injective
  have h₁ : ∀ x, r₁.hom.app ⊤
      (((Scheme.Modules.restrictFunctorIsoPullback j₁).inv.app
        ((Scheme.Modules.pullback Φ₁).obj (sdcdO1 d).obj)).app ⊤ x) = x := fun x =>
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.app ⊤) r₁.inv_hom_id) x
  have h₀ : ∀ x, r₀.hom.app ⊤
      (((Scheme.Modules.restrictFunctorIsoPullback j₀).inv.app
        ((Scheme.Modules.pullback Φ₀).obj (sdcdO1 d).obj)).app ⊤ x) = x := fun x =>
    ConcreteCategory.congr_hom (congrArg (fun φ => φ.app ⊤) r₀.inv_hom_id) x
  have hcancel : ∀ x, c₀.hom.app ⊤ (r₀.hom.app ⊤ (r₀.inv.app ⊤ (c₀.inv.app ⊤ x))) = x := by
    intro x
    have h : (c₀.inv ≫ r₀.inv) ≫ (r₀.hom ≫ c₀.hom) = 𝟙 _ := by simp
    exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.app ⊤) h) x
  refine (hcancel _).trans ?_
  refine (congrArg (fun x => e.hom.app ⊤ (c₁.hom.app ⊤ x)) (h₁ _)).trans ?_
  refine (congrArg (fun x => e.hom.app ⊤ x) (hc j₁ Φ₁)).trans ?_
  refine (he i).trans ((hsdef i).trans ?_)
  refine Eq.symm ?_
  refine (congrArg (c₀.hom.app ⊤) (Scheme.Modules.Hom.app_smul r₀.hom _ _)).trans ?_
  refine (Scheme.Modules.Hom.app_smul c₀.hom _ _).trans ?_
  exact congrArg _ ((congrArg (c₀.hom.app ⊤) (h₀ _)).trans (hc j₀ Φ₀))

/-- A module which is invertible on each of two opens covering a scheme is invertible. -/
theorem sdcd_isInvertible_of_two_opens {Z : Scheme.{0}} (U : Fin 2 → Z.Opens)
    (hU : U 0 ⊔ U 1 = ⊤) (M : Z.Modules)
    (N : ∀ i, TauCeti.AlgebraicGeometry.InvertibleSheaf (U i).toScheme)
    (e : ∀ i, (Scheme.Modules.pullback (U i).ι).obj M ≅ (N i).obj) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z M := by
  have hN : ∀ i, ∃ (I : Type) (W : I → (U i).toScheme.Opens), TopologicalSpace.IsOpenCover W ∧
      ∀ k, Nonempty (SheafOfModules.unit (W k).toScheme.ringCatSheaf ≅
        (N i).obj.restrict (W k).ι) := fun i =>
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mp
      (N i).property
  choose I W hW hiso using hN
  rw [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover]
  refine ⟨Σ i, I i, fun x => (U x.1).ι ''ᵁ (W x.1 x.2), ?_, ?_⟩
  · refine TopologicalSpace.IsOpenCover.mk (top_unique fun z _ => ?_)
    have hz : z ∈ U 0 ⊔ U 1 := hU.symm ▸ trivial
    obtain ⟨i, hi⟩ : ∃ i, z ∈ U i := by
      rcases hz with h | h
      exacts [⟨0, h⟩, ⟨1, h⟩]
    have hzi : (⟨z, hi⟩ : (U i).toScheme) ∈ ⨆ k, W i k := by
      rw [(hW i).iSup_eq_top]
      trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hzi
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, k⟩, ⟨⟨z, hi⟩, hk, rfl⟩⟩
  · rintro ⟨i, k⟩
    obtain ⟨u⟩ := hiso i k
    let V := (U i).ι ''ᵁ (W i k)
    let φ : (W i k).toScheme ≅ V.toScheme := (U i).ι.isoImage (W i k)
    have hφ : φ.inv ≫ (W i k).ι ≫ (U i).ι = V.ι := by
      rw [Iso.inv_comp_eq]
      exact (Scheme.Hom.isoImage_hom_ι (U i).ι (W i k)).symm
    refine ⟨?_⟩
    refine (Scheme.Modules.pullbackObjUnitIso φ.inv).symm ≪≫
      (Scheme.Modules.pullback φ.inv).mapIso (u ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback (W i k).ι).app (N i).obj ≪≫
        (Scheme.Modules.pullback (W i k).ι).mapIso (e i).symm ≪≫
        (Scheme.Modules.pullbackComp (W i k).ι (U i).ι).app M) ≪≫
      (Scheme.Modules.pullbackComp φ.inv ((W i k).ι ≫ (U i).ι)).app M ≪≫
      (Scheme.Modules.pullbackCongr hφ).app M ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app M).symm

/-- A line bundle with two global sections generating it over the preimages of the two
standard charts, with the coordinate ratios as transition functions, is the pullback of
`𝒪(1)` on the projective line. -/
theorem sdcd_nonempty_iso_twisting {Z : Scheme.{0}}
    (G : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
    (c : ℂ →+* Γ(Z, ⊤))
    (hG : G ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) =
      Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c))
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Z) (s : Fin 2 → Γ(L.obj, ⊤))
    (V : Fin 2 → Z.Opens)
    (hV : ∀ i, V i = G ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i))
    (hcover : ⨆ i, V i = ⊤)
    (hmem : ∀ i, V i ≤ L.obj.nonvanishingLocus (s i))
    (hrel : ∀ i j, G.appLE
        (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i))
        (V i) (hV i).le
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
          (TauCeti.MvPolynomial.awayXRatio i j)) •
          L.obj.presheaf.map (V i).leTop.op (s i) =
        L.obj.presheaf.map (V i).leTop.op (s j)) :
    Nonempty ((Scheme.Modules.pullback G).obj
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1) ≅ L.obj) := by
  have hs : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤ :=
    top_unique (hcover.ge.trans (iSup_mono hmem))
  have h : L.projectiveMap s c hs = G := by
    have hf : ∀ i, V i ≤ L.projectiveMap s c hs ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i) := by
      intro i
      rw [L.projectiveMap_preimage_basicOpen]
      exact hmem i
    refine Scheme.Hom.ext_of_appLE_awayXRatio _ _
      ((L.projectiveMap_toSpecCoeff s c hs).trans hG.symm) V hcover hf (fun i => (hV i).le)
      (fun i j => ?_)
    have h1 := Scheme.Hom.appLE_map (L.projectiveMap s c hs)
      (U := Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i))
      (V := L.obj.nonvanishingLocus (s i))
      (L.projectiveMap_preimage_basicOpen s c hs i).ge (homOfLE (hmem i)).op
    have h2 := ConcreteCategory.congr_hom h1
      (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
        (TauCeti.MvPolynomial.awayXRatio i j))
    rw [ConcreteCategory.comp_apply, L.projectiveMap_appLE_awayXRatio] at h2
    exact h2.symm.trans ((L.eq_map_sectionRatio_iff s i j (hmem i) _).mpr (hrel i j)).symm
  exact ⟨(Scheme.Modules.pullbackCongr h.symm).app _ ≪≫
    L.projectiveMapPullbackTwistingSheafIso s c hs⟩

/-- The two coordinate ratios of the projective line are inverse to each other on the overlap
of the standard charts. -/
theorem sdcd_ratio_mul_ratio (i j : Fin 2)
    (V : (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).Opens)
    (hi : V ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i))
    (hj : V ≤ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
      (MvPolynomial.X j)) :
    (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).presheaf.map (homOfLE hj).op
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X j)
          (TauCeti.MvPolynomial.awayXRatio j i)) *
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)).presheaf.map (homOfLE hi).op
        (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X i)
          (TauCeti.MvPolynomial.awayXRatio i j)) = 1 := by
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)
  let T := Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) 1
  let x : Fin 2 → Γ(T, V) := fun k => Proj.polynomialCoordinateSection (R := ℂ) (I := Fin 2) V k
  have key : ∀ (a b : Fin 2) (h : V ≤ Proj.basicOpen
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X a)),
      P.presheaf.map (homOfLE h).op
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X a)
            (TauCeti.MvPolynomial.awayXRatio a b)) • x a = x b := by
    intro a b h
    have h1 := congrArg (T.presheaf.map (homOfLE h).op)
      (Proj.awayXRatio_smul_polynomialCoordinateSection (R := ℂ) a b)
    rw [Scheme.Modules.map_smul] at h1
    have h2 : ∀ k, T.presheaf.map (homOfLE h).op
        (Proj.polynomialCoordinateSection (Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) (MvPolynomial.X a)) k) = x k :=
      fun k => Proj.res_polynomialCoordinateSection (homOfLE h) k
    rwa [h2, h2] at h1
  have hgen : V ≤ T.nonvanishingLocus (x i) := by
    show V ≤ T.nonvanishingLocus (Proj.polynomialCoordinateSection V i)
    rw [Proj.nonvanishingLocus_polynomialCoordinateSection]
    exact le_inf le_rfl hi
  refine (Scheme.Modules.injective_smul_of_le_nonvanishingLocus hgen) ?_
  show (_ * _) • x i = (1 : Γ(P, V)) • x i
  rw [one_smul, mul_smul, key i j hi, key j i hj]

/-- The comparison of the two models of projective space matches the standard charts. -/
theorem sdcd_preimage_basicOpen_snd (n : ℕ) (i : Fin (n + 1)) :
    (Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from _) :
        ProjectiveSpace (Fin (n + 1)) S ⟶
          Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift ℤ))) ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift ℤ))
        (MvPolynomial.X i) =
    (standardProjectiveComparison n).inv ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X i) := by
  letI : Algebra (ULift ℤ) ℂ :=
    ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom).toAlgebra
  have h : (Limits.pullback.snd (Limits.terminal.from S) (Limits.terminal.from _) :
      ProjectiveSpace (Fin (n + 1)) S ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift ℤ))) =
      (standardProjectiveComparison n).inv ≫
        Proj.projMap (Fin (n + 1)) (ULift ℤ) ℂ := by
    refine (Iso.eq_inv_comp (standardProjectiveComparison n)).mpr ?_
    exact standardProjectiveComparison_hom_snd n
  have h2 : Proj.projMap (Fin (n + 1)) (ULift ℤ) ℂ ⁻¹ᵁ
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift ℤ))
          (MvPolynomial.X i) =
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
        (MvPolynomial.X i) := by
    rw [Proj.projMap, Proj.map_preimage_basicOpen, Proj.gradedMap_X]
  rw [h]
  exact congrArg ((standardProjectiveComparison n).inv ⁻¹ᵁ ·) h2

/-- A section of a module over an open subscheme is determined by its pullback to it. -/
theorem sdcd_pullbackSections_opens_injective {X : Scheme.{0}} (U : X.Opens) (M : X.Modules)
    (h : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    Function.Injective (U.ι.pullbackSectionsLE M U ⊤ h) := by
  intro x y hxy
  have heq : U.ι ''ᵁ ⊤ = U := U.ι_image_top
  let r : Γ(M, U) → Γ(M, U.ι ''ᵁ ⊤) := M.presheaf.map (eqToHom heq).op
  have hr : Function.Injective r :=
    (ConcreteCategory.bijective_of_isIso (M.presheaf.map (eqToHom heq).op)).injective
  apply hr
  have key : ∀ z : Γ(M, U), ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M).app ⊤
      (r z) = U.ι.pullbackSectionsLE M U ⊤ h z := by
    intro z
    have h1 := Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv M U.ι ⊤
      (r z)
    rw [Stacks.AlgebraicGeometry.ModuleLimits.restrictAppIso_eq_refl] at h1
    exact h1.trans (Scheme.Hom.pullbackSectionsLE_map U.ι M U ⊤ h (eqToHom heq)
      (U.ι.preimage_image_eq ⊤).ge z)
  have hinj : Function.Injective
      (((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app M).app ⊤) :=
    (ConcreteCategory.bijective_of_isIso _).injective
  exact hinj ((key x).trans (hxy.trans (key y).symm))

/-- On a smooth complex scheme, two opens agreeing at every complex point are equal. -/
theorem sdcd_opens_eq_of_complexPoints {Z : Over S} [Smooth Z.hom] {U V : Z.left.Opens}
    (h : ∀ p : ComplexPoint Z, (p.left : S ⟶ Z.left) (default : S) ∈ U ↔
      (p.left : S ⟶ Z.left) (default : S) ∈ V) :
    U = V := by
  haveI : LocallyOfFiniteType Z.hom := inferInstance
  haveI : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace Z.hom
  have hclosed : ∀ pt : Z.left, pt ∈ closedPoints Z.left → (pt ∈ U ↔ pt ∈ V) := by
    intro pt hpt
    obtain ⟨f, hf1, hf2⟩ := HodgeAtoms.exists_specMap_eq_of_isClosed Z pt
      (mem_closedPoints_iff.mp hpt)
    let p : ComplexPoint Z := Over.homMk f hf2
    have hp : (p.left : S ⟶ Z.left) (default : S) = pt := by
      show f (default : S) = pt
      rw [show (default : S) = IsLocalRing.closedPoint ℂ from Subsingleton.elim _ _]
      exact hf1
    rw [← hp]
    exact h p
  have hU : (U : Set Z.left)ᶜ = closure ((U : Set Z.left)ᶜ ∩ closedPoints Z.left) :=
    (closure_inter_closedPoints (isClosed_compl_iff.mpr U.isOpen)).symm
  have hV : (V : Set Z.left)ᶜ = closure ((V : Set Z.left)ᶜ ∩ closedPoints Z.left) :=
    (closure_inter_closedPoints (isClosed_compl_iff.mpr V.isOpen)).symm
  have hcompl : (U : Set Z.left)ᶜ = (V : Set Z.left)ᶜ := by
    rw [hU, hV]
    congr 1
    ext pt
    simp only [Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨hptU, hptc⟩
      exact ⟨fun hV => hptU ((hclosed pt hptc).mpr hV), hptc⟩
    · rintro ⟨hptV, hptc⟩
      exact ⟨fun hU => hptV ((hclosed pt hptc).mp hU), hptc⟩
  apply SetLike.ext'
  ext pt
  constructor
  · intro hpt
    by_contra hV
    have hVc : pt ∈ (V : Set Z.left)ᶜ := hV
    rw [← hcompl] at hVc
    exact hVc hpt
  · intro hpt
    by_contra hU
    have hUc : pt ∈ (U : Set Z.left)ᶜ := hU
    rw [hcompl] at hUc
    exact hUc hpt

/-- At a complex point, a homogeneous coordinate section of `𝒪(1)` generates the stalk
exactly when the corresponding homogeneous coordinate of the point is nonzero. -/
theorem sdcd_mem_nonvanishingLocus_coord_iff {d : ℕ} {Y : Over S}
    (emb : Y ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S))
    (u : ComplexPoint Y → CoordinateSpace d) (hu : ∀ z, u z ≠ 0)
    (hemb : ∀ z, Point.map emb z = vectorToComplexPoint (n := d) (u z) (hu z))
    (z : ComplexPoint Y) (j : Fin (d + 1)) :
    emb.left ((z.left : S ⟶ Y.left) (default : S)) ∈
      (sdcdO1 d).obj.nonvanishingLocus (sdcdCoordSection d j) ↔ u z j ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero (u z) (hu z)
  have hpt : emb.left ((z.left : S ⟶ Y.left) (default : S)) =
      (vectorToComplexPoint (n := d) (u z) (hu z)).left (default : S) := by
    have h := congrArg (fun p : ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S)) =>
      p.left (default : S)) (hemb z)
    simpa [Point.map] using h
  rw [hpt, sdcd_nonvanishingLocus_coordSection]
  change (standardProjectiveComparison d).inv
      ((vectorToComplexPoint (n := d) (u z) (hu z)).left (default : S)) ∈
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (d + 1)) ℂ)
      (MvPolynomial.X j) ↔ u z j ≠ 0
  show ((vectorToProjectiveSpace (u z) (hu z) ≫ (standardProjectiveComparison d).inv)
      (default : S)) ∈ _ ↔ u z j ≠ 0
  rw [sdcd_inv_vectorToProjectiveSpace (u z) (hu z) i hi]
  exact sdcd_chart_mem_basicOpen_iff (u z) i j hi

end HodgeAtoms
