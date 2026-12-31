module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.compactification_neighborhood_retraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.fiber_subset_neighborhood_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.fiber_sphere_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.detect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.total_curve_reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.projective_line_homology_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Analytification
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- Suppose that for each component of a fiber of a genus-zero marked map there is a map of
the marked curve to the projective line of degree one on that component and zero on the others.
Then for all nearby base points the component spheres have the same total homology class in
the marked curve as the spheres of the given fiber. -/
theorem exists_open_stableMapHomologyClass_eq_of_degreeMatrix (Y : Over B) {S : Over B}
    [AlgebraicGeometry.IsIntegral S.left] [QuasiCompact S.hom] [SmoothOfRelativeDimension 1 S.hom]
    [IsAffine S.left] (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n) (b₀ : ComplexPoint S)
    [AlgebraicGeometry.IsProjective ξ.of.obj.curve.toBase]
    (h : ∀ v : complexFiberComponents Y n ξ b₀, Over.mk (ξ.of.obj.curve.toBase ≫ S.hom) ⟶ P)
    (hdeg : ∀ (p' : ComplexFiberParametrization Y n ξ b₀) (v : complexFiberComponents Y n ξ b₀),
      letI : (ℙ(Fin 2; B)).Over B := ⟨ProjectiveSpace.toBase (Fin 2) B⟩
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          ((((p'.iso v).hom : (P).left ⟶ _) ≫
            ((pullback ξ.of.obj.curve.toBase b₀.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p'.component v)).ι ≫
            (pullback ξ.of.obj.curve.toBase b₀.left).fromGenericPointScheme.fromNormalization ≫
            pullback.fst ξ.of.obj.curve.toBase b₀.left) ≫ (h v).left)).obj projectiveLineO1) = 1) ∧
      ∀ w : complexFiberComponents Y n ξ b₀, w ≠ v →
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          ((((p'.iso w).hom : (P).left ⟶ _) ≫
            ((pullback ξ.of.obj.curve.toBase b₀.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
              (p'.component w)).ι ≫
            (pullback ξ.of.obj.curve.toBase b₀.left).fromGenericPointScheme.fromNormalization ≫
            pullback.fst ξ.of.obj.curve.toBase b₀.left) ≫ (h v).left)).obj projectiveLineO1) = 0) :
    ∃ V : Set (ComplexPoint S), IsOpen V ∧ b₀ ∈ V ∧ ∀ b ∈ V,
      ∀ (p : ComplexFiberParametrization Y n ξ b) (p₀ : ComplexFiberParametrization Y n ξ b₀)
        (ν : complexFiberComponents Y n ξ b → (P ⟶ Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)))
        (ν' : complexFiberComponents Y n ξ b₀ → (P ⟶ Over.mk (ξ.of.obj.curve.toBase ≫ S.hom))),
        (∀ v, (ν v).left = (p.iso v).hom ≫
          ((pullback ξ.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
            (p.component v)).ι ≫
          (pullback ξ.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization ≫
          pullback.fst ξ.of.obj.curve.toBase b.left) →
        (∀ v, (ν' v).left = (p₀.iso v).hom ≫
          ((pullback ξ.of.obj.curve.toBase b₀.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
            (p₀.component v)).ι ≫
          (pullback ξ.of.obj.curve.toBase b₀.left).fromGenericPointScheme.fromNormalization ≫
          pullback.fst ξ.of.obj.curve.toBase b₀.left) →
        stableMapHomologyClass (Over.mk (ξ.of.obj.curve.toBase ≫ S.hom))
            (complexFiberComponents Y n ξ b) (fun v => Point.continuousMap (ν v)) =
          stableMapHomologyClass (Over.mk (ξ.of.obj.curve.toBase ≫ S.hom))
            (complexFiberComponents Y n ξ b₀) (fun v => Point.continuousMap (ν' v)) := by
  classical
  have : SmoothOfRelativeDimension 1 (P).hom := projective_space_smooth_relative_dimension 1
  have : AlgebraicGeometry.IsProjective (P).hom :=
    ⟨⟨{ ambientDimension := 1
        immersion := 𝟙 (P).left
        immersion_toBase := Category.id_comp _ }⟩⟩
  have : ConnectedSpace (P).left := projective_line_connected
  letI : (ℙ(Fin 2; B)).Over B := ⟨ProjectiveSpace.toBase (Fin 2) B⟩
  have : PrestableFamily ξ.of.obj.curve.toBase := ξ.of.obj.curve.prestableFamily
  let q : Over.mk (ξ.of.obj.curve.toBase ≫ S.hom) ⟶ S := Over.homMk ξ.of.obj.curve.toBase rfl
  have : PrestableFamily q.left := inferInstanceAs (PrestableFamily ξ.of.obj.curve.toBase)
  have : AlgebraicGeometry.IsProjective q.left :=
    inferInstanceAs (AlgebraicGeometry.IsProjective ξ.of.obj.curve.toBase)
  have : AlgebraicGeometry.IsReduced (Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)).left :=
    isReduced_total_of_prestableFamily ξ.of.obj.curve.toBase
  obtain ⟨U, hUopen, hNU, r, hr⟩ := exists_open_neighborhood_retraction_complexFiber q b₀
  obtain ⟨U₁, hU₁open, hbU₁, hU₁sub⟩ :=
    exists_isOpen_complexFiber_subset_of_isProjective q hUopen hNU
  have hδ : ∀ v : complexFiberComponents Y n ξ b₀, ∃ δ : S.left → ℤ, IsLocallyConstant δ ∧
      ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left) (x : Spec (.of K)),
        HilbertGraph.fiberEulerDegree ξ.of.obj.curve.toBase (h v).left projectiveLineO1 K s =
          δ (s x) :=
    fun v => HilbertGraph.fiberEulerDegree_locallyConstant ξ.of.obj.curve (h v).left
      projectiveLineO1
  choose δ hδlc hδ using hδ
  set W : Set (ComplexPoint S) := ⋂ v, Point.underlying ⁻¹' (δ v ⁻¹' {δ v b₀.underlying}) with hW
  have hWopen : IsOpen W := isOpen_iInter_of_finite fun v =>
    ((hδlc v).isOpen_fiber _).preimage (ComplexPoint.continuous_underlying_to_zariski S)
  refine ⟨U₁ ∩ W, hU₁open.inter hWopen, ⟨hbU₁, Set.mem_iInter.2 fun v => rfl⟩, ?_⟩
  rintro b ⟨hbU, hbW⟩ p p₀ ν ν' hν hν'
  have hfib : ∀ (c : ComplexPoint S) (v : complexFiberComponents Y n ξ b₀),
      HilbertGraph.fiberEulerDegree ξ.of.obj.curve.toBase (h v).left projectiveLineO1 ℂ c.left =
        δ v c.underlying := fun c v => hδ v ℂ c.left (IsLocalRing.closedPoint ℂ)
  have hsumdeg : ∀ v : complexFiberComponents Y n ξ b₀,
      ∑ j : complexFiberComponents Y n ξ b,
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback ((ν j).left ≫ (h v).left)).obj
            projectiveLineO1) = 1 := by
    intro v
    simp only [hν]
    have hv : δ v b.underlying = δ v b₀.underlying := Set.mem_iInter.1 hbW v
    rw [sum_eulerDegree_eq_fiberEulerDegree n ξ b p (h v), hfib, hv, ← hfib,
      ← sum_eulerDegree_eq_fiberEulerDegree n ξ b₀ p₀ (h v)]
    rw [Finset.sum_eq_single v]
    · exact (hdeg p₀ v).1
    · exact fun w _ hw => (hdeg p₀ v).2 w hw
    · exact fun hv => (hv (Finset.mem_univ v)).elim
  have hnu : ∀ j, Set.range (Point.continuousMap (ν j)) ⊆ U := by
    rintro j _ ⟨x, rfl⟩
    refine hU₁sub b hbU ?_
    change Point.map q (Point.map (ν j) x) = b
    apply Over.OverMorphism.ext
    change (x.left ≫ (ν j).left) ≫ ξ.of.obj.curve.toBase = b.left
    have hj : ((p.iso j).hom ≫
        ((pullback ξ.of.obj.curve.toBase b.left).fromGenericPointScheme.normalization.irreducibleComponentOpen
          (p.component j)).ι ≫
        (pullback ξ.of.obj.curve.toBase b.left).fromGenericPointScheme.fromNormalization) ≫
        pullback.snd ξ.of.obj.curve.toBase b.left = (P).hom := by
      simp only [Category.assoc]
      exact p.iso_over j
    have hx : x.left ≫ (P).hom = 𝟙 B := x.w
    have hj' : (ν j).left ≫ ξ.of.obj.curve.toBase = (P).hom ≫ b.left := by
      rw [hν j, ← hj]
      simp only [Category.assoc, pullback.condition]
    rw [Category.assoc, hj', ← Category.assoc, hx]
    exact Category.id_comp _
  obtain ⟨ν₀, F, hF, hν₀, hsurj⟩ :=
    exists_fiber_sphereMaps_homologyTwo_surjective Y n ξ b₀ p₀ ν' hν'
  have hcomp : ∀ w, (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(↥(Point.map q ⁻¹' {b₀}), ComplexPoint (Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)))).comp
          (ν₀ w) = Point.continuousMap (ν' w) :=
    fun w => ContinuousMap.ext fun x => hν₀ w x
  obtain ⟨hgen, hc⟩ := projectiveLine_integralHomology_two_generator
  set c : AlgebraicTopology.Singular.IntegralSingularHomology 2 ↥(TopCat.of (ComplexPoint P)) :=
    (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint P)) 2).symm
      (Classical.choose (integral_complex_fundamental_class 1 P)) with hcdef
  have hmat : ∀ v w : complexFiberComponents Y n ξ b₀,
      IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap (h v)))
        (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap (ν' w))) c) =
        (if v = w then (1 : ℤ) else 0) • c := by
    intro v w
    have h1 := projectiveLine_sum_integralHomologyMap_eq_sum_eulerDegree_smul
      (ι := Unit) (fun _ => ν' w) (h v)
    simp only [Finset.univ_unique, Finset.sum_singleton] at h1
    refine h1.trans ?_
    congr 1
    rw [hν' w]
    split_ifs with hvw
    · subst hvw
      exact (hdeg p₀ v).1
    · exact (hdeg p₀ v).2 w (Ne.symm hvw)
  have hsum : ∀ v : complexFiberComponents Y n ξ b₀,
      ∑ j, IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap (h v)))
        (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap (ν j))) c) =
          c := by
    intro v
    have h1 := projectiveLine_sum_integralHomologyMap_eq_sum_eulerDegree_smul ν (h v)
    rw [hsumdeg v, one_zsmul, map_sum] at h1
    exact h1
  have hmat' : ∀ v w : complexFiberComponents Y n ξ b₀,
      IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap (h v)))
        (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom
          ((⟨Subtype.val, continuous_subtypeVal⟩ :
            C(↥(Point.map q ⁻¹' {b₀}),
              ComplexPoint (Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)))).comp (ν₀ w))) c) =
        (if v = w then (1 : ℤ) else 0) • c := fun v w => by
    rw [hcomp w]
    exact hmat v w
  have hkey := sum_integralHomologyMap_eq_of_detect r hr ν₀
    (fun v => Point.continuousMap (h v)) F hF c hgen hc hmat'
    (fun j => Point.continuousMap (ν j)) hnu hsum hsurj
  simp only [hcomp] at hkey
  obtain ⟨c₁, hc₁, h₁⟩ := stableMapHomologyClass_exists_fundamental
    (Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)) (complexFiberComponents Y n ξ b)
    (fun v => Point.continuousMap (ν v))
  obtain ⟨c₂, hc₂, h₂⟩ := stableMapHomologyClass_exists_fundamental
    (Over.mk (ξ.of.obj.curve.toBase ≫ S.hom)) (complexFiberComponents Y n ξ b₀)
    (fun v => Point.continuousMap (ν' v))
  have e₁ : c₁ = Classical.choose (integral_complex_fundamental_class 1 P) :=
    (integral_complex_fundamental_class 1 P).unique hc₁
      (Classical.choose_spec (integral_complex_fundamental_class 1 P)).1
  have e₂ : c₂ = Classical.choose (integral_complex_fundamental_class 1 P) :=
    (integral_complex_fundamental_class 1 P).unique hc₂
      (Classical.choose_spec (integral_complex_fundamental_class 1 P)).1
  rw [h₁, h₂, e₁, e₂]
  simp only [IntegralKronecker.integralHomologyMap_def] at hkey
  exact hkey
end HodgeAtoms
