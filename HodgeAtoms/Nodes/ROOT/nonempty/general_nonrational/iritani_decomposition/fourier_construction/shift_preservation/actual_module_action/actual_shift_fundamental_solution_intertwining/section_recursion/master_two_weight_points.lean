module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.pullback_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.master_two_weight_projlin
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A complex point in the range of an open immersion lifts to its source. -/
theorem masterTwoWeight_exists_point_of_mem_range {V Y : Over S} (j : V ⟶ Y)
    [IsOpenImmersion j.left] (z : ComplexPoint Y) (hz : z.underlying ∈ Set.range j.left) :
    ∃ v : ComplexPoint V, Point.map j v = z := by
  have hr : Set.range z.left ⊆ Set.range j.left := by
    rintro y ⟨x, rfl⟩
    have hx : x = IsLocalRing.closedPoint ℂ := @Subsingleton.elim (PrimeSpectrum ℂ) _ x _
    subst hx
    exact hz
  have hf := IsOpenImmersion.lift_fac j.left z.left hr
  refine ⟨Over.homMk (IsOpenImmersion.lift j.left z.left hr) ?_, ?_⟩
  · rw [← Over.w j, ← Category.assoc, hf]
    exact Over.w z
  · exact Over.OverMorphism.ext hf

/-- A complex point given by a ring homomorphism on an affine open evaluates functions on that
open by the homomorphism. -/
theorem masterTwoWeight_evaluate_of_left_eq {Q : Over S} {U : Q.left.Opens}
    (hU : IsAffineOpen U) (p : ComplexPoint Q) (ρ : Γ(Q.left, U) ⟶ CommRingCat.of ℂ)
    (hp : p.left = Spec.map ρ ≫ hU.fromSpec) :
    p.underlying ∈ U ∧ ∀ s, Point.evaluate U s p = ρ.hom s := by
  have hmem : p.underlying ∈ U := by
    have h1 : p.underlying = p.left (IsLocalRing.closedPoint ℂ) := rfl
    have h2 : p.left (IsLocalRing.closedPoint ℂ) ∈ Set.range hU.fromSpec := by
      rw [hp]
      exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    rw [h1]
    rw [hU.range_fromSpec] at h2
    exact h2
  refine ⟨hmem, fun s => ?_⟩
  have hle := complexPoint_top_le_preimage p hmem
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).injective
  refine (complexPoint_inv_evaluate_eq_appLE U s p hle).trans ?_
  have key : ∀ (f : S ⟶ Q.left) (hf : f = Spec.map ρ ≫ hU.fromSpec)
      (h : (⊤ : Scheme.Opens S) ≤ f ⁻¹ᵁ U),
      f.appLE U ⊤ h = ρ ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv := by
    rintro f rfl h
    rw [Scheme.Hom.comp_appLE, IsAffineOpen.fromSpec_app_self, Category.assoc]
    refine (congrArg ((Scheme.ΓSpecIso Γ(Q.left, U)).inv ≫ ·)
      ((Spec.map ρ).map_appLE (U' := ⊤) (V := ⊤)
        (show (⊤ : Scheme.Opens S) ≤ Spec.map ρ ⁻¹ᵁ (hU.fromSpec ⁻¹ᵁ U) from h) _)).trans ?_
    refine (congrArg ((Scheme.ΓSpecIso Γ(Q.left, U)).inv ≫ ·)
      ((Spec.map ρ).appLE_eq_app (U := ⊤))).trans ?_
    exact (Scheme.ΓSpecIso_inv_naturality ρ).symm
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (key _ hp hle)) s

/-- Functions on an affine complex scheme which generate the unit ideal define a map to
projective space with these homogeneous coordinates. -/
theorem masterTwoWeight_exists_affine_coordinates {R : Type} [CommRing R]
    (f : Spec (CommRingCat.of R) ⟶ S) {d : ℕ} (x : Fin (d + 1) → R)
    (hx : Ideal.span (Set.range x) = ⊤) :
    ∃ m : Over.mk f ⟶ Over.mk (ProjectiveSpace.toBase (Fin (d + 1)) S),
      ∀ z : ComplexPoint (Over.mk f),
        ∃ hne : (fun i => (Spec.preimage z.left).hom (x i)) ≠ 0,
          Point.map m z = vectorToComplexPoint _ hne := by
  let φ : CommRingCat.of ℂ ⟶ CommRingCat.of R := Spec.preimage f
  let _ : Algebra ℂ R := φ.hom.toAlgebra
  have hφ : Spec.map (CommRingCat.ofHom (algebraMap ℂ R)) = f := Spec.map_preimage f
  refine ⟨Over.homMk (projectiveCoordinatePoint (R := ℂ) x hx)
    ((projectiveCoordinatePoint_toBase x hx).trans hφ), fun z => ?_⟩
  have hz : Spec.map (Spec.preimage z.left) = z.left := Spec.map_preimage z.left
  have hc : ∀ c : ℂ, (Spec.preimage z.left).hom (algebraMap ℂ R c) = c := by
    have h1 : φ ≫ Spec.preimage z.left = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hz, Spec.map_id]
      change z.left ≫ Spec.map (Spec.preimage f) = _
      rw [Spec.map_preimage]
      exact Over.w z
    intro c
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h1) c
  let ρ : R →ₐ[ℂ] ℂ := { (Spec.preimage z.left).hom with commutes' := hc }
  have hspan : Ideal.span (Set.range fun i => ρ (x i)) = ⊤ := by
    have h := congrArg (Ideal.map ρ.toRingHom) hx
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
    exact h
  have hne : (fun i => (Spec.preimage z.left).hom (x i)) ≠ 0 := by
    intro h0
    have h0' : (fun i => ρ (x i)) = 0 := h0
    rw [h0', Ideal.span_eq_bot.mpr (by rintro _ ⟨i, rfl⟩; rfl)] at hspan
    exact bot_ne_top hspan
  refine ⟨hne, Over.OverMorphism.ext ?_⟩
  rw [masterTwoWeight_vectorToComplexPoint_eq _ hne]
  refine Eq.trans ?_ (projectiveCoordinatePoint_map (R := ℂ) ρ x hx hspan)
  change z.left ≫ _ = Spec.map (CommRingCat.ofHom (Spec.preimage z.left).hom) ≫ _
  rw [CommRingCat.ofHom_hom, hz]
  rfl

/-- Maps on the members of an open cover of an integral complex scheme which agree at the
complex points of a nonempty open subset glue to a map to a separated target. -/
theorem masterTwoWeight_exists_glued_hom {Y P : Over S} [IsIntegral Y.left]
    [LocallyOfFiniteType Y.hom] [IsSeparated P.hom] [LocallyOfFiniteType P.hom]
    {ι : Type} (V : ι → Over S) (j : ∀ i, V i ⟶ Y) [∀ i, IsOpenImmersion (j i).left]
    (hcov : ∀ y : Y.left, ∃ i, y ∈ Set.range (j i).left) (m : ∀ i, V i ⟶ P)
    (O : Y.left.Opens) (hO : (O : Set Y.left).Nonempty)
    (h : ∀ i k (v : ComplexPoint (V i)) (w : ComplexPoint (V k)),
      Point.map (j i) v = Point.map (j k) w → (Point.map (j i) v).underlying ∈ O →
        Point.map (m i) v = Point.map (m k) w) :
    ∃ M : Y ⟶ P, ∀ i, j i ≫ M = m i := by
  choose idx hidx using hcov
  let 𝒰 : Y.left.OpenCover :=
    { I₀ := ι
      X := fun i => (V i).left
      f := fun i => (j i).left
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun y => ⟨idx y, hidx y⟩, fun i => inferInstance⟩ }
  have compat : ∀ i k : ι, pullback.fst (j i).left (j k).left ≫ (m i).left =
      pullback.snd (j i).left (j k).left ≫ (m k).left := by
    intro i k
    let W := pullback (j i).left (j k).left
    let a : W ⟶ (V i).left := pullback.fst _ _
    let b : W ⟶ (V k).left := pullback.snd _ _
    let q : W ⟶ Y.left := a ≫ (j i).left
    have hq : q = b ≫ (j k).left := pullback.condition
    have : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst _ _))
    have : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (a ≫ (j i).left))
    have : IsReduced W := isReduced_of_isOpenImmersion q
    have ha : a ≫ (V i).hom = q ≫ Y.hom := by
      rw [← Over.w (j i), ← Category.assoc]
    have hb : b ≫ (V k).hom = q ≫ Y.hom := by
      rw [hq, ← Over.w (j k), ← Category.assoc]
    have h1 : (a ≫ (m i).left) ≫ P.hom = q ≫ Y.hom := by
      rw [Category.assoc, Over.w (m i), ha]
    have h2 : (b ≫ (m k).left) ≫ P.hom = q ≫ Y.hom := by
      rw [Category.assoc, Over.w (m k), hb]
    have : LocallyOfFiniteType ((a ≫ (m i).left) ≫ P.hom) := by
      rw [h1]
      infer_instance
    refine ext_of_apply_eq (K := ℂ) P.hom ((q ⁻¹ᵁ O : W.Opens) : Set W)
      (q ⁻¹ᵁ O).isOpen.isLocallyClosed ?_ ?_ (h1.trans h2.symm)
    · intro x
      rw [mem_closure_iff]
      intro N hN hxN
      have hN' : IsOpen (q '' N) := q.isOpenEmbedding.isOpenMap N hN
      obtain ⟨y, ⟨n, hn, rfl⟩, hy⟩ := nonempty_preirreducible_inter hN' O.isOpen
        ⟨q x, x, hxN, rfl⟩ hO
      exact ⟨n, hn, hy⟩
    · intro x hxO hx
      have : LocallyOfFiniteType (q ≫ Y.hom) := inferInstance
      let t : S ⟶ W := pointOfClosedPoint (q ≫ Y.hom) x hx
      have ht : t ≫ q ≫ Y.hom = 𝟙 S := pointOfClosedPoint_comp (q ≫ Y.hom) x hx
      have htx : t (IsLocalRing.closedPoint ℂ) = x :=
        pointOfClosedPoint_apply (q ≫ Y.hom) x hx _
      let v : ComplexPoint (V i) := Over.homMk (t ≫ a) (by
        change (t ≫ a) ≫ (V i).hom = 𝟙 S
        rw [Category.assoc, ha, ht])
      let w : ComplexPoint (V k) := Over.homMk (t ≫ b) (by
        change (t ≫ b) ≫ (V k).hom = 𝟙 S
        rw [Category.assoc, hb, ht])
      have hvw : Point.map (j i) v = Point.map (j k) w := by
        apply Over.OverMorphism.ext
        change (t ≫ a) ≫ (j i).left = (t ≫ b) ≫ (j k).left
        rw [Category.assoc, Category.assoc, ← hq]
      have hu : (Point.map (j i) v).underlying ∈ O := by
        change ((t ≫ a) ≫ (j i).left) (IsLocalRing.closedPoint ℂ) ∈ O
        have h5 : ((t ≫ a) ≫ (j i).left) (IsLocalRing.closedPoint ℂ) =
            q (t (IsLocalRing.closedPoint ℂ)) := rfl
        rw [h5, htx]
        exact hxO
      have h4 := congrArg (fun p : ComplexPoint P => p.left (IsLocalRing.closedPoint ℂ))
        (h i k v w hvw hu)
      change ((t ≫ a) ≫ (m i).left) (IsLocalRing.closedPoint ℂ) =
        ((t ≫ b) ≫ (m k).left) (IsLocalRing.closedPoint ℂ) at h4
      have h5 : ((t ≫ a) ≫ (m i).left) (IsLocalRing.closedPoint ℂ) =
          (a ≫ (m i).left) (t (IsLocalRing.closedPoint ℂ)) := rfl
      have h6 : ((t ≫ b) ≫ (m k).left) (IsLocalRing.closedPoint ℂ) =
          (b ≫ (m k).left) (t (IsLocalRing.closedPoint ℂ)) := rfl
      rw [h5, h6, htx] at h4
      exact h4
  let M : Y.left ⟶ P.left := 𝒰.glueMorphisms (fun i => (m i).left) compat
  have hM : ∀ i : ι, (j i).left ≫ M = (m i).left := fun i =>
    𝒰.ι_glueMorphisms (fun i => (m i).left) compat i
  refine ⟨Over.homMk M (𝒰.hom_ext _ _ fun i => ?_), fun i => Over.OverMorphism.ext (hM i)⟩
  change (j i).left ≫ M ≫ P.hom = (j i).left ≫ Y.hom
  rw [← Category.assoc, hM, Over.w (m i), Over.w (j i)]

end HodgeAtoms
