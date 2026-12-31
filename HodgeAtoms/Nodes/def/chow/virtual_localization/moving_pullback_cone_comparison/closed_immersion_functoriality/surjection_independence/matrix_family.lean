module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.AlgebraicGeometry.Restrict

/-!
# A line family of closed immersions into an affine space bundle

If two maps to an affine space bundle differ by a linear endomorphism, then the family joining them
is a closed immersion near the end where the map is one.
-/

public section

set_option autoImplicit false

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Let `V ⟶ U` be an affine space bundle with linear coordinates `coord`, let `φ : C ⟶ V` be a closed
immersion over `U`, and let `A` be a matrix of functions on `U`. The map
`C × A¹ ⟶ V × A¹` with coordinates `(1 - t) φ + t A φ` is a closed immersion over a neighbourhood of each
point with `t = 0`. -/
theorem exists_isClosedImmersion_line_family {U C V Ct Vt : Scheme.{u}} {I : Type} [Fintype I]
    [DecidableEq I] (πV : V ⟶ U) (ζ : C ⟶ U)
    -- the linear coordinates of `V`
    (coord : ∀ {S : Scheme.{u}}, (S ⟶ V) → I → Γ(S, ⊤))
    (coord_comp : ∀ {S S' : Scheme.{u}} (f : S' ⟶ S) (g : S ⟶ V),
      coord (f ≫ g) = f.appTop ∘ coord g)
    (coord_univ : ∀ {S : Scheme.{u}} (s : S ⟶ U) (x : I → Γ(S, ⊤)),
      ∃! g : S ⟶ V, g ≫ πV = s ∧ coord g = x)
    (φ : C ⟶ V) (hφ : φ ≫ πV = ζ) (closed : IsClosedImmersion φ) (A : Matrix I I Γ(U, ⊤))
    -- the products with the line
    (fC : Ct ⟶ C) (tC : Γ(Ct, ⊤)) (fV : Vt ⟶ V) (tV : Γ(Vt, ⊤))
    (univC : ∀ {S : Scheme.{u}} (g : S ⟶ C) (t : Γ(S, ⊤)), ∃! k : S ⟶ Ct, k ≫ fC = g ∧ k.appTop tC = t)
    (univV : ∀ {S : Scheme.{u}} (g : S ⟶ V) (t : Γ(S, ⊤)), ∃! k : S ⟶ Vt, k ≫ fV = g ∧ k.appTop tV = t)
    -- the family
    (h : Ct ⟶ Vt) (ht : h.appTop tV = tC) (hπ : h ≫ fV ≫ πV = fC ≫ ζ)
    (hc : coord (h ≫ fV) = (1 - tC) • coord (fC ≫ φ) +
      tC • (A.map (fC ≫ ζ).appTop).mulVec (coord (fC ≫ φ)))
    (x : Vt) (hx : x ∉ Vt.basicOpen tV) :
    ∃ O : Vt.Opens, x ∈ O ∧ IsClosedImmersion (h ∣_ O) := by
  -- the matrix of the family at a test scheme
  let M : ∀ {S : Scheme.{u}}, (S ⟶ Vt) → Matrix I I Γ(S, ⊤) := fun s =>
    (1 - s.appTop tV) • 1 + (s.appTop tV) • A.map (s ≫ fV ≫ πV).appTop
  have M_comp : ∀ {S S' : Scheme.{u}} (f : S' ⟶ S) (s : S ⟶ Vt),
      M (f ≫ s) = (M s).map f.appTop := by
    intro S S' f s
    have h1 : (f ≫ s).appTop tV = f.appTop (s.appTop tV) := by
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have h2 : ∀ a, ((f ≫ s) ≫ fV ≫ πV).appTop a = f.appTop ((s ≫ fV ≫ πV).appTop a) := fun a => by
      rw [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    ext i j
    simp only [M, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, h1, h2, smul_eq_mul,
      map_add, map_mul, map_sub, map_one]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq, map_one]
    · simp only [Matrix.one_apply_ne hij, map_zero]
  -- the matrix only depends on `t` and on the point of `U`
  have M_congr : ∀ {S : Scheme.{u}} (s s' : S ⟶ Vt), s.appTop tV = s'.appTop tV →
      s ≫ fV ≫ πV = s' ≫ fV ≫ πV → M s = M s' := by
    intro S s s' h1 h2
    simp only [M, h1, h2]
  -- the closed immersion `φ × A¹`
  obtain ⟨h', ⟨h'V, h't⟩, -⟩ := univV (fC ≫ φ) tC
  have sq : IsPullback fC h' φ fV := by
    refine ⟨⟨h'V.symm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => (univC s.fst (s.snd.appTop tV)).choose)
      ?_ ?_ ?_⟩⟩
    · intro s
      exact (univC s.fst (s.snd.appTop tV)).choose_spec.1.1
    · intro s
      have H := (univC s.fst (s.snd.appTop tV)).choose_spec.1
      refine (univV (s.fst ≫ φ) (s.snd.appTop tV)).unique ⟨?_, ?_⟩ ⟨s.condition.symm, rfl⟩
      · rw [Category.assoc, h'V, ← Category.assoc, H.1]
      · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h't, H.2]
    · intro s m h1 h2
      refine (univC s.fst (s.snd.appTop tV)).unique ⟨h1, ?_⟩
        (univC s.fst (s.snd.appTop tV)).choose_spec.1
      rw [← h2, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h't]
  have closed' : IsClosedImmersion h' := MorphismProperty.of_isPullback sq closed
  have h'π : h' ≫ fV ≫ πV = fC ≫ ζ := by rw [← Category.assoc, h'V, Category.assoc, hφ]
  -- the family is `φ × A¹` followed by the matrix
  have hcoord : ∀ {S : Scheme.{u}} (c : S ⟶ Ct),
      coord (c ≫ h ≫ fV) = (M (c ≫ h')).mulVec (coord (c ≫ h' ≫ fV)) := by
    intro S c
    have h0 : coord (h ≫ fV) = (M h').mulVec (coord (h' ≫ fV)) := by
      rw [hc, h'V]
      simp only [M, h't, h'π, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [coord_comp, h0, M_comp, coord_comp c]
    ext i
    exact RingHom.map_mulVec c.appTop.hom (M h') (coord (h' ≫ fV)) i
  let f : Γ(Vt, ⊤) := (M (𝟙 Vt)).det
  let O : Vt.Opens := Vt.basicOpen f
  refine ⟨O, ?_, ?_⟩
  · -- the determinant is `1` where `t = 0`
    obtain ⟨c, hf⟩ : ∃ c, f = 1 - tV * c := by
      let B := A.map (𝟙 Vt ≫ fV ≫ πV).appTop
      have hM : M (𝟙 Vt) = 1 + tV • (B - 1) := by
        have h1 : (𝟙 Vt : Vt ⟶ Vt).appTop tV = tV := by simp
        simp only [M, h1, B, sub_smul, one_smul, smul_sub]
        abel
      refine ⟨-((B - 1).trace + ((1 + (Polynomial.X : Polynomial Γ(Vt, ⊤)) •
        (B - 1).map Polynomial.C).det).divX.divX.eval tV * tV), ?_⟩
      change (M (𝟙 Vt)).det = _
      rw [hM, Matrix.det_one_add_smul]
      ring
    rw [Scheme.mem_basicOpen_top, hf, map_sub, map_one]
    rw [Scheme.mem_basicOpen_top] at hx
    refine IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ fun hu => hx ?_
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  · have unit : ∀ {S : Scheme.{u}} (y : S ⟶ O.toScheme), IsUnit (M (y ≫ O.ι)).det := by
      intro S y
      have h0 : IsUnit (O.ι.appTop f) := by
        have hpre := O.ι.preimage_basicOpen_top f
        rw [Scheme.Opens.ι_preimage_self] at hpre
        refine O.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun x hx => ?_
        have hmem : x ∈ O.toScheme.basicOpen (O.ι.appTop.hom f) := by
          rw [← hpre]
          exact hx
        exact (RingedSpace.mem_basicOpen _ _ x hx).1 hmem
      have h4 : (M (y ≫ O.ι)).det = y.appTop (O.ι.appTop f) := by
        have h5 : M (y ≫ O.ι) = (M (𝟙 Vt)).map (y ≫ O.ι).appTop := by
          rw [← M_comp, Category.comp_id]
        rw [h5]
        refine (RingHom.map_det (y ≫ O.ι).appTop.hom (M (𝟙 Vt))).symm.trans ?_
        exact congrArg (fun k => k.hom f) (Scheme.Hom.comp_appTop y O.ι)
      rw [h4]
      exact h0.map y.appTop.hom
    obtain ⟨g, ⟨gπ, gc⟩, -⟩ := coord_univ (O.ι ≫ fV ≫ πV) ((M O.ι)⁻¹.mulVec (coord (O.ι ≫ fV)))
    obtain ⟨n, ⟨nV, nt⟩, -⟩ := univV g (O.ι.appTop tV)
    have nπ : n ≫ fV ≫ πV = O.ι ≫ fV ≫ πV := by rw [← Category.assoc, nV, gπ]
    have Mn : ∀ {S : Scheme.{u}} (y : S ⟶ O.toScheme), M (y ≫ n) = M (y ≫ O.ι) := by
      intro S y
      refine M_congr _ _ ?_ (by simp only [Category.assoc, nπ])
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        CommRingCat.comp_apply, nt]
    -- the inverse matrix undoes the matrix
    have ncoord : ∀ {S : Scheme.{u}} (y : S ⟶ O.toScheme),
        (M (y ≫ O.ι)).mulVec (coord (y ≫ n ≫ fV)) = coord (y ≫ O.ι ≫ fV) := by
      intro S y
      have h0 : (M O.ι).mulVec (coord (n ≫ fV)) = coord (O.ι ≫ fV) := by
        have hu : IsUnit (M O.ι).det := by simpa using unit (𝟙 O.toScheme)
        rw [nV, gc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
      rw [M_comp, coord_comp y (n ≫ fV), coord_comp y (O.ι ≫ fV), ← h0]
      ext i
      exact (RingHom.map_mulVec y.appTop.hom (M O.ι) (coord (n ≫ fV)) i).symm
    have key : ∀ {S : Scheme.{u}} (c : S ⟶ Ct) (y : S ⟶ O.toScheme),
        c ≫ h' = y ≫ n ↔ c ≫ h = y ≫ O.ι := by
      intro S c y
      have tc : (c ≫ h').appTop tV = (c ≫ h).appTop tV := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          CommRingCat.comp_apply, h't, ht]
      have ty : (y ≫ n).appTop tV = (y ≫ O.ι).appTop tV := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          CommRingCat.comp_apply, nt]
      have πc : c ≫ h' ≫ fV ≫ πV = c ≫ h ≫ fV ≫ πV := by rw [h'π, hπ]
      have πy : y ≫ n ≫ fV ≫ πV = y ≫ O.ι ≫ fV ≫ πV := by rw [nπ]
      constructor
      · intro H
        have hV : (c ≫ h) ≫ fV = (y ≫ O.ι) ≫ fV := by
          refine (coord_univ ((y ≫ O.ι) ≫ fV ≫ πV) (coord ((y ≫ O.ι) ≫ fV))).unique
            ⟨?_, ?_⟩ ⟨by simp only [Category.assoc], rfl⟩
          · simp only [Category.assoc]
            rw [← πc, ← πy, ← Category.assoc c, H, Category.assoc]
          · have h1 := hcoord c
            rw [H, Mn, ← Category.assoc c h' fV, H, Category.assoc, ncoord y] at h1
            simpa only [Category.assoc] using h1
        exact (univV ((y ≫ O.ι) ≫ fV) ((y ≫ O.ι).appTop tV)).unique
          ⟨hV, by rw [← tc, H, ty]⟩ ⟨rfl, rfl⟩
      · intro H
        have hV : (c ≫ h') ≫ fV = (y ≫ n) ≫ fV := by
          refine (coord_univ ((y ≫ n) ≫ fV ≫ πV) (coord ((y ≫ n) ≫ fV))).unique
            ⟨?_, ?_⟩ ⟨by simp only [Category.assoc], rfl⟩
          · simp only [Category.assoc]
            rw [πc, πy, ← Category.assoc c, H, Category.assoc]
          · have hM : M (c ≫ h') = M (y ≫ O.ι) := by
              refine M_congr _ _ (by rw [tc, H]) ?_
              simp only [Category.assoc]
              rw [πc, ← Category.assoc c, H, Category.assoc]
            have h1 := hcoord c
            rw [← Category.assoc c h fV, H, Category.assoc, ← ncoord y, hM] at h1
            have h2 := congrArg ((M (y ≫ O.ι))⁻¹.mulVec) h1
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (unit y),
              Matrix.one_mulVec, Matrix.one_mulVec] at h2
            simpa only [Category.assoc] using h2.symm
        exact (univV ((y ≫ n) ≫ fV) ((y ≫ n).appTop tV)).unique
          ⟨hV, by rw [tc, H, ty]⟩ ⟨rfl, rfl⟩
    have sq' : IsPullback (h ⁻¹ᵁ O).ι (h ∣_ O) h' n := by
      have sq0 := (isPullback_morphismRestrict h O).flip
      refine ⟨⟨(key _ _).2 sq0.w⟩, ⟨PullbackCone.IsLimit.mk _
        (fun s => sq0.lift s.fst s.snd ((key _ _).1 s.condition))
        (fun s => sq0.lift_fst _ _ _) (fun s => sq0.lift_snd _ _ _)
        (fun s m h1 h2 => sq0.hom_ext (h1.trans (sq0.lift_fst _ _ _).symm)
          (h2.trans (sq0.lift_snd _ _ _).symm))⟩⟩
    exact MorphismProperty.of_isPullback sq' closed'

end HodgeAtoms
