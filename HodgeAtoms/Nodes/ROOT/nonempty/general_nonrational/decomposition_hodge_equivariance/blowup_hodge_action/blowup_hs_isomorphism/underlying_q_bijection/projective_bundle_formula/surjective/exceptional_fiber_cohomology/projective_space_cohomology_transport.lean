module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.GradedAlgebra.DirectSum
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».integral_line_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.projective_space_cohomology_ring
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import Mathlib.RingTheory.Polynomial.DegreeLT

public section

namespace HodgeAtoms

/-- Transfer the truncated projective-space cohomology presentation and its power basis along a
homeomorphism that carries the standard generator to the specified degree-two class. -/
@[blueprint "projective_space_cohomology_transport"]
theorem projectiveSpaceCohomologyTransport
    (r : ℕ) (hr : 1 ≤ r) (X : TopCat.{0})
    (e : TauCeti.ComplexProjectiveSpace (r - 1) ≃ₜ X)
    (p : X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) :
    let Xcp : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace (r - 1))
    let c₁cp := integralLineFirstChernClass
      (TauCeti.ComplexProjectiveSpace (r - 1)) ℂ
      (HodgeAtoms.weightOneLineBundle (r - 1)).Fiber (Module.finrank_self ℂ)
    let hcp : Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
      (HodgeAtoms.integralCoefficientMap Xcp 2).hom c₁cp
    let eTop : Xcp ⟶ X := TopCat.ofHom ⟨e, e.continuous⟩
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) eTop 2).hom p = hcp →
    let H : ℕ → Type := fun k ↦
      X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let w : Unit → ℕ := fun _ ↦ 2
    letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
      MvPolynomial.weightedGradedAlgebra ℚ w
    let I : HomogeneousIdeal (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
      ⟨Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r},
        Ideal.isHomogeneous_span_singleton _ ⟨r • 2, by
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
          exact (MvPolynomial.isWeightedHomogeneous_X ℚ w ()).pow r⟩⟩
    letI : GradedAlgebra I.quotientGrading :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
    (∃ φ : I.quotientGrading →ₐᵍ[ℚ] DirectSum.summand ℚ H,
      φ (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) = DirectSum.of H 2 p ∧
      Function.Bijective φ) ∧
    (∃ b : Module.Basis (Fin r) ℚ (DirectSum ℕ H),
      ∀ k : Fin r,
        b k = (DirectSum.of H 2 p) ^ k.val ∧
        b k ∈ DirectSum.summand ℚ H (2 * k.val)) := by
  intro Xcp c₁cp hcp eTop hclass H w I
  letI : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule ℚ w) :=
    MvPolynomial.weightedGradedAlgebra ℚ w
  letI : GradedAlgebra I.quotientGrading :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece _ _ I.isHomogeneous
  classical
  -- The two pullback algebra homomorphisms along `e` and its inverse.
  let eInvTop : X ⟶ Xcp := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  let Ψalg := ordinaryCohomologyPullback ℚ eInvTop.hom
  let Φalg := ordinaryCohomologyPullback ℚ eTop.hom
  have hΨof : ∀ (i : ℕ) (a : Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) i),
      Ψalg (DirectSum.of (fun n ↦ Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) i a) =
      DirectSum.of (fun n ↦ X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) i ((TopCat.singularCohomologyMap eInvTop i).hom a) := by
    intro i a
    have h := DFunLike.congr_fun (ordinaryCohomologyPullback_toLinearMap ℚ eInvTop)
      (DirectSum.of (fun n ↦ Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) i a)
    rw [DirectSum.lmap_of] at h
    exact h
  have hΦof : ∀ (i : ℕ) (b : X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) i),
      Φalg (DirectSum.of (fun n ↦ X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) i b) =
      DirectSum.of (fun n ↦ Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) i ((TopCat.singularCohomologyMap eTop i).hom b) := by
    intro i b
    have h := DFunLike.congr_fun (ordinaryCohomologyPullback_toLinearMap ℚ eTop)
      (DirectSum.of (fun n ↦ X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) i b)
    rw [DirectSum.lmap_of] at h
    exact h
  have hcomp1 : CategoryTheory.CategoryStruct.comp eInvTop eTop =
      CategoryTheory.CategoryStruct.id X := by
    ext x
    exact e.apply_symm_apply x
  have hcomp2 : CategoryTheory.CategoryStruct.comp eTop eInvTop =
      CategoryTheory.CategoryStruct.id Xcp := by
    ext x
    exact e.symm_apply_apply x
  have hinv1 : ∀ (n : ℕ) (a : Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n),
      (TopCat.singularCohomologyMap eTop n).hom
        ((TopCat.singularCohomologyMap eInvTop n).hom a) = a := by
    intro n a
    have h := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) eTop eInvTop n
    rw [hcomp2, TopCat.singularCohomologyMap_id] at h
    have ha := CategoryTheory.ConcreteCategory.congr_hom h a
    simpa using ha.symm
  have hinv2 : ∀ (n : ℕ) (b : X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n),
      (TopCat.singularCohomologyMap eInvTop n).hom
        ((TopCat.singularCohomologyMap eTop n).hom b) = b := by
    intro n b
    have h := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℚ ℚ) (k := ℚ)
      (M := ModuleCat.of ℚ ℚ) eInvTop eTop n
    rw [hcomp1, TopCat.singularCohomologyMap_id] at h
    have ha := CategoryTheory.ConcreteCategory.congr_hom h b
    simpa using ha.symm
  have hleft : ∀ x : DirectSum ℕ (fun n ↦ Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n), Φalg (Ψalg x) = x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i a => rw [hΨof, hΦof, hinv1]
    | add x y hx hy => simp [map_add, hx, hy]
  have hright : ∀ x : DirectSum ℕ (fun n ↦ X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n), Ψalg (Φalg x) = x := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i b => rw [hΦof, hΨof, hinv2]
    | add x y hx hy => simp [map_add, hx, hy]
  have hΨbij : Function.Bijective Ψalg :=
    ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩
  -- The pullback along `e.symm` as a graded algebra homomorphism.
  let Ψgraded : DirectSum.summand ℚ (fun n ↦ Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) →ₐᵍ[ℚ]
      DirectSum.summand ℚ (fun n ↦ X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) :=
    { toAlgHom := Ψalg
      map_mem := by
        intro i x hx
        obtain ⟨a, rfl⟩ := DirectSum.mem_summand.mp hx
        change Ψalg (DirectSum.of _ i a) ∈ DirectSum.summand ℚ _ i
        rw [hΨof]
        exact DirectSum.of_mem_summand (R := ℚ) _ _ }
  -- The standard presentation for `ℂℙ^{r-1}` and the generator class identification.
  obtain ⟨φcp, hφcp, hφcpbij⟩ := projectiveSpaceCohomologyRing r hr
  have hp : (TopCat.singularCohomologyMap eInvTop 2).hom hcp = p :=
    (congrArg (TopCat.singularCohomologyMap eInvTop 2).hom hclass).symm.trans (hinv2 2 p)
  have hΨhcp : Ψalg (DirectSum.of (fun n ↦ Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) 2 hcp) =
      DirectSum.of (fun n ↦ X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) 2 p := by
    rw [hΨof, hp]
  have hφcp' : φcp (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) =
      DirectSum.of (fun n ↦ Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) 2 hcp := hφcp
  have hφX : (Ψgraded.comp φcp) (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) =
      DirectSum.of H 2 p :=
    (congrArg Ψgraded hφcp').trans hΨhcp
  have hφXbij : Function.Bijective (Ψgraded.comp φcp) := hΨbij.comp hφcpbij
  -- The power basis of the quotient `ℚ[X]/(X^r)`, via `Polynomial.degreeLT`.
  have hbqexists : ∃ b : Module.Basis (Fin r) ℚ
        (MvPolynomial Unit ℚ ⧸ Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r}),
      ∀ k : Fin r, b k =
        (Ideal.Quotient.mk _ (MvPolynomial.X ())) ^ k.val := by
    let fL : (Polynomial.degreeLT ℚ r) →ₗ[ℚ]
        (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ r}) :=
      ((Ideal.Quotient.mkₐ ℚ (Ideal.span {(Polynomial.X : Polynomial ℚ) ^ r})).toLinearMap).comp
        (Polynomial.degreeLT ℚ r).subtype
    have hfLapply : ∀ p : Polynomial.degreeLT ℚ r,
        fL p = Ideal.Quotient.mk _ (p : Polynomial ℚ) := fun p ↦ rfl
    have hfLbij : Function.Bijective fL := by
      constructor
      · intro p q hpq
        rw [hfLapply, hfLapply] at hpq
        have hdvd : Polynomial.X ^ r ∣ (p : Polynomial ℚ) - (q : Polynomial ℚ) :=
          Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hpq)
        apply Subtype.ext
        by_contra hne
        have hdeg : ((p : Polynomial ℚ) - q).degree < r := by
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) ?_
          exact max_lt_iff.mpr ⟨Polynomial.mem_degreeLT.mp p.2, Polynomial.mem_degreeLT.mp q.2⟩
        have h0 : (p : Polynomial ℚ) - q ≠ 0 := sub_ne_zero.mpr hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd h0
        rw [Polynomial.natDegree_X_pow] at hle
        have hlt : ((p : Polynomial ℚ) - q).natDegree < r :=
          (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg
        omega
      · intro z
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
        refine ⟨⟨p %ₘ Polynomial.X ^ r, ?_⟩, ?_⟩
        · rw [Polynomial.mem_degreeLT]
          refine lt_of_lt_of_eq (Polynomial.degree_modByMonic_lt p (Polynomial.monic_X_pow r)) ?_
          simp
        · rw [hfLapply]
          apply Ideal.Quotient.eq.mpr
          rw [Ideal.mem_span_singleton]
          exact Polynomial.dvd_modByMonic_sub p (Polynomial.X ^ r)
    let L : (Polynomial.degreeLT ℚ r) ≃ₗ[ℚ]
        (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ r}) :=
      LinearEquiv.ofBijective fL hfLbij
    have hfX : MvPolynomial.uniqueAlgEquiv ℚ Unit (MvPolynomial.X ()) = Polynomial.X := by
      simp [MvPolynomial.uniqueAlgEquiv]
    let E : (MvPolynomial Unit ℚ ⧸ Ideal.span {(MvPolynomial.X () : MvPolynomial Unit ℚ) ^ r}) ≃ₐ[ℚ]
        (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ) ^ r}) :=
      Ideal.quotientEquivAlg _ _ (MvPolynomial.uniqueAlgEquiv ℚ Unit) (by
        rw [Ideal.map_span]
        simp)
    let bq := (Polynomial.degreeLT.basis ℚ r).map (L.trans E.symm.toLinearEquiv)
    refine ⟨bq, fun k ↦ ?_⟩
    have h1 : bq k = E.symm (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial ℚ) ^ k.val)) := by
      simp [bq, L, fL, hfLapply, Polynomial.degreeLT.basis_val]
    rw [h1]
    have h2 : E (Ideal.Quotient.mk _ ((MvPolynomial.X () : MvPolynomial Unit ℚ) ^ k.val)) =
        Ideal.Quotient.mk _ ((Polynomial.X : Polynomial ℚ) ^ k.val) := by
      simp [E, hfX]
    have h3 : (Ideal.Quotient.mk _ ((MvPolynomial.X () : MvPolynomial Unit ℚ) ^ k.val)) =
        E.symm (Ideal.Quotient.mk _ ((Polynomial.X : Polynomial ℚ) ^ k.val)) := by
      rw [← h2]
      exact (E.symm_apply_apply _).symm
    rw [← h3, map_pow]
  obtain ⟨bq, hbq⟩ := hbqexists
  have hbq' : ∀ k : Fin r, bq k =
      (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X ())) ^ k.val := hbq
  -- Transport the power basis first along `φcp`, then along the pullback.
  let φcpLin := LinearEquiv.ofBijective φcp.toAlgHom.toLinearMap hφcpbij
  let Ψlin := LinearEquiv.ofBijective Ψalg.toLinearMap hΨbij
  let bcp := bq.map φcpLin
  let bx := bcp.map Ψlin
  have hbcp : ∀ k : Fin r, bcp k =
      (DirectSum.of (fun n ↦ Xcp.singularCohomology (ModuleCat.of ℚ ℚ) ℚ
        (ModuleCat.of ℚ ℚ) n) 2 hcp) ^ k.val := fun k ↦
    (congrArg φcp (hbq' k)).trans ((map_pow φcp _ k.val).trans
      (congrArg (fun y ↦ y ^ k.val) hφcp'))
  refine ⟨⟨Ψgraded.comp φcp, hφX, hφXbij⟩, bx, fun k ↦ ⟨?_, ?_⟩⟩
  · have hbx : bx k = (DirectSum.of H 2 p) ^ k.val :=
      (congrArg Ψalg (hbcp k)).trans ((map_pow Ψalg _ k.val).trans
        (congrArg (fun y ↦ y ^ k.val) hΨhcp))
    exact hbx
  · have hbx : bx k = (DirectSum.of H 2 p) ^ k.val :=
      (congrArg Ψalg (hbcp k)).trans ((map_pow Ψalg _ k.val).trans
        (congrArg (fun y ↦ y ^ k.val) hΨhcp))
    rw [hbx]
    have hmem0 : (DirectSum.of H 2 p) ^ k.val ∈
        DirectSum.summand ℚ H (k.val • 2) :=
      SetLike.pow_mem_graded k.val (DirectSum.of_mem_summand (R := ℚ) (M := H) (2 : ℕ) p)
    rw [smul_eq_mul, Nat.mul_comm k.val 2] at hmem0
    exact hmem0

end HodgeAtoms
