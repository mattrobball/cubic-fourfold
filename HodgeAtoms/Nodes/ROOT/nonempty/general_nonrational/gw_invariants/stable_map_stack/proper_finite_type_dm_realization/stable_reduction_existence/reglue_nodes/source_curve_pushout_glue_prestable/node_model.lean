module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SmoothClosedImmersionCoordinates
public import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersions
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import Mathlib.AlgebraicGeometry.Limits
import StacksFrontier.AlgebraicGeometry.Blowup.SmoothCentre
import StacksFrontier.AlgebraicGeometry.Pushout.SchemePushout
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLinePolynomial
import StacksFrontier.AlgebraicGeometry.Chow.AffineBundle.AffineLineLocalEquation
import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.Node.BranchSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_finite_glue.pushout_base_change

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The standard node model: the pushout of two affine lines over any base along the coordinate
section is at worst nodal of relative dimension one. -/
theorem A2 (S : Scheme.{u}) :
    letI := Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_isClosedImmersion S 0 1
    AtWorstNodalOfRelativeDimensionOne
      (pushout.desc (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom
        (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom rfl :
        pushout (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
          (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ⟶ S) := by
  classical
  have hover_eq_general : ∀ {B : Scheme.{u}} (k : Type u),
      (AffineSpace.over k B).hom = AffineSpace k B ↘ B := by
    intro B k
    rfl
  have spec_nodal : ∀ (A : Type u) [CommRing A],
      letI := Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_isClosedImmersion
        (Spec (CommRingCat.of A)) 0 1
      AtWorstNodalOfRelativeDimensionOne
        (pushout.desc
          (AffineSpace.over (ULift.{u} (Fin (0 + 1))) (Spec (CommRingCat.of A))).hom
          (AffineSpace.over (ULift.{u} (Fin (0 + 1))) (Spec (CommRingCat.of A))).hom rfl :
          pushout
            (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding (Spec (CommRingCat.of A)) 0 1)
            (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding (Spec (CommRingCat.of A)) 0 1) ⟶
            Spec (CommRingCat.of A)) := by
    intro A _
    letI : IsClosedImmersion
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding (Spec (CommRingCat.of A)) 0 1) :=
      Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_isClosedImmersion
        (Spec (CommRingCat.of A)) 0 1
    let ev : CommRingCat.of (Polynomial A) ⟶ CommRingCat.of A :=
      CommRingCat.ofHom (Polynomial.evalRingHom (0 : A))
    let b₁ : CommRingCat.of (TauCeti.NodeAlgebra A 0) ⟶ CommRingCat.of (Polynomial A) :=
      CommRingCat.ofHom
        ((RingHom.fst (Polynomial A) (Polynomial A)).comp
          (TauCeti.NodeAlgebra.branchMap A).toRingHom)
    let b₂ : CommRingCat.of (TauCeti.NodeAlgebra A 0) ⟶ CommRingCat.of (Polynomial A) :=
      CommRingCat.ofHom
        ((RingHom.snd (Polynomial A) (Polynomial A)).comp
          (TauCeti.NodeAlgebra.branchMap A).toRingHom)
    have hcomm : b₁ ≫ ev = b₂ ≫ ev := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro z
      have hmem : (TauCeti.NodeAlgebra.branchMap A z).1.coeff 0 =
          (TauCeti.NodeAlgebra.branchMap A z).2.coeff 0 :=
        (TauCeti.NodeAlgebra.mem_range_branchMap_iff A _).mp ⟨z, rfl⟩
      simp only [b₁, b₂, ev, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        RingHom.comp_apply, CommRingCat.ofHom_apply]
      change (TauCeti.NodeAlgebra.branchMap A z).1.eval 0 =
        (TauCeti.NodeAlgebra.branchMap A z).2.eval 0
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hmem
    let coneChi : ∀ s : PullbackCone ev ev, s.pt →+* Polynomial A × Polynomial A :=
      fun s => s.fst.hom.prod s.snd.hom
    have coneChi_apply : ∀ (s : PullbackCone ev ev) (x : s.pt),
        coneChi s x = (s.fst.hom x, s.snd.hom x) := by
      intro s x
      simp [coneChi, RingHom.prod_apply]
    have coneChi_mem : ∀ (s : PullbackCone ev ev) (x : s.pt),
        ∃ y : TauCeti.NodeAlgebra A 0,
          (TauCeti.NodeAlgebra.branchMap A).toRingHom y = coneChi s x := by
      intro s x
      have hcond : (Polynomial.evalRingHom (0 : A)) (s.fst.hom x) =
          (Polynomial.evalRingHom (0 : A)) (s.snd.hom x) := by
        have h := congrArg (fun f : s.pt ⟶ CommRingCat.of A => f.hom x) s.condition
        simpa [ev, CommRingCat.hom_comp] using h
      have hcoeff : (s.fst.hom x).coeff 0 = (s.snd.hom x).coeff 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
        exact hcond
      have hmem : coneChi s x ∈ (TauCeti.NodeAlgebra.branchMap A).range :=
        (TauCeti.NodeAlgebra.mem_range_branchMap_iff A (coneChi s x)).mpr (by
          rw [coneChi_apply]
          exact hcoeff)
      obtain ⟨y, hy⟩ := (AlgHom.mem_range (TauCeti.NodeAlgebra.branchMap A)).mp hmem
      exact ⟨y, by simpa using hy⟩
    let liftCone : ∀ s : PullbackCone ev ev,
        s.pt ⟶ CommRingCat.of (TauCeti.NodeAlgebra A 0) :=
      fun s => CommRingCat.ofHom ((coneChi s).codRestrictOfInjective
        (TauCeti.NodeAlgebra.branchMap A).toRingHom
        (TauCeti.NodeAlgebra.branchMap_injective A) (coneChi_mem s))
    have liftCone_comp : ∀ (s : PullbackCone ev ev) (x : s.pt),
        (TauCeti.NodeAlgebra.branchMap A).toRingHom (liftCone s x) = coneChi s x := by
      intro s x
      exact RingHom.codRestrictOfInjective_comp_apply (coneChi s)
        (TauCeti.NodeAlgebra.branchMap A).toRingHom
        (TauCeti.NodeAlgebra.branchMap_injective A) (coneChi_mem s) x
    have hpb : IsPullback b₁ b₂ ev ev := by
      refine IsPullback.of_isLimit (c := PullbackCone.mk b₁ b₂ hcomm) ?_
      refine PullbackCone.IsLimit.mk hcomm liftCone ?_ ?_ ?_
      · intro s
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        have hfst := congrArg Prod.fst (liftCone_comp s x)
        simp only [coneChi_apply] at hfst
        change b₁.hom (liftCone s x) = s.fst.hom x
        simpa [b₁] using hfst
      · intro s
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        have hsnd := congrArg Prod.snd (liftCone_comp s x)
        simp only [coneChi_apply] at hsnd
        change b₂.hom (liftCone s x) = s.snd.hom x
        simpa [b₂] using hsnd
      · intro s m hm₁ hm₂
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        apply TauCeti.NodeAlgebra.branchMap_injective A
        have h1 : b₁.hom (m.hom x) = s.fst.hom x := by
          have h := congrArg (fun f : s.pt ⟶ CommRingCat.of (Polynomial A) => f.hom x) hm₁
          simpa [CommRingCat.hom_comp] using h
        have h2 : b₂.hom (m.hom x) = s.snd.hom x := by
          have h := congrArg (fun f : s.pt ⟶ CommRingCat.of (Polynomial A) => f.hom x) hm₂
          simpa [CommRingCat.hom_comp] using h
        have hl1 : b₁.hom (liftCone s x) = s.fst.hom x := by
          have hfst := congrArg Prod.fst (liftCone_comp s x)
          simp only [coneChi_apply] at hfst
          simpa [b₁] using hfst
        have hl2 : b₂.hom (liftCone s x) = s.snd.hom x := by
          have hsnd := congrArg Prod.snd (liftCone_comp s x)
          simp only [coneChi_apply] at hsnd
          simpa [b₂] using hsnd
        apply Prod.ext
        · have hb : b₁.hom (m.hom x) = b₁.hom (liftCone s x) := by rw [h1, hl1]
          simpa [b₁] using hb
        · have hb : b₂.hom (m.hom x) = b₂.hom (liftCone s x) := by rw [h2, hl2]
          simpa [b₂] using hb
    have hsurjEv : Function.Surjective ev.hom := by
      intro r
      exact ⟨Polynomial.C r, by simp [ev]⟩
    have hpushRing : IsPushout (Spec.map ev) (Spec.map ev) (Spec.map b₂) (Spec.map b₁) :=
      Stacks.Pushout.isPushout_spec_map_of_isPullback_of_surjective ev ev b₁ b₂ hpb hsurjEv
    let φ0 : MvPolynomial (ULift.{u} (Fin 0)) A ≃ₐ[A] A :=
      MvPolynomial.isEmptyAlgEquiv A (ULift.{u} (Fin 0))
    let α0 : CommRingCat.of A ≅ CommRingCat.of (MvPolynomial (ULift.{u} (Fin 0)) A) :=
      φ0.symm.toRingEquiv.toCommRingCatIso
    let e0 : AffineSpace (ULift.{u} (Fin 0)) (Spec (CommRingCat.of A)) ≅
        Spec (CommRingCat.of A) :=
      AffineSpace.SpecIso (ULift.{u} (Fin 0)) (CommRingCat.of A) ≪≫
        Scheme.Spec.mapIso α0.op
    let e1 : AffineSpace (ULift.{u} (Fin (0 + 1))) (Spec (CommRingCat.of A)) ≅
        Spec (CommRingCat.of (Polynomial A)) :=
      Stacks.Chow.affineLineSpecIsoSpecPolynomial (CommRingCat.of A)
    have specMap_appTop_inv : ∀ {R S' : CommRingCat.{u}} (f : R ⟶ S') (x : R),
        (Spec.map f).appTop ((Scheme.ΓSpecIso R).inv x) =
          (Scheme.ΓSpecIso S').inv (f.hom x) := by
      intro R S' f x
      have h := congrArg
        (fun φ => φ.hom ((Scheme.ΓSpecIso R).inv x))
        (Scheme.ΓSpecIso_naturality f)
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      have h' := congrArg (fun y => (Scheme.ΓSpecIso S').inv y) h
      simpa using h'
    have he0inv_over : e0.inv ≫
        (AffineSpace.over (ULift.{u} (Fin 0)) (Spec (CommRingCat.of A))).hom =
        𝟙 (Spec (CommRingCat.of A)) := by
      have hbridge : (AffineSpace.over (ULift.{u} (Fin 0)) (Spec (CommRingCat.of A))).hom =
          AffineSpace (ULift.{u} (Fin 0)) (Spec (CommRingCat.of A)) ↘
            Spec (CommRingCat.of A) := rfl
      rw [hbridge]
      change (Spec.map (CommRingCat.ofHom (φ0.toRingEquiv.toRingHom)) ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin 0)) (CommRingCat.of A)).inv) ≫
        (AffineSpace (ULift.{u} (Fin 0)) (Spec (CommRingCat.of A)) ↘
          Spec (CommRingCat.of A)) = 𝟙 (Spec (CommRingCat.of A))
      rw [Category.assoc, AffineSpace.SpecIso_inv_over]
      rw [← Spec.map_comp]
      have hcomp : (CommRingCat.ofHom
          (MvPolynomial.C : A →+* MvPolynomial (ULift.{u} (Fin 0)) A)) ≫
          CommRingCat.ofHom (φ0.toRingEquiv.toRingHom) = 𝟙 (CommRingCat.of A) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro r
        simp [φ0, MvPolynomial.algebraMap_eq]
      rw [hcomp, Spec.map_id]
    have he1inv_over : e1.inv ≫
        (AffineSpace.over (ULift.{u} (Fin (0 + 1))) (Spec (CommRingCat.of A))).hom =
        Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) := by
      have hbridge : (AffineSpace.over (ULift.{u} (Fin (0 + 1))) (Spec (CommRingCat.of A))).hom =
          AffineSpace (ULift.{u} (Fin (0 + 1))) (Spec (CommRingCat.of A)) ↘
            Spec (CommRingCat.of A) := rfl
      rw [hbridge]
      exact Stacks.Chow.affineLineSpecIsoSpecPolynomial_inv_over (CommRingCat.of A)
    have hCSE_over : Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1 ≫
        (AffineSpace.over (ULift.{u} (Fin (0 + 1))) (Spec (CommRingCat.of A))).hom =
        (AffineSpace.over (ULift.{u} (Fin 0)) (Spec (CommRingCat.of A))).hom := by
      rw [hover_eq_general (k := ULift.{u} (Fin (0 + 1))),
        hover_eq_general (k := ULift.{u} (Fin 0))]
      exact Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_over
        (Spec (CommRingCat.of A)) 0 1
    have hconj : e0.inv ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1 =
        Spec.map ev ≫ e1.inv := by
      apply AffineSpace.hom_ext
      · calc
          (e0.inv ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
              (Spec (CommRingCat.of A)) 0 1) ≫
              (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                (Spec (CommRingCat.of A))).hom
              = e0.inv ≫ (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                  (Spec (CommRingCat.of A)) 0 1 ≫
                  (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                    (Spec (CommRingCat.of A))).hom) := by rw [Category.assoc]
          _ = e0.inv ≫ (AffineSpace.over (ULift.{u} (Fin 0))
                (Spec (CommRingCat.of A))).hom := by rw [hCSE_over]
          _ = 𝟙 (Spec (CommRingCat.of A)) := he0inv_over
          _ = Spec.map ev ≫ (e1.inv ≫
                (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                  (Spec (CommRingCat.of A))).hom) := by
                rw [he1inv_over, ← Spec.map_comp]
                have hcomp : (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) ≫ ev =
                    𝟙 (CommRingCat.of A) := by
                  apply CommRingCat.hom_ext
                  apply RingHom.ext
                  intro r
                  simp [ev]
                rw [hcomp, Spec.map_id]
          _ = (Spec.map ev ≫ e1.inv) ≫
                (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                  (Spec (CommRingCat.of A))).hom := by rw [Category.assoc]
      · intro i
        have hL : (e0.inv ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
              (Spec (CommRingCat.of A)) 0 1).appTop
              (AffineSpace.coord (Spec (CommRingCat.of A)) i) = 0 := by
          rw [Scheme.Hom.comp_appTop]
          have hCSEcoord : (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1).appTop
                (AffineSpace.coord (Spec (CommRingCat.of A)) i) = 0 := by
            obtain ⟨j⟩ := i
            simpa using Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_lastCoordinate
              (Spec (CommRingCat.of A)) 0 1 j
          simp only [CommRingCat.comp_apply, hCSEcoord, map_zero]
        have hR : (Spec.map ev ≫ e1.inv).appTop
              (AffineSpace.coord (Spec (CommRingCat.of A)) i) = 0 := by
          rw [Scheme.Hom.comp_appTop]
          rw [CommRingCat.comp_apply]
          have he1coord : e1.inv.appTop
                (AffineSpace.coord (Spec (CommRingCat.of A)) i) =
              (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv
                Polynomial.X := by
            rw [Stacks.Chow.affineLineSpecIsoSpecPolynomial_inv_eq]
            rw [Scheme.Hom.comp_appTop]
            -- apply to coordinate
            have hιcoord := AffineSpace.SpecIso_inv_appTop_coord
              (n := ULift.{u} (Fin 1)) (R := CommRingCat.of A) i
            -- evaluate the composite on the coordinate
            show ((Spec.map (Stacks.Chow.mvPolynomialULiftFinOneIso
                (CommRingCat.of A)).hom).appTop) ((AffineSpace.SpecIso
                  (ULift.{u} (Fin 1)) (CommRingCat.of A)).inv.appTop
                  (AffineSpace.coord (Spec (CommRingCat.of A)) i)) =
              (Scheme.ΓSpecIso (CommRingCat.of (Polynomial A))).inv Polynomial.X
            rw [hιcoord]
            rw [specMap_appTop_inv]
            congr 1
            -- the ring map sends MvPolynomial.X i to Polynomial.X
            change (Stacks.Chow.mvPolynomialULiftFinOneAlgEquiv A) (MvPolynomial.X i) =
              Polynomial.X
            exact Stacks.Chow.mvPolynomialULiftFinOneAlgEquiv_X A i
          rw [he1coord]
          rw [specMap_appTop_inv]
          simp [ev]
        exact hL.trans hR.symm
    have hCSE : Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1 ≫ e1.hom =
        e0.hom ≫ Spec.map ev := by
      calc
        Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
            (Spec (CommRingCat.of A)) 0 1 ≫ e1.hom
            = (e0.hom ≫ e0.inv) ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1 ≫ e1.hom := by
                  rw [Iso.hom_inv_id, Category.id_comp]
        _ = e0.hom ≫ (e0.inv ≫ Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
              (Spec (CommRingCat.of A)) 0 1) ≫ e1.hom := by
                simp only [Category.assoc]
        _ = e0.hom ≫ (Spec.map ev ≫ e1.inv) ≫ e1.hom := by rw [hconj]
        _ = e0.hom ≫ Spec.map ev := by
              rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have h' : IsPushout
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1)
        (e1.hom ≫ Spec.map b₂) (e1.hom ≫ Spec.map b₁) :=
      IsPushout.of_iso hpushRing e0.symm e1.symm e1.symm (Iso.refl _)
        hconj.symm hconj.symm (by simp) (by simp)
    let e : pushout (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1) ≅
        Spec (CommRingCat.of (TauCeti.NodeAlgebra A 0)) :=
      h'.isoPushout.symm
    have he_inl : pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1) ≫ e.hom =
        e1.hom ≫ Spec.map b₂ := h'.inl_isoPushout_inv
    have he_inr : pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
          (Spec (CommRingCat.of A)) 0 1) ≫ e.hom =
        e1.hom ≫ Spec.map b₁ := h'.inr_isoPushout_inv
    have hb2_alg : CommRingCat.ofHom (algebraMap A (TauCeti.NodeAlgebra A 0)) ≫ b₂ =
        CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      have hcomm := congrArg Prod.snd
        ((TauCeti.NodeAlgebra.branchMap A).commutes r)
      simp only [b₂, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        RingHom.comp_apply, CommRingCat.ofHom_apply] at hcomm ⊢
      simpa [Polynomial.algebraMap_eq] using hcomm
    have hb1_alg : CommRingCat.ofHom (algebraMap A (TauCeti.NodeAlgebra A 0)) ≫ b₁ =
        CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      have hcomm := congrArg Prod.fst
        ((TauCeti.NodeAlgebra.branchMap A).commutes r)
      simp only [b₁, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        RingHom.comp_apply, CommRingCat.ofHom_apply] at hcomm ⊢
      simpa [Polynomial.algebraMap_eq] using hcomm
    have he1_over : e1.hom ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) =
        (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
          (Spec (CommRingCat.of A))).hom := by
      have hbridge : (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
          (Spec (CommRingCat.of A))).hom =
          AffineSpace (ULift.{u} (Fin (0 + 1))) (Spec (CommRingCat.of A)) ↘
            Spec (CommRingCat.of A) := rfl
      rw [hbridge, ← he1inv_over]
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      exact hbridge
    let q : Spec (CommRingCat.of (TauCeti.NodeAlgebra A 0)) ⟶
        Spec (CommRingCat.of A) :=
      Spec.map (CommRingCat.ofHom (algebraMap A (TauCeti.NodeAlgebra A 0)))
    have hq2 : Spec.map b₂ ≫ q =
        Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) := by
      dsimp [q]
      rw [← Spec.map_comp]
      rw [hb2_alg]
    have hq1 : Spec.map b₁ ≫ q =
        Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) := by
      dsimp [q]
      rw [← Spec.map_comp]
      rw [hb1_alg]
    have hpR_eq : pushout.desc
          (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
            (Spec (CommRingCat.of A))).hom
          (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
            (Spec (CommRingCat.of A))).hom rfl =
        e.hom ≫ q := by
      apply pushout.hom_ext
      · calc
          pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1) ≫
              pushout.desc
                (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                  (Spec (CommRingCat.of A))).hom
                (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                  (Spec (CommRingCat.of A))).hom rfl
              = (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                  (Spec (CommRingCat.of A))).hom := pushout.inl_desc _ _ _
          _ = e1.hom ≫ Spec.map (CommRingCat.ofHom
                (Polynomial.C : A →+* Polynomial A)) := he1_over.symm
          _ = e1.hom ≫ (Spec.map b₂ ≫ q) := by rw [hq2]
          _ = (e1.hom ≫ Spec.map b₂) ≫ q := by rw [Category.assoc]
          _ = (pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1) ≫ e.hom) ≫ q := by rw [he_inl]
          _ = pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1) ≫ (e.hom ≫ q) := by rw [Category.assoc]
      · calc
          pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1) ≫
              pushout.desc
                (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                  (Spec (CommRingCat.of A))).hom
                (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                  (Spec (CommRingCat.of A))).hom rfl
              = (AffineSpace.over (ULift.{u} (Fin (0 + 1)))
                  (Spec (CommRingCat.of A))).hom := pushout.inr_desc _ _ _
          _ = e1.hom ≫ Spec.map (CommRingCat.ofHom
                (Polynomial.C : A →+* Polynomial A)) := he1_over.symm
          _ = e1.hom ≫ (Spec.map b₁ ≫ q) := by rw [hq1]
          _ = (e1.hom ≫ Spec.map b₁) ≫ q := by rw [Category.assoc]
          _ = (pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1) ≫ e.hom) ≫ q := by rw [he_inr]
          _ = pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding
                (Spec (CommRingCat.of A)) 0 1) ≫ (e.hom ≫ q) := by rw [Category.assoc]
    have hqNodal : AtWorstNodalOfRelativeDimensionOne q := by
      exact TauCeti.NodeAlgebra.atWorstNodalOfRelativeDimensionOne (R := A) (0 : A)
    rw [hpR_eq]
    exact (CategoryTheory.MorphismProperty.cancel_left_of_respectsIso
      (@AtWorstNodalOfRelativeDimensionOne.{u}) e.hom q).mpr hqNodal
  letI : IsClosedImmersion
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) :=
    Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_isClosedImmersion S 0 1
  let B : Scheme.{u} := Spec (CommRingCat.of (ULift.{u} ℤ))
  let g : S ⟶ B := AlgebraicGeometry.specULiftZIsTerminal.from S
  letI : IsClosedImmersion
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) :=
    Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_isClosedImmersion B 0 1
  have hover_eq_B : ∀ (k : Type u),
      (AffineSpace.over k B).hom = AffineSpace k B ↘ B := by
    intro k
    rfl
  have hover_eq_S : ∀ (k : Type u),
      (AffineSpace.over k S).hom = AffineSpace k S ↘ S := by
    intro k
    rfl
  let pB : pushout (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) ⟶ B :=
    pushout.desc (AffineSpace.over (ULift.{u} (Fin (0 + 1))) B).hom
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) B).hom rfl
  let pS : pushout (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ⟶ S :=
    pushout.desc (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom rfl
  have hBpush : IsPushout
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
      (pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1))
      (pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)) :=
    IsPushout.of_hasPushout _ _
  have hinl_over : pushout.inl
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) ≫ pB =
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) B).hom :=
    pushout.inl_desc _ _ _
  have hinr_over : pushout.inr
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) ≫ pB =
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) B).hom :=
    pushout.inr_desc _ _ _
  have hi_a_pB : Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1 ≫
      (pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) ≫ pB) =
      (AffineSpace.over (ULift.{u} (Fin 0)) B).hom := by
    rw [hinl_over, hover_eq_B (ULift.{u} (Fin 0)),
      hover_eq_B (ULift.{u} (Fin (0 + 1)))]
    exact Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_over B 0 1
  have hZ : IsPullback (AffineSpace.map (ULift.{u} (Fin 0)) g)
      (AffineSpace.over (ULift.{u} (Fin 0)) S).hom
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1 ≫
        (pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
          (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) ≫ pB)) g := by
    rw [hi_a_pB]
    rw [hover_eq_S (ULift.{u} (Fin 0)), hover_eq_B (ULift.{u} (Fin 0))]
    exact AffineSpace.isPullback_map (n := ULift.{u} (Fin 0)) g
  have hX : IsPullback (AffineSpace.map (ULift.{u} (Fin (0 + 1))) g)
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom
      (pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) ≫ pB) g := by
    rw [hinl_over]
    rw [hover_eq_S (ULift.{u} (Fin (0 + 1))),
      hover_eq_B (ULift.{u} (Fin (0 + 1)))]
    exact AffineSpace.isPullback_map (n := ULift.{u} (Fin (0 + 1))) g
  have hY : IsPullback (AffineSpace.map (ULift.{u} (Fin (0 + 1))) g)
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom
      (pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) ≫ pB) g := by
    rw [hinr_over]
    rw [hover_eq_S (ULift.{u} (Fin (0 + 1))),
      hover_eq_B (ULift.{u} (Fin (0 + 1)))]
    exact AffineSpace.isPullback_map (n := ULift.{u} (Fin (0 + 1))) g
  have haT_compat : (AffineSpace.map (ULift.{u} (Fin (0 + 1))) g ≫
        pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
          (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)) ≫ pB =
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom ≫ g := by
    rw [Category.assoc, hinl_over]
    rw [hover_eq_S (ULift.{u} (Fin (0 + 1))),
      hover_eq_B (ULift.{u} (Fin (0 + 1)))]
    exact (AffineSpace.isPullback_map (n := ULift.{u} (Fin (0 + 1))) g).w
  have hbT_compat : (AffineSpace.map (ULift.{u} (Fin (0 + 1))) g ≫
        pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
          (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)) ≫ pB =
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom ≫ g := by
    rw [Category.assoc, hinr_over]
    rw [hover_eq_S (ULift.{u} (Fin (0 + 1))),
      hover_eq_B (ULift.{u} (Fin (0 + 1)))]
    exact (AffineSpace.isPullback_map (n := ULift.{u} (Fin (0 + 1))) g).w
  let aT : AffineSpace (ULift.{u} (Fin (0 + 1))) S ⟶ pullback pB g :=
    pullback.lift
      (AffineSpace.map (ULift.{u} (Fin (0 + 1))) g ≫
        pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
          (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1))
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom haT_compat
  let bT : AffineSpace (ULift.{u} (Fin (0 + 1))) S ⟶ pullback pB g :=
    pullback.lift
      (AffineSpace.map (ULift.{u} (Fin (0 + 1))) g ≫
        pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
          (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1))
      (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom hbT_compat
  have hif : Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1 ≫
        AffineSpace.map (ULift.{u} (Fin (0 + 1))) g =
      AffineSpace.map (ULift.{u} (Fin 0)) g ≫
        Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1 :=
    Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_map_comm g 0 1
  have his : Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1 ≫
        (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom =
      (AffineSpace.over (ULift.{u} (Fin 0)) S).hom := by
    rw [hover_eq_S (ULift.{u} (Fin (0 + 1))), hover_eq_S (ULift.{u} (Fin 0))]
    exact Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding_over S 0 1
  haveI hFlat : Flat
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1 ≫
        (pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1)
          (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding B 0 1) ≫ pB)) := by
    rw [hi_a_pB]
    rw [hover_eq_B (ULift.{u} (Fin 0))]
    infer_instance
  have hPBpush : IsPushout
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) aT bT :=
    HodgeAtoms.Stack.isPushout_baseChange_of_flat
      (h := hBpush) (πP := pB) (g := g)
      (hZ := hZ) (hX := hX) (hY := hY)
      (hP := IsPullback.of_hasPullback pB g)
      (iT := Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
      (jT := Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
      (aT := aT) (bT := bT)
      (hif := hif) (his := his) (hjf := hif) (hjs := his)
      (haf := pullback.lift_fst _ _ _) (has := pullback.lift_snd _ _ _)
      (hbf := pullback.lift_fst _ _ _) (hbs := pullback.lift_snd _ _ _)
  let eS : pushout (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
      (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≅ pullback pB g :=
    hPBpush.isoPushout.symm
  have heS_inl : pushout.inl
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫ eS.hom = aT :=
    hPBpush.inl_isoPushout_inv
  have heS_inr : pushout.inr
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
        (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫ eS.hom = bT :=
    hPBpush.inr_isoPushout_inv
  have hpS_eq : pS = eS.hom ≫ pullback.snd pB g := by
    apply pushout.hom_ext
    · calc
        pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
            (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫ pS
            = (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom := pushout.inl_desc _ _ _
        _ = aT ≫ pullback.snd pB g := (pullback.lift_snd _ _ _).symm
        _ = (pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫ eS.hom) ≫
              pullback.snd pB g := by rw [heS_inl]
        _ = pushout.inl (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫
              (eS.hom ≫ pullback.snd pB g) := by rw [Category.assoc]
    · calc
        pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
            (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫ pS
            = (AffineSpace.over (ULift.{u} (Fin (0 + 1))) S).hom := pushout.inr_desc _ _ _
        _ = bT ≫ pullback.snd pB g := (pullback.lift_snd _ _ _).symm
        _ = (pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫ eS.hom) ≫
              pullback.snd pB g := by rw [heS_inr]
        _ = pushout.inr (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1)
              (Stacks.AlgebraicGeometry.coordinateSubspaceEmbedding S 0 1) ≫
              (eS.hom ≫ pullback.snd pB g) := by rw [Category.assoc]
  have hPsq : IsPullback (eS.hom ≫ pullback.fst pB g) pS pB g :=
    (IsPullback.of_hasPullback pB g).of_iso eS.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by rw [hpS_eq]; simp) (by simp) (by simp)
  have hB_nodal : AtWorstNodalOfRelativeDimensionOne pB :=
    spec_nodal (ULift.{u} ℤ)
  have hS_nodal : AtWorstNodalOfRelativeDimensionOne pS :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hPsq hB_nodal
  exact hS_nodal

end HodgeAtoms.Stack

