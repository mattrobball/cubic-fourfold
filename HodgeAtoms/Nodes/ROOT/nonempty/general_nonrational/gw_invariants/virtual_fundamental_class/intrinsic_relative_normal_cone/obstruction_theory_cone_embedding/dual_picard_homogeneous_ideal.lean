module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_scalar_section_scale_point
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.RingTheory.GradedAlgebra.Polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.AffineFamilies
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeChartIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_action.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

/-- The global-sections isomorphism of a spectrum, applied to the image of a
ring element, is the identity. -/
private theorem ΓSpecIso_hom_inv_apply {R : CommRingCat.{0}} (x : R) :
    (Scheme.ΓSpecIso R).hom.hom ((Scheme.ΓSpecIso R).inv.hom x) = x :=
  Iso.hom_inv_id_apply _ x

/-- Transport through the relative spectrum cover: if `z1 = y ≫ eqToHom _ ≫
Spec.map _`, then pullback along `z1` of a degree-`n` section `b` equals
pullback along `y` of its image under the total graded inclusion. -/
private theorem z1appEq {X Ecal : StackInGroupoids.{0}}
    {π : Ecal.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {U : Scheme.{0}} {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pres : ConeStackPresentation π U u} (W : U.affineOpens) {T0 : Scheme.{0}}
    (y : T0 ⟶ (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover.X ⟨W.1, W.2⟩)
    (z1 : T0 ⟶ Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))))
    (hz1 : z1 = y ≫ eqToHom
        ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover_X ⟨W.1, W.2⟩) ≫
      Spec.map (CommRingCat.ofHom
        (GradedQuasicoherentAlgebra.gradedSectionsEquiv pres.B.B W.1 W.2).toRingHom))
    (n : ℕ) (b : Γ(pres.B.B.obj.X n, W.1)) :
    z1.appTop.hom ((Scheme.ΓSpecIso
        (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv (DirectSum.of _ n b))
      = y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
          Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.X, W.1))).inv
        ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b)) := by
  let AW := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj
  let W' : U.AffineZariskiSite := ⟨W.1, W.2⟩
  let equivW := GradedQuasicoherentAlgebra.gradedSectionsEquiv pres.B.B W.1 W.2
  have hnatSpec : ∀ {R S : CommRingCat.{0}} (φ : R ⟶ S) (r : R),
      (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)
        = (Scheme.ΓSpecIso S).inv.hom (φ.hom r) := by
    intro R S φ r
    have h := Scheme.ΓSpecIso_inv_naturality φ
    have h2 := congrArg (fun f => f.hom r) h
    simp only [CommRingCat.hom_comp] at h2
    exact h2.symm
  have heq_id : eqToHom (AW.relativeSpecCover_X W')
      = 𝟙 (AW.relativeSpecCover.X W') := eqToHom_refl _ (AW.relativeSpecCover_X W')
  calc z1.appTop.hom ((Scheme.ΓSpecIso
        (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv (DirectSum.of _ n b))
      = y.appTop.hom ((eqToHom (AW.relativeSpecCover_X W')).appTop.hom
          ((Spec.map (CommRingCat.ofHom equivW.toRingHom)).appTop.hom
            ((Scheme.ΓSpecIso
              (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv
              (DirectSum.of _ n b)))) := by
        rw [hz1]
        rfl
    _ = y.appTop.hom ((Spec.map (CommRingCat.ofHom equivW.toRingHom)).appTop.hom
          ((Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv
            (DirectSum.of _ n b))) := by
        congr 1
    _ = y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Γ(AW.X, W.1))).inv
          ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b)) := by
        congr 1
        rw [hnatSpec]
        congr 1
        calc (GradedQuasicoherentAlgebra.gradedSectionsEquiv pres.B.B W.1 W.2)
              (DirectSum.of (fun i => Γ(pres.B.B.obj.X i, W.1)) n b)
            = GradedQuasicoherentAlgebra.gradedSectionsHom pres.B.B W.1
              (DirectSum.of (fun i => Γ(pres.B.B.obj.X i, W.1)) n b) :=
          GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply pres.B.B W.1 W.2 _
        _ = (GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b :=
          GradedQuasicoherentAlgebra.gradedSectionsHom_of pres.B.B W.1 n b

/-- Pulling a homogeneous section back along the unscaled chart point through
the relative spectrum cover is the identification with the graded section. -/
private theorem xappEq {X Ecal : StackInGroupoids.{0}}
    {π : Ecal.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {U : Scheme.{0}} {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pres : ConeStackPresentation π U u} (W : U.affineOpens) {T0 : Scheme.{0}}
    (xcover : T0 ⟶ (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover.X ⟨W.1, W.2⟩)
    (xB : T0 ⟶ Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))))
    (hxcover_eq : xcover = xB ≫ Spec.map (CommRingCat.ofHom
        (GradedQuasicoherentAlgebra.gradedSectionsEquiv pres.B.B W.1 W.2).symm.toRingHom) ≫
      eqToHom ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover_X ⟨W.1, W.2⟩).symm)
    (n : ℕ) (b : Γ(pres.B.B.obj.X n, W.1)) :
    xcover.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
        Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.X, W.1))).inv
        ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b))
      = xB.appTop.hom ((Scheme.ΓSpecIso
        (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv (DirectSum.of _ n b)) := by
  let AW := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj
  let W' : U.AffineZariskiSite := ⟨W.1, W.2⟩
  let equivW := GradedQuasicoherentAlgebra.gradedSectionsEquiv pres.B.B W.1 W.2
  have hnatSpec : ∀ {R S : CommRingCat.{0}} (φ : R ⟶ S) (r : R),
      (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)
        = (Scheme.ΓSpecIso S).inv.hom (φ.hom r) := by
    intro R S φ r
    have h := Scheme.ΓSpecIso_inv_naturality φ
    have h2 := congrArg (fun f => f.hom r) h
    simp only [CommRingCat.hom_comp] at h2
    exact h2.symm
  have heq_id : eqToHom (AW.relativeSpecCover_X W').symm
      = 𝟙 (Spec (CommRingCat.of Γ(AW.X, W.1))) :=
    eqToHom_refl _ (AW.relativeSpecCover_X W').symm
  calc xcover.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Γ(AW.X, W.1))).inv
        ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b))
      = xB.appTop.hom ((Spec.map (CommRingCat.ofHom equivW.symm.toRingHom)).appTop.hom
          ((eqToHom (AW.relativeSpecCover_X W').symm).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of Γ(AW.X, W.1))).inv
              ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b)))) := by
        rw [hxcover_eq]
        rfl
    _ = xB.appTop.hom ((Spec.map (CommRingCat.ofHom equivW.symm.toRingHom)).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of Γ(AW.X, W.1))).inv
            ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b))) := by
        congr 1
    _ = xB.appTop.hom ((Scheme.ΓSpecIso
          (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv (DirectSum.of _ n b)) := by
        congr 1
        rw [hnatSpec]
        congr 1
        exact GradedQuasicoherentAlgebra.gradedSectionsEquiv_symm_ιTotal_app
          (A := pres.B.B) (U := W.1) W.2 n b

/-- Chart term computation: assume `q0` is the scaling coaction followed by
the quotient map, `s0` corresponds to `Polynomial.X`, `z1` is `y` followed by
the relative-spectrum-cover transport, `xcover` is `xB` followed by the
inverse transport, pulling back along `y` is the scalar power `s0 ^ n` times
pulling back along `xcover`, and `xB` is natural for the quotient inclusion.
Then pulling back a homogeneous section along `z1` equals `q0` applied to it,
i.e. the coaction followed by the quotient map. -/
private theorem chartTermEq {X Ecal : StackInGroupoids.{0}}
    {π : Ecal.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {U : Scheme.{0}} {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pres : ConeStackPresentation π U u} (W : U.affineOpens)
    (IW : Ideal (⨁ n, Γ(pres.B.B.obj.X n, W.1)))
    (y : Spec (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW))) ⟶
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover.X ⟨W.1, W.2⟩)
    (xcover : Spec (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW))) ⟶
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover.X ⟨W.1, W.2⟩)
    (xB : Spec (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW))) ⟶
      Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))))
    (z1 : Spec (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW))) ⟶
      Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))))
    (s0 : Γ(Spec (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW))), ⊤))
    (q0 : (⨁ n, Γ(pres.B.B.obj.X n, W.1)) →+* Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW))
    (hq0eq : q0 = RingHom.comp (Polynomial.mapRingHom (Ideal.Quotient.mk IW))
      (TauCeti.GradedAlgebra.toPolynomial (pres.B.B.obj.gradedSectionsGrading W.1)))
    (hs0 : s0 = (Scheme.ΓSpecIso (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).inv.hom Polynomial.X)
    (hz1 : z1 = y ≫ eqToHom
        ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover_X ⟨W.1, W.2⟩) ≫
      Spec.map (CommRingCat.ofHom
        (GradedQuasicoherentAlgebra.gradedSectionsEquiv pres.B.B W.1 W.2).toRingHom))
    (hxcover_eq : xcover = xB ≫ Spec.map (CommRingCat.ofHom
        (GradedQuasicoherentAlgebra.gradedSectionsEquiv pres.B.B W.1 W.2).symm.toRingHom) ≫
      eqToHom ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.relativeSpecCover_X ⟨W.1, W.2⟩).symm)
    (hy2 : ∀ (n : ℕ) (b : Γ(pres.B.B.obj.X n, W.1)),
      y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
          Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.X, W.1))).inv
        ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b))
      = s0 ^ n *
        xcover.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
          Γ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B).obj.X, W.1))).inv
          ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b)))
    (hnatB : ∀ t : (Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).presheaf.obj (op ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).hom.hom (xB.appTop.hom t)
        = (Polynomial.C.comp (Ideal.Quotient.mk IW))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom t))
    (n : ℕ) (b : Γ(pres.B.B.obj.X n, W.1)) :
    (Scheme.ΓSpecIso (CommRingCat.of
      (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).hom.hom
        (z1.appTop.hom ((Scheme.ΓSpecIso
          (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv (DirectSum.of _ n b)))
      = q0 (DirectSum.of _ n b) := by
  have hz1app := z1appEq W y z1 hz1 n b
  have hxapp := xappEq W xcover xB hxcover_eq n b
  have hρ : TauCeti.GradedAlgebra.toPolynomial
        (pres.B.B.obj.gradedSectionsGrading W.1) (DirectSum.of _ n b)
      = Polynomial.C (DirectSum.of _ n b) * Polynomial.X ^ n := by
    rw [TauCeti.GradedAlgebra.toPolynomial_of_mem
      (pres.B.B.obj.of_mem_gradedSectionsGrading n b),
      Polynomial.C_mul_X_pow_eq_monomial]
  have hs0map : (Scheme.ΓSpecIso (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).hom.hom s0
      = Polynomial.X := by
    rw [hs0]
    exact ΓSpecIso_hom_inv_apply (R := CommRingCat.of
      (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))
      (Polynomial.X : Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW))
  rw [hz1app, hy2 n b, hxapp, map_mul, map_pow, hs0map, hnatB, hq0eq]
  simp [hρ] <;> ring

/-- Homogeneity of the chart ideal at `W` of `J = ιZ.ker`, where `h` is
compatible with the charts, the closed immersion `ιZ` represents the preimage
of `D`, and that preimage is invariant under the cone action. -/
private theorem homogeneousChartIdeal
    {Base : Scheme.{0}} {X Ecal : StackInGroupoids.{0}}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    {π : Ecal.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {U : Scheme.{0}} {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pres : ConeStackPresentation π U u} {sU : U ⟶ Base}
    {cone : HodgeAtoms.Cones.Cone U pres.B}
    {h : (((gradedRelativeSpec U).obj (op pres.B.B)).fst).left ⟶ pres.C₁}
    (hh_charts : ∀ W : U.affineOpens,
      let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B
      let A : CommMon U.Modules := Q.obj
      letI : A.X.IsQuasicoherent := Q.property
      A.relativeSpecCover.f W ≫ h =
        eqToHom (A.relativeSpecCover_X W) ≫
          Spec.map (CommRingCat.ofHom
            (GradedQuasicoherentAlgebra.gradedSectionsEquiv
              pres.B.B W.1 W.2).toRingHom) ≫
          (gradedConeChartIso pres.B W).inv ≫ Limits.pullback.fst pres.q W.1.ι)
    (D : ClosedSubstack Ecal) {Z : Scheme.{0}} {ιZ : Z ⟶ pres.C₁}
    [AlgebraicGeometry.IsClosedImmersion ιZ]
    (hιZ_lift : ∀ (S : Scheme.{0}) (u : S ⟶ pres.C₁),
      D.objects.prop ⟨op S⟩ ((pres.π.app ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩) →
      ∃! a : S ⟶ Z, a ≫ ιZ = u)
    (hιZ_mem : ∀ (S : Scheme.{0}) (a : S ⟶ Z),
      D.objects.prop ⟨op S⟩ ((pres.π.app ⟨op S⟩).toFunctor.obj ⟨⟨a ≫ ιZ⟩⟩))
    (hZinv : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤))
      (x : (schemeStack (((gradedRelativeSpec U).obj (op pres.B.B)).fst).left).toSchPseudofunctor.obj
        ⟨op T⟩),
      D.objects.prop ⟨op T⟩ ((pres.π.app ⟨op T⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj x)) →
      D.objects.prop ⟨op T⟩ ((pres.π.app ⟨op T⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj
          (((cone.representedStackAction sU).m T s).obj x))))
    (J : pres.C₁.IdealSheafData) (hJ : J = ιZ.ker) (W : U.affineOpens) :
    (Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom
      ((J.comap ((gradedConeChartIso pres.B W).inv ≫
        Limits.pullback.fst pres.q W.1.ι)).ideal ⟨⊤, isAffineOpen_top _⟩)).IsHomogeneous
      (pres.B.B.obj.gradedSectionsGrading W.1) := by
  classical
  set φW : Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))) ⟶ pres.C₁ :=
    (gradedConeChartIso pres.B W).inv ≫ Limits.pullback.fst pres.q W.1.ι with hφW
  set IW : Ideal (⨁ n, Γ(pres.B.B.obj.X n, W.1)) :=
    Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom
      ((J.comap φW).ideal ⟨⊤, isAffineOpen_top _⟩) with hIW
  have hnatSpec : ∀ {R S : CommRingCat.{0}} (φ : R ⟶ S) (r : R),
      (Spec.map φ).appTop.hom ((Scheme.ΓSpecIso R).inv.hom r)
        = (Scheme.ΓSpecIso S).inv.hom (φ.hom r) := by
    intro R S φ r
    have h := Scheme.ΓSpecIso_inv_naturality φ
    have h2 := congrArg (fun f => f.hom r) h
    simp only [CommRingCat.hom_comp] at h2
    exact h2.symm
  let q0 : (⨁ n, Γ(pres.B.B.obj.X n, W.1)) →+*
      Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW) :=
    RingHom.comp (Polynomial.mapRingHom (Ideal.Quotient.mk (IW)))
      (TauCeti.GradedAlgebra.toPolynomial (pres.B.B.obj.gradedSectionsGrading W.1))
  let T0 : Scheme.{0} :=
    Spec (CommRingCat.of (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))
  let xB : T0 ⟶ Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))) :=
    Spec.map (CommRingCat.ofHom (Polynomial.C.comp (Ideal.Quotient.mk (IW))))
  let s0 : Γ(T0, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of
      (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).inv Polynomial.X
  let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B
  let AW : CommMon U.Modules := Q.obj
  letI : AW.X.IsQuasicoherent := Q.property
  let equivW := GradedQuasicoherentAlgebra.gradedSectionsEquiv pres.B.B W.1 W.2
  let W' : U.AffineZariskiSite := ⟨W.1, W.2⟩
  let xcover : T0 ⟶ AW.relativeSpecCover.X W' :=
    xB ≫ Spec.map (CommRingCat.ofHom equivW.symm.toRingHom) ≫
      eqToHom (AW.relativeSpecCover_X W').symm
  let xleft : T0 ⟶ (((gradedRelativeSpec U).obj (op pres.B.B)).fst).left :=
    xcover ≫ AW.relativeSpecCover.f W'
  have hcharts : AW.relativeSpecCover.f W' ≫ h
      = eqToHom (AW.relativeSpecCover_X W') ≫
        Spec.map (CommRingCat.ofHom equivW.toRingHom) ≫ φW := hh_charts W
  have hxleft_h : xleft ≫ h = xB ≫ φW := by
    show (xcover ≫ AW.relativeSpecCover.f W') ≫ h = xB ≫ φW
    rw [show (xcover ≫ AW.relativeSpecCover.f W') ≫ h
        = xcover ≫ (AW.relativeSpecCover.f W' ≫ h) from Category.assoc _ _ _, hcharts]
    calc xcover ≫ (eqToHom (AW.relativeSpecCover_X W') ≫
          Spec.map (CommRingCat.ofHom equivW.toRingHom) ≫ φW)
        = xB ≫ (Spec.map (CommRingCat.ofHom equivW.symm.toRingHom) ≫
          Spec.map (CommRingCat.ofHom equivW.toRingHom)) ≫ φW := by
          simp [xcover]
      _ = xB ≫ φW := by
          have hid : (CommRingCat.ofHom equivW.toRingHom) ≫
              (CommRingCat.ofHom equivW.symm.toRingHom) = 𝟙 _ := by
            ext r
            simp [equivW]
          rw [← Spec.map_comp, hid]
          simp
  let Cleft := ((gradedRelativeSpec U).obj (op pres.B.B)).fst
  let T0over : Over U := Over.mk (xleft ≫ Cleft.hom)
  let a_pt : T0over ⟶ (AffineSpace PUnit.{1} U).asOver U :=
    (AffineSpace.homAsOverEquiv (n := PUnit.{1}) T0over).symm (fun _ => s0)
  have ha_pt : AffineSpace.homAsOverEquiv (n := PUnit.{1}) T0over a_pt PUnit.unit
      = s0 := by
    rw [AffineSpace.homAsOverEquiv_apply]
    change ((AffineSpace.homAsOverEquiv T0over).symm (fun _ => s0)).left.appTop
      (AffineSpace.coord U PUnit.unit) = s0
    rw [AffineSpace.homAsOverEquiv_symm_apply_left]
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  have hxcover : xcover ≫ AW.relativeSpecCover.f W' ≫ AW.relativeSpecToBase
      = T0over.hom := rfl
  obtain ⟨y, hy1, hy2⟩ := cone.scaling_homogeneous W' T0over a_pt xcover hxcover
  have hmA : (((cone.representedStackAction sU).m T0 s0).obj ⟨⟨xleft⟩⟩).down.as
      = y ≫ AW.relativeSpecCover.f W' := by
    have h1 : ((cone.representedStackAction sU).m T0 s0).obj ⟨⟨xleft⟩⟩
        = (HodgeAtoms.Cones.scalarSectionOnTest (HodgeAtoms.schemeStackMap Cleft.hom)
          (HodgeAtoms.schemeStackMap sU) T0 s0 ⋙
          (((cone.representedStackAction sU).action).app ⟨op T0⟩).toFunctor).obj
          ⟨⟨xleft⟩⟩ := rfl
    rw [hy1, h1, HodgeAtoms.Cones.Cone.representedStackAction_action]
    exact HodgeAtoms.Cones.scalarSectionScalePoint sU _ cone.scaling.smul s0 ⟨⟨xleft⟩⟩
  let z1 : T0 ⟶ Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))) :=
    y ≫ eqToHom (AW.relativeSpecCover_X W') ≫
      Spec.map (CommRingCat.ofHom equivW.toRingHom)
  have hz1_h : (y ≫ AW.relativeSpecCover.f W') ≫ h = z1 ≫ φW :=
    calc (y ≫ AW.relativeSpecCover.f W') ≫ h
        = y ≫ (AW.relativeSpecCover.f W' ≫ h) := Category.assoc _ _ _
      _ = y ≫ (eqToHom (AW.relativeSpecCover_X W') ≫
          Spec.map (CommRingCat.ofHom equivW.toRingHom) ≫ φW) := by
          rw [hcharts]
      _ = z1 ≫ φW := by
          show y ≫ (eqToHom (AW.relativeSpecCover_X W') ≫
              Spec.map (CommRingCat.ofHom equivW.toRingHom) ≫ φW)
            = (y ≫ eqToHom (AW.relativeSpecCover_X W') ≫
              Spec.map (CommRingCat.ofHom equivW.toRingHom)) ≫ φW
          simp only [Category.assoc]
  have hnatB : ∀ t : Γ(Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))), ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).hom.hom (xB.appTop.hom t)
        = (Polynomial.C.comp (Ideal.Quotient.mk (IW)))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom t) := by
    intro t
    have h := Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (Polynomial.C.comp (Ideal.Quotient.mk (IW))) :
        CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⟶
          CommRingCat.of (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))
    have h2 := congrArg CommRingCat.Hom.hom h
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at h2
    exact DFunLike.congr_fun h2 t
  have hcomap_base : (J.comap (φW)).comap xB ≤ ⊥ := by
    apply Scheme.IdealSheafData.le_of_isAffine
    rw [Scheme.IdealSheafData.ideal_bot, Stacks.Hilbert.comap_ideal_top,
      Ideal.map_le_iff_le_comap]
    intro s hs
    have hsI : (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom s
        ∈ IW := Ideal.mem_map_of_mem _ hs
    have hkill : (Polynomial.C.comp (Ideal.Quotient.mk (IW)))
          ((Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom s) = 0 := by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hsI]
    have h0 : (Scheme.ΓSpecIso (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).hom.hom
        (xB.appTop.hom s) = 0 := by
      rw [hnatB, hkill]
    have hinv : ∀ t : Γ(Spec (CommRingCat.of
          (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW))), ⊤),
        (Scheme.ΓSpecIso (CommRingCat.of
          (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).inv.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
          (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).hom.hom t) = t := by
      intro t
      have hh := congrArg CommRingCat.Hom.hom (Iso.hom_inv_id (Scheme.ΓSpecIso
        (CommRingCat.of (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))))
      rw [CommRingCat.hom_comp, CommRingCat.hom_id] at hh
      exact DFunLike.congr_fun hh t
    have htop : xB.appTop.hom s = 0 := by
      have h3 := congrArg (Scheme.ΓSpecIso (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).inv.hom h0
      exact (hinv _).symm.trans (h3.trans (map_zero _))
    show xB.appTop.hom s ∈ (⊥ : Ideal Γ(T0, ⊤))
    exact Ideal.mem_bot.mpr htop
  have hker_base : ιZ.ker ≤ (xB ≫ φW).ker := by
    rw [← Scheme.IdealSheafData.map_bot (xB ≫ φW),
      Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.comap_comp]
    rwa [hJ] at hcomap_base
  have hprop_base : D.objects.prop ⟨op T0⟩ ((pres.π.app ⟨op T0⟩).toFunctor.obj
      ⟨⟨xB ≫ φW⟩⟩) := by
    have hfact : ∃ a : T0 ⟶ Z, a ≫ ιZ = xB ≫ φW :=
      ⟨AlgebraicGeometry.IsClosedImmersion.lift ιZ (xB ≫ φW) hker_base,
       AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _⟩
    obtain ⟨a, ha⟩ := hfact
    rw [← ha]
    exact hιZ_mem T0 a
  have hprop_xleft : D.objects.prop ⟨op T0⟩ ((pres.π.app ⟨op T0⟩).toFunctor.obj
      (((HodgeAtoms.schemeStackMap h).app ⟨op T0⟩).toFunctor.obj ⟨⟨xleft⟩⟩)) := by
    show D.objects.prop ⟨op T0⟩ ((pres.π.app ⟨op T0⟩).toFunctor.obj ⟨⟨xleft ≫ h⟩⟩)
    rw [hxleft_h]
    exact hprop_base
  have hprop_scaled := hZinv T0 s0 ⟨⟨xleft⟩⟩ hprop_xleft
  have hprop_c1 : D.objects.prop ⟨op T0⟩ ((pres.π.app ⟨op T0⟩).toFunctor.obj
      ⟨⟨z1 ≫ φW⟩⟩) := by
    have hobj : ((HodgeAtoms.schemeStackMap h).app ⟨op T0⟩).toFunctor.obj
          (((cone.representedStackAction sU).m T0 s0).obj ⟨⟨xleft⟩⟩)
        = ⟨⟨z1 ≫ φW⟩⟩ := by
      show (⟨⟨(((cone.representedStackAction sU).m T0 s0).obj ⟨⟨xleft⟩⟩).down.as ≫ h⟩⟩ :
        (schemeStack pres.C₁).toSchPseudofunctor.obj ⟨op T0⟩) = ⟨⟨z1 ≫ φW⟩⟩
      refine ULift.ext (Discrete.ext ?_)
      rw [hmA]
      exact hz1_h
    rwa [hobj] at hprop_scaled
  obtain ⟨a1, ha1, _⟩ := hιZ_lift T0 (z1 ≫ φW) hprop_c1
  have hcomap_scaled : (J.comap (φW)).comap z1 ≤ ⊥ := by
    have h1 : ιZ.ker ≤ (z1 ≫ φW).ker := by
      rw [← ha1]
      exact Scheme.Hom.le_ker_comp a1 ιZ
    rw [← Scheme.IdealSheafData.map_bot (z1 ≫ φW),
      Scheme.IdealSheafData.le_map_iff_comap_le, Scheme.IdealSheafData.comap_comp] at h1
    rwa [hJ]
  have heq_id : eqToHom (AW.relativeSpecCover_X W')
      = 𝟙 (AW.relativeSpecCover.X W') := eqToHom_refl _ (AW.relativeSpecCover_X W')
  have hterm : ∀ (n : ℕ) (b : Γ(pres.B.B.obj.X n, W.1)),
      (Scheme.ΓSpecIso (CommRingCat.of
        (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).hom.hom
          (z1.appTop.hom ((Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv
            (DirectSum.of _ n b)))
        = q0 (DirectSum.of _ n b) := by
    intro n b
    have hy2' : ∀ (n : ℕ) (b : Γ(pres.B.B.obj.X n, W.1)),
        y.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Γ(AW.X, W.1))).inv
          ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b))
        = s0 ^ n *
          xcover.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Γ(AW.X, W.1))).inv
            ((GradedQuasicoherentAlgebra.ιTotal pres.B.B n).app W.1 b)) := by
      intro n b
      have h2 := hy2 n b
      rwa [ha_pt] at h2
    exact chartTermEq W IW y xcover xB z1 s0 q0 rfl rfl rfl rfl hy2' hnatB n b
  have hq0 : ∀ f ∈ IW, q0 f = 0 := by
    intro f hf
    have hfK : (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv f
        ∈ (J.comap (φW)).ideal ⟨⊤, isAffineOpen_top _⟩ := by
      have hK : (J.comap (φW)).ideal ⟨⊤, isAffineOpen_top _⟩
          = Ideal.map (Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv.hom (IW) := by
        show _ = Ideal.map _ (Ideal.map _ _)
        have hcompId : ((Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv.hom.comp
            (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom)
          = RingHom.id _ := by
          ext t
          exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))) t
        rw [Ideal.map_map, hcompId, Ideal.map_id]
      rw [hK]
      exact Ideal.mem_map_of_mem _ hf
    have hz0 : z1.appTop.hom ((Scheme.ΓSpecIso
          (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv f) = 0 := by
      have hmem : z1.appTop.hom ((Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv f)
          ∈ ((J.comap (φW)).comap z1).ideal ⟨⊤, isAffineOpen_top _⟩ := by
        rw [Stacks.Hilbert.comap_ideal_top]
        exact Ideal.mem_map_of_mem _ hfK
      have hle := Scheme.IdealSheafData.le_def.mp hcomap_scaled ⟨⊤, isAffineOpen_top _⟩
      rw [Scheme.IdealSheafData.ideal_bot] at hle
      exact Ideal.mem_bot.mp (hle hmem)
    have htransport : (Scheme.ΓSpecIso (CommRingCat.of
          (Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW)))).hom.hom
          (z1.appTop.hom ((Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).inv f)) = q0 f := by
      have hsum : f = ∑ n ∈ (DirectSum.decompose
          (pres.B.B.obj.gradedSectionsGrading W.1) f).support,
          ((DirectSum.decompose (pres.B.B.obj.gradedSectionsGrading W.1) f n :
            (pres.B.B.obj.gradedSectionsGrading W.1) n) :
            (⨁ n, Γ(pres.B.B.obj.X n, W.1))) :=
        (DirectSum.sum_support_decompose _ _).symm
      rw [hsum]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hcoe : ((DirectSum.decompose (pres.B.B.obj.gradedSectionsGrading W.1) f n :
            (pres.B.B.obj.gradedSectionsGrading W.1) n) :
            (⨁ n, Γ(pres.B.B.obj.X n, W.1)))
          = DirectSum.of _ n (f n) :=
        DirectSum.coe_decompose_summand f n
      rw [hcoe]
      exact hterm n (f n)
    rw [← htransport, hz0]
    exact map_zero _
  intro i f hf
  have hcoeff : Ideal.Quotient.mk (IW)
      ((DirectSum.decompose (pres.B.B.obj.gradedSectionsGrading W.1) f i :
        (pres.B.B.obj.gradedSectionsGrading W.1) i) :
        (⨁ n, Γ(pres.B.B.obj.X n, W.1))) = 0 := by
    have h2 := congrArg (fun p : Polynomial ((⨁ n, Γ(pres.B.B.obj.X n, W.1)) ⧸ IW) =>
      p.coeff i) (hq0 f hf)
    simpa [q0, TauCeti.GradedAlgebra.coeff_toPolynomial] using h2
  exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff

/-- Given a cone-stack presentation of the projection from a stack with a pointed
contracting affine-line action, an equivariant atlas for the pulled-back action,
and a closed substack invariant under the action, the pullback of the closed
substack to the presenting cone is cut out by a homogeneous ideal, compatible
under restriction, whose subscheme is the 2-fibre product with the presented
stack. -/
theorem dualPicardHomogeneousIdealOfPresentation
    {Base : Scheme.{0}} {X Ecal : StackInGroupoids.{0}}
    {πX : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    {π : Ecal.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (action : Cones.PointedContractingA1Action X Ecal π πX)
    {U : Scheme.{0}} {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pres : ConeStackPresentation π U u} {sU : U ⟶ Base}
    {hsU : u ≫ πX ≅ HodgeAtoms.schemeStackMap sU}
    {cone : HodgeAtoms.Cones.Cone U pres.B}
    {h : (((gradedRelativeSpec U).obj (op pres.B.B)).fst).left ⟶ pres.C₁}
    {hh : IsIso h}
    {hh_over : h ≫ pres.q =
      (((gradedRelativeSpec U).obj (op pres.B.B)).fst).hom}
    {hh_charts : ∀ W : U.affineOpens,
      let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B
      let A : CommMon U.Modules := Q.obj
      letI : A.X.IsQuasicoherent := Q.property
      A.relativeSpecCover.f W ≫ h =
        eqToHom (A.relativeSpecCover_X W) ≫
          Spec.map (CommRingCat.ofHom
            (GradedQuasicoherentAlgebra.gradedSectionsEquiv
              pres.B.B W.1 W.2).toRingHom) ≫
          (gradedConeChartIso pres.B W).inv ≫ Limits.pullback.fst pres.q W.1.ι}
    {atlas : HodgeAtoms.Cones.EquivariantMorphism
      (cone.representedStackAction sU)
      (action.pullback u (HodgeAtoms.schemeStackMap sU) hsU)}
    (hatlas : atlas.φ = HodgeAtoms.schemeStackMap h ≫ pres.π_pullback)
    (D : ClosedSubstack Ecal)
    (hD : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (c : T.as.unop.presheaf.obj (op ⊤))
      (x : Ecal.toSchPseudofunctor.obj T),
      D.objects.prop T x → D.objects.prop T ((action.m T.as.unop c).obj x)) :
    ∃ (J_hom : ∀ W : U.affineOpens,
        HomogeneousIdeal (pres.B.B.obj.gradedSectionsGrading W.1))
      (J : pres.C₁.IdealSheafData),
      (∀ (W W' : U.affineOpens) (h₀ : W'.1 ≤ W.1),
        Ideal.map (pres.B.B.obj.restrictGradedSectionsGradedHom (homOfLE h₀)).toRingHom
          (J_hom W).toIdeal = (J_hom W').toIdeal) ∧
      (∀ W : U.affineOpens,
        Ideal.map
          (Scheme.ΓSpecIso
            (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom
          ((J.comap ((gradedConeChartIso pres.B W).inv ≫
            Limits.pullback.fst pres.q W.1.ι)).ideal ⟨⊤, isAffineOpen_top _⟩) =
          (J_hom W).toIdeal) ∧
      (letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
       ∃ toSubcone : StackInGroupoids.Hom (schemeStack J.subscheme) D.toStack,
         IsTwoCartesian toSubcone (HodgeAtoms.schemeStackMap J.subschemeι)
           D.objects.ι pres.π) := by
  -- Step 1: the pullback of `D` along `pres.π` is a closed subscheme of `pres.C₁`.
  letI : D.objects.IsClosedUnderMapObj := D.isClosedUnderMapObj
  obtain ⟨_, _, hrepV⟩ := D.isClosedImmersion
  obtain ⟨RV, hRV⟩ := hrepV pres.C₁ pres.π
  have hrepBase : yoneda.relativelyRepresentable RV.toBase := hRV.rep
  let g_id : yoneda.obj pres.C₁ ⟶ yoneda.obj pres.C₁ := 𝟙 _
  let Z : Scheme.{0} := hrepBase.pullback g_id
  let ιZ : Z ⟶ pres.C₁ := hrepBase.snd g_id
  have hpbZ : IsPullback (hrepBase.fst g_id) (yoneda.map ιZ) RV.toBase g_id :=
    hrepBase.isPullback g_id
  have hιZ_closed : AlgebraicGeometry.IsClosedImmersion ιZ :=
    hRV.property g_id (hrepBase.fst g_id) ιZ hpbZ
  have _ : IsIso (hrepBase.fst g_id) := hpbZ.isIso_fst_of_isIso
  let eZ : yoneda.obj Z ≅ RV.space := asIso (hrepBase.fst g_id)
  have heZ : eZ.hom ≫ RV.toBase = yoneda.map ιZ := by
    simpa [eZ, g_id] using hpbZ.w
  have hιZ_lift : ∀ (S : Scheme.{0}) (u : S ⟶ pres.C₁),
      D.objects.prop ⟨op S⟩ ((pres.π.app ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩) →
      ∃! a : S ⟶ Z, a ≫ ιZ = u := by
    intro S u hu
    let c : Limits.CategoricalPullback
        ((Pseudofunctor.ObjectProperty.ι D.objects).app ⟨op S⟩).toFunctor
        (pres.π.app ⟨op S⟩).toFunctor :=
      ⟨⟨(pres.π.app ⟨op S⟩).toFunctor.obj ⟨⟨u⟩⟩, hu⟩, ⟨⟨u⟩⟩, Iso.refl _⟩
    have _ : (RV.equiv (op S)).IsEquivalence := RV.isEquivalence (op S)
    let x_obj := (RV.equiv (op S)).objPreimage c
    let α := (RV.equiv (op S)).objObjPreimageIso c
    have hx : RV.toBase.app (op S) (pt RV.space x_obj) = u :=
      hom_eq (yoneda.obj pres.C₁) α.hom.snd
    let a : S ⟶ Z := eZ.inv.app (op S) (pt RV.space x_obj)
    haveI : AlgebraicGeometry.IsClosedImmersion ιZ := hιZ_closed
    have ha : a ≫ ιZ = u := by
      calc a ≫ ιZ
          = (yoneda.map ιZ).app (op S) a := rfl
        _ = (eZ.hom ≫ RV.toBase).app (op S) (eZ.inv.app (op S) (pt RV.space x_obj)) := by
            rw [← heZ]
        _ = RV.toBase.app (op S) ((eZ.inv ≫ eZ.hom).app (op S) (pt RV.space x_obj)) := rfl
        _ = RV.toBase.app (op S) (pt RV.space x_obj) := by simp
        _ = u := hx
    exact ⟨a, ha, fun a' ha' => (cancel_mono ιZ).mp (ha'.trans ha.symm)⟩
  haveI : AlgebraicGeometry.IsClosedImmersion ιZ := hιZ_closed
  have hιZ_mem : ∀ (S : Scheme.{0}) (a : S ⟶ Z),
      D.objects.prop ⟨op S⟩ ((pres.π.app ⟨op S⟩).toFunctor.obj ⟨⟨a ≫ ιZ⟩⟩) := by
    intro S a
    let xS : RV.space.obj (op S) := eZ.hom.app (op S) a
    let cS := (RV.equiv (op S)).obj
      (show ULift.{1} (Discrete (RV.space.obj (op S))) from ⟨⟨xS⟩⟩)
    have hcS_snd : cS.snd
        = (show (schemeStack pres.C₁).toSchPseudofunctor.obj ⟨op S⟩ from ⟨⟨a ≫ ιZ⟩⟩) := by
      refine ULift.ext (Discrete.ext ?_)
      change RV.toBase.app (op S) (eZ.hom.app (op S) a) = a ≫ ιZ
      change (eZ.hom ≫ RV.toBase).app (op S) a = (yoneda.map ιZ).app (op S) a
      rw [heZ]
    have htarget : ((pres.π.app ⟨op S⟩).toFunctor.obj ⟨⟨a ≫ ιZ⟩⟩)
        = ((pres.π.app ⟨op S⟩).toFunctor.obj cS.snd) := by rw [hcS_snd]
    rw [htarget]
    have _ := D.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op S⟩
    exact (D.objects.prop ⟨op S⟩).prop_of_iso cS.iso cS.fst.property
  -- The ideal sheaf of the pullback subscheme.
  let J : pres.C₁.IdealSheafData := ιZ.ker
  have hkerJ : J.subschemeι.ker = ιZ.ker := Scheme.IdealSheafData.ker_subschemeι J
  have hIsoLift : IsIso (AlgebraicGeometry.IsClosedImmersion.lift
      J.subschemeι ιZ hkerJ.le) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_lift _ _ hkerJ
  let eJ : Z ≅ J.subscheme := asIso (AlgebraicGeometry.IsClosedImmersion.lift
    J.subschemeι ιZ hkerJ.le)
  have heJ : eJ.hom ≫ J.subschemeι = ιZ :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  -- Step 3: invariance of the pullback under the represented cone action.
  have hZinv : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤))
      (x : (schemeStack (((gradedRelativeSpec U).obj (op pres.B.B)).fst).left).toSchPseudofunctor.obj
        ⟨op T⟩),
      D.objects.prop ⟨op T⟩ ((pres.π.app ⟨op T⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj x)) →
      D.objects.prop ⟨op T⟩ ((pres.π.app ⟨op T⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj
          (((cone.representedStackAction sU).m T s).obj x))) := by
    intro T s x hx
    have hcmp := action.pullbackComparisons u (HodgeAtoms.schemeStackMap sU) hsU
    have mProj := hcmp.choose_spec.2.choose_spec.choose
    obtain ⟨eπ⟩ := pres.π_pullback_fst
    have hφobj : ∀ z, (atlas.φ.app ⟨op T⟩).toFunctor.obj z
        = ((pres.π_pullback.app ⟨op T⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj z)) := by
      intro z; rw [hatlas]; rfl
    let e1 : ((pres.π.app ⟨op T⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj
            (((cone.representedStackAction sU).m T s).obj x)))
        ≅ ((action.m T s).obj ((pres.π.app ⟨op T⟩).toFunctor.obj
          (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj x))) :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eπ ⟨op T⟩)).app _).symm ≪≫
        eqToIso (congrArg
          (((TauCeti.Stack.twoFiberProduct.fst π u).app ⟨op T⟩).toFunctor.obj)
          (hφobj _).symm) ≪≫
        (((TauCeti.Stack.twoFiberProduct.fst π u).app ⟨op T⟩).toFunctor.mapIso
          ((atlas.actMod T s).app x)) ≪≫
        (mProj T s).app _ ≪≫
        eqToIso (congrArg (fun w => ((action.m T s).obj
          (((TauCeti.Stack.twoFiberProduct.fst π u).app ⟨op T⟩).toFunctor.obj w)))
          (hφobj x)) ≪≫
        ((action.m T s).mapIso (show
          (((TauCeti.Stack.twoFiberProduct.fst π u).app ⟨op T⟩).toFunctor.obj
            ((pres.π_pullback.app ⟨op T⟩).toFunctor.obj
              (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj x)))
          ≅ ((pres.π.app ⟨op T⟩).toFunctor.obj
            (((HodgeAtoms.schemeStackMap h).app ⟨op T⟩).toFunctor.obj x)) from
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eπ ⟨op T⟩)).app _))
    have _ := D.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
    exact (D.objects.prop ⟨op T⟩).prop_of_iso e1.symm (hD ⟨op T⟩ s _ hx)
  -- Step 4: homogeneity of the chart ideals.
  set φchart : ∀ W : U.affineOpens, Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))
      ⟶ pres.C₁ := fun W => (gradedConeChartIso pres.B W).inv ≫
        Limits.pullback.fst pres.q W.1.ι with hφchart
  set Ione : ∀ W : U.affineOpens, Ideal (⨁ n, Γ(pres.B.B.obj.X n, W.1)) := fun W =>
    Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom
      ((J.comap (φchart W)).ideal ⟨⊤, isAffineOpen_top _⟩) with hIone
  have hJhomog : ∀ W : U.affineOpens,
      (Ione W).IsHomogeneous (pres.B.B.obj.gradedSectionsGrading W.1) := by
    intro W
    exact homogeneousChartIdeal (πX := πX) hh_charts D hιZ_lift hιZ_mem hZinv J rfl W
  -- Step 5: compatibility under restriction.
  have hcompat : ∀ (W W' : U.affineOpens) (h₀ : W'.1 ≤ W.1),
      Ideal.map (pres.B.B.obj.restrictGradedSectionsGradedHom (homOfLE h₀)).toRingHom
        (Ione W) = (Ione W') := by
    intro W W' h₀
    have hφ' : φchart W'
        = Spec.map (CommRingCat.ofHom
            (pres.B.B.obj.restrictGradedSectionsGradedHom (homOfLE h₀)).toRingHom)
          ≫ φchart W :=
      (ConeStackPresentation.gradedConeChartIso_restrict pres.B W W' h₀).symm.trans
        (Category.assoc _ _ _).symm
    have hnat : ∀ s : Γ(Spec (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1))), ⊤),
        (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W'.1)))).hom.hom
            ((Spec.map (CommRingCat.ofHom
              (pres.B.B.obj.restrictGradedSectionsGradedHom (homOfLE h₀)).toRingHom)).appTop.hom s)
          = (pres.B.B.obj.restrictGradedSectionsGradedHom (homOfLE h₀)).toRingHom
            ((Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom s) := by
      intro s
      have h := Scheme.ΓSpecIso_naturality
        (CommRingCat.ofHom
          (pres.B.B.obj.restrictGradedSectionsGradedHom (homOfLE h₀)).toRingHom)
      have h2 := congrArg CommRingCat.Hom.hom h
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at h2
      exact DFunLike.congr_fun h2 s
    have hI' : Ione W'
        = Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W'.1)))).hom.hom
          (Ideal.map
            (Spec.map (CommRingCat.ofHom
              (pres.B.B.obj.restrictGradedSectionsGradedHom (homOfLE h₀)).toRingHom)).appTop.hom
            ((J.comap (φchart W)).ideal ⟨⊤, isAffineOpen_top _⟩)) := by
      show Ideal.map _ ((J.comap (φchart W')).ideal ⟨⊤, isAffineOpen_top _⟩) = _
      rw [hφ', Scheme.IdealSheafData.comap_comp, Stacks.Hilbert.comap_ideal_top]
    rw [hI']
    show Ideal.map _ (Ione W) = _
    rw [hIone]
    simp only []
    rw [Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext fun s => (hnat s).symm
  -- Step 6: the subscheme square is 2-Cartesian.
  have hcart : ∃ toSubcone : StackInGroupoids.Hom (schemeStack J.subscheme) D.toStack,
      IsTwoCartesian toSubcone (HodgeAtoms.schemeStackMap J.subschemeι)
        D.objects.ι pres.π := by
    let e₀ : yoneda.obj J.subscheme ≅ RV.space := yoneda.mapIso eJ.symm ≪≫ eZ
    have he₀ : e₀.hom ≫ RV.toBase = yoneda.map J.subschemeι := by
      show yoneda.map eJ.symm.hom ≫ (eZ.hom ≫ RV.toBase) = yoneda.map J.subschemeι
      rw [heZ, ← yoneda.map_comp]
      congr 1
      show eJ.symm.hom ≫ ιZ = J.subschemeι
      rw [← heJ, ← Category.assoc]; simp
    have h₀eq : yoneda.preimage (e₀.hom ≫ RV.toBase) = J.subschemeι := by
      rw [he₀]
      exact yoneda.preimage_map J.subschemeι
    have hcart0 := spaceRep_isTwoCartesian (X := ⟨D.objects.fullsubcategory,
      objectProperty_fullsubcategory_isGroupoid Ecal D.objects, D.isStack⟩)
      D.objects.ι pres.π RV e₀
    refine ⟨(HodgeAtoms.Stack.ofPresheafHom e₀.hom :
        (schemeStack J.subscheme).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{1} RV.space) ≫
      RV.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst D.objects.ι pres.π, ?_⟩
    rw [h₀eq] at hcart0
    exact hcart0
  exact ⟨fun W => ⟨Ione W, hJhomog W⟩, J, hcompat, fun W => rfl, hcart⟩

end HodgeAtoms
