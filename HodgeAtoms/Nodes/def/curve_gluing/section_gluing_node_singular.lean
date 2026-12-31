module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_family
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_node_singular.commring_pullback
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_node_singular.pullback_cotangent
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_normalization_sequence
import HodgeAtoms.Nodes.«def».curve_gluing.section_gluing_pushout
import StacksFrontier.AlgebraicGeometry.AffineOpensRestrictionFlat
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.RingTheory.Kaehler.UnramifiedBase

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Over an affine base `Spec R`, the node section of the clutching factors through the relative
singular locus, the closed subscheme cut out by the first Fitting ideal of `Ω_{C/R}`. -/
@[blueprint "section_gluing_node_singular"]
theorem sectionGluing_node_singular {R : Type u} [CommRing R] {m n : ℕ}
    (P : PointedPrestableFamily (Spec (.of R)) (m + 1))
    (Q : PointedPrestableFamily (Spec (.of R)) (n + 1)) :
    haveI := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
    letI : (sectionGluingFamily P Q).total.Over (Spec (.of R)) :=
      ⟨(sectionGluingFamily P Q).toBase⟩
    haveI : Flat ((sectionGluingFamily P Q).total ↘ Spec (.of R)) :=
      (inferInstance : Flat (sectionGluingFamily P Q).toBase)
    haveI : LocallyOfFinitePresentation ((sectionGluingFamily P Q).total ↘ Spec (.of R)) :=
      (inferInstance : LocallyOfFinitePresentation (sectionGluingFamily P Q).toBase)
    haveI : PureRelativeDimension 1 ((sectionGluingFamily P Q).total ↘ Spec (.of R)) :=
      (inferInstance : PureRelativeDimension 1 (sectionGluingFamily P Q).toBase)
    ∃ y : Spec (.of R) ⟶ ((sectionGluingFamily P Q).total.singularLocus R).subscheme,
      y ≫ ((sectionGluingFamily P Q).total.singularLocus R).subschemeι =
        P.marking (Fin.last m) ≫ pushout.inl _ _ := by
  have := hasPushout_of_isClosedImmersion (P.marking (Fin.last m)) (Q.marking (Fin.last n))
  let C := sectionGluingFamily P Q
  let : C.total.Over (Spec (.of R)) := ⟨C.toBase⟩
  have : Flat (C.total ↘ Spec (.of R)) := (inferInstance : Flat C.toBase)
  have : LocallyOfFinitePresentation (C.total ↘ Spec (.of R)) :=
    (inferInstance : LocallyOfFinitePresentation C.toBase)
  have : PureRelativeDimension 1 (C.total ↘ Spec (.of R)) :=
    (inferInstance : PureRelativeDimension 1 C.toBase)
  let inl : P.total ⟶ C.total := pushout.inl _ _
  let inr : Q.total ⟶ C.total := pushout.inr _ _
  let sP : Spec (.of R) ⟶ P.total := P.marking (Fin.last m)
  let sQ : Spec (.of R) ⟶ Q.total := Q.marking (Fin.last n)
  let s : Spec (.of R) ⟶ C.total := sP ≫ inl
  have hpush := sectionGluing_pushout P Q
  have hinl_closed : IsClosedImmersion inl := hpush.2.1
  have hinr_closed : IsClosedImmersion inr := hpush.2.2.1
  have hs_sec : s ≫ C.toBase = 𝟙 (Spec (.of R)) := hpush.2.2.2
  have hs_eq : sP ≫ inl = sQ ≫ inr := pushout.condition
  have hinl_base : inl ≫ C.toBase = P.toBase := pushout.inl_desc _ _ _
  have hinr_base : inr ≫ C.toBase = Q.toBase := pushout.inr_desc _ _ _
  have happLE_congr : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (_ : f = g) {V : Y.Opens}
      {U : X.Opens} (ef : U ≤ f ⁻¹ᵁ V) (eg : U ≤ g ⁻¹ᵁ V),
      f.appLE V U ef = g.appLE V U eg := by
    rintro _ _ _ _ rfl _ _ _ _; rfl
  suffices hle : C.total.singularLocus R ≤ s.ker from
    ⟨s.toImage ≫ Scheme.IdealSheafData.inclusion hle, by
      rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι, Scheme.Hom.toImage_imageι]
      rfl⟩
  refine Scheme.IdealSheafData.le_ker_of_forall_exists (C.total.singularLocus R) s fun p => ?_
  -- Step 1: Local nonzerodivisor equations for the last markings on P and Q near p.
  obtain ⟨VP, hpP, a, ha_reg, ha_eq⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp
      (P.isRelativeEffectiveCartier_ker_marking (Fin.last m)).isEffectiveCartier (sP p)
  obtain ⟨VQ, hpQ, b, hb_reg, hb_eq⟩ :=
    (Scheme.IdealSheafData.isEffectiveCartier_iff _).mp
      (Q.isRelativeEffectiveCartier_ker_marking (Fin.last n)).isEffectiveCartier (sQ p)
  -- Step 2: Open neighbourhood of s(p) in C whose preimages in P and Q lie inside VP and VQ.
  have hZP_closed : IsClosed (inl '' (VP.val : Set P.total)ᶜ) :=
    inl.isClosedEmbedding.isClosedMap _ VP.val.isOpen.isClosed_compl
  have hZQ_closed : IsClosed (inr '' (VQ.val : Set Q.total)ᶜ) :=
    inr.isClosedEmbedding.isClosedMap _ VQ.val.isOpen.isClosed_compl
  let O : C.total.Opens :=
    ⟨(inl '' (VP.val : Set P.total)ᶜ ∪ inr '' (VQ.val : Set Q.total)ᶜ)ᶜ,
      (hZP_closed.union hZQ_closed).isOpen_compl⟩
  have hspO : s p ∈ O := by
    rintro (⟨x, hx, hxeq⟩ | ⟨y, hy, hyeq⟩)
    · have hx' : x = sP p :=
        inl.isClosedEmbedding.injective (hxeq.trans (Scheme.Hom.comp_apply sP inl p))
      exact hx (hx' ▸ hpP)
    · have hspQ : s p = inr (sQ p) := by
        rw [show s = sQ ≫ inr from hs_eq, Scheme.Hom.comp_apply]
      have hy' : y = sQ p := inr.isClosedEmbedding.injective (hyeq.trans hspQ)
      exact hy (hy' ▸ hpQ)
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hspU₀, hU₀O⟩ :=
    C.total.isBasis_affineOpens.exists_subset_of_mem_open hspO O.isOpen
  -- Shrink the base to a basic open W = D(c) with p ∈ W ⊆ s⁻¹(U₀) and set U = U₀ ∩ π⁻¹(W).
  obtain ⟨c, hcW, hpW⟩ :=
    (isAffineOpen_top (Spec (.of R))).exists_basicOpen_le (V := s ⁻¹ᵁ U₀)
      ⟨p, hspU₀⟩ (Set.mem_univ p)
  let W : (Spec (.of R)).Opens := (Spec (.of R)).basicOpen c
  let U : C.total.affineOpens :=
    C.total.affineBasicOpen (U := ⟨U₀, hU₀⟩) (C.toBase.appLE ⊤ U₀ le_top c)
  have hU_eq : U.val = U₀ ⊓ C.toBase ⁻¹ᵁ W :=
    Scheme.basicOpen_appLE C.toBase U₀ ⊤ le_top c
  have hU_le_U₀ : U.val ≤ U₀ := hU_eq ▸ inf_le_left
  have hU_le_base : U.val ≤ C.toBase ⁻¹ᵁ W := hU_eq ▸ inf_le_right
  have hs_base : ∀ z : Spec (.of R), C.toBase (s z) = z := fun z => by
    have := congrArg (fun f : Spec (.of R) ⟶ Spec (.of R) => f z) hs_sec
    simpa [Scheme.Hom.comp_apply] using this
  have hsU : s ⁻¹ᵁ U.val = W := by
    ext z
    simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, hU_eq, TopologicalSpace.Opens.mem_inf,
      hs_base]
    exact ⟨And.right, fun hz => ⟨hcW hz, hz⟩⟩
  refine ⟨U, W, hsU.ge, hpW, ?_⟩
  -- Step 3: Pass from R-differentials to R'-differentials where R' = Γ(Spec R, W).
  let R' := Γ(Spec (.of R), W)
  let : Algebra R Γ(C.total, U) :=
    ((C.total.baseRingToStructurePresheaf R).app (Opposite.op U.val)).hom.toAlgebra
  have : Algebra.FiniteType R Γ(C.total, U) :=
    finiteType_sections_of_locallyOfFiniteType R C.total U
  rw [Scheme.singularLocus_ideal R C.total U]
  let : Algebra R Γ(Spec (.of R), ⊤) := (Scheme.ΓSpecIso (.of R)).inv.hom.toAlgebra
  have : IsLocalization.Away c R' :=
    (isAffineOpen_top (Spec (.of R))).isLocalization_basicOpen c
  let : Algebra R R' :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫
      (Spec (.of R)).presheaf.map (homOfLE (Scheme.basicOpen_le _ c)).op).hom.toAlgebra
  have : IsScalarTower R Γ(Spec (.of R), ⊤) R' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let : Algebra R' Γ(C.total, U) := (C.toBase.appLE W U.val hU_le_base).hom.toAlgebra
  have : IsScalarTower R R' Γ(C.total, U) := IsScalarTower.of_algebraMap_eq fun r => by
    change ((C.total.baseRingToStructurePresheaf R).app (Opposite.op U.val)).hom r =
      (C.toBase.appLE W U.val hU_le_base).hom
        (((Scheme.ΓSpecIso (.of R)).inv ≫
          (Spec (.of R)).presheaf.map (homOfLE (Scheme.basicOpen_le _ c)).op).hom r)
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_comp, RingHom.comp_apply]
    change (C.toBase.appLE ⊤ U.val le_top).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) =
      ((Spec (.of R)).presheaf.map (homOfLE (Scheme.basicOpen_le _ c)).op ≫
        C.toBase.appLE W U.val hU_le_base).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)
    rw [Scheme.Hom.map_appLE]
  have : Algebra.FormallyEtale R Γ(Spec (.of R), ⊤) :=
    Algebra.FormallyEtale.of_equiv
      (AlgEquiv.ofBijective (Algebra.ofId R Γ(Spec (.of R), ⊤))
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv))
  have : Algebra.FormallyEtale Γ(Spec (.of R), ⊤) R' :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers c)
  have : Algebra.FormallyEtale R R' :=
    Algebra.FormallyEtale.comp R Γ(Spec (.of R), ⊤) R'
  have : Algebra.FiniteType R' Γ(C.total, U) :=
    Algebra.FiniteType.of_restrictScalars_finiteType R R' Γ(C.total, U)
  rw [TauCeti.fittingIdeal_congr
    (KaehlerDifferential.equivOfFormallyUnramifiedBase R R' Γ(C.total, U)) 1]
  -- Step 4: Set up the pullback square of R'-algebras over W on U, inl⁻¹(U), and inr⁻¹(U).
  let UP : P.total.affineOpens := ⟨inl ⁻¹ᵁ U.val, U.property.preimage inl⟩
  let UQ : Q.total.affineOpens := ⟨inr ⁻¹ᵁ U.val, U.property.preimage inr⟩
  have hUP_le_VP : UP ≤ VP := fun x hx => by
    by_contra hnot
    exact hU₀O (hU_le_U₀ hx) (Or.inl ⟨x, hnot, rfl⟩)
  have hUQ_le_VQ : UQ ≤ VQ := fun y hy => by
    by_contra hnot
    exact hU₀O (hU_le_U₀ hy) (Or.inr ⟨y, hnot, rfl⟩)
  have hUP_base : UP.val ≤ P.toBase ⁻¹ᵁ W := by
    intro x hx
    change P.toBase x ∈ W
    have h1 : C.toBase (inl x) ∈ W := hU_le_base hx
    have h2 : C.toBase (inl x) = P.toBase x := by
      have := congrArg (fun f : P.total ⟶ Spec (.of R) => f x) hinl_base
      simpa [Scheme.Hom.comp_apply] using this
    exact h2 ▸ h1
  have hUQ_base : UQ.val ≤ Q.toBase ⁻¹ᵁ W := by
    intro y hy
    change Q.toBase y ∈ W
    have h1 : C.toBase (inr y) ∈ W := hU_le_base hy
    have h2 : C.toBase (inr y) = Q.toBase y := by
      have := congrArg (fun f : Q.total ⟶ Spec (.of R) => f y) hinr_base
      simpa [Scheme.Hom.comp_apply] using this
    exact h2 ▸ h1
  have hPW : sP ⁻¹ᵁ UP.val = W := by
    simpa [UP, s] using hsU
  have hsQ_U : (sQ ≫ inr) ⁻¹ᵁ U.val = W := by
    rw [← hs_eq]
    exact hsU
  have hQW : sQ ⁻¹ᵁ UQ.val = W := by
    simpa [UQ] using hsQ_U
  let : Algebra R' Γ(P.total, UP) := (P.toBase.appLE W UP.val hUP_base).hom.toAlgebra
  let : Algebra R' Γ(Q.total, UQ) := (Q.toBase.appLE W UQ.val hUQ_base).hom.toAlgebra
  have hinl_app : inl.app U.val = inl.appLE U.val UP.val le_rfl :=
    Scheme.Hom.app_eq_appLE inl
  have hinr_app : inr.app U.val = inr.appLE U.val UQ.val le_rfl :=
    Scheme.Hom.app_eq_appLE inr
  let pA : Γ(C.total, U) →ₐ[R'] Γ(P.total, UP) :=
    { (inl.app U.val).hom with
      commutes' := fun r => by
        have hcomp : C.toBase.appLE W U.val hU_le_base ≫ inl.app U.val =
            P.toBase.appLE W UP.val hUP_base := by
          rw [hinl_app, Scheme.Hom.appLE_comp_appLE]
          exact happLE_congr hinl_base _ _
        exact congrArg (fun f : R' ⟶ Γ(P.total, UP) => f.hom r) hcomp }
  let pB : Γ(C.total, U) →ₐ[R'] Γ(Q.total, UQ) :=
    { (inr.app U.val).hom with
      commutes' := fun r => by
        have hcomp : C.toBase.appLE W U.val hU_le_base ≫ inr.app U.val =
            Q.toBase.appLE W UQ.val hUQ_base := by
          rw [hinr_app, Scheme.Hom.appLE_comp_appLE]
          exact happLE_congr hinr_base _ _
        exact congrArg (fun f : R' ⟶ Γ(Q.total, UQ) => f.hom r) hcomp }
  let sA : Γ(P.total, UP) →ₐ[R'] R' :=
    { (sP.appLE UP.val W hPW.ge).hom with
      commutes' := fun r => by
        have hcomp : P.toBase.appLE W UP.val hUP_base ≫ sP.appLE UP.val W hPW.ge = 𝟙 R' := by
          rw [Scheme.Hom.appLE_comp_appLE]
          exact Scheme.Hom.appLE_eq_id_of_eq_id (P.marking_comp_toBase (Fin.last m)) W _
        exact congrArg (fun f : R' ⟶ R' => f.hom r) hcomp }
  let sB : Γ(Q.total, UQ) →ₐ[R'] R' :=
    { (sQ.appLE UQ.val W hQW.ge).hom with
      commutes' := fun r => by
        have hcomp : Q.toBase.appLE W UQ.val hUQ_base ≫ sQ.appLE UQ.val W hQW.ge = 𝟙 R' := by
          rw [Scheme.Hom.appLE_comp_appLE]
          exact Scheme.Hom.appLE_eq_id_of_eq_id (Q.marking_comp_toBase (Fin.last n)) W _
        exact congrArg (fun f : R' ⟶ R' => f.hom r) hcomp }
  have hsC_eq : ((sA.comp pA : Γ(C.total, U) →ₐ[R'] R') : Γ(C.total, U) →+* R') =
      (s.appLE U.val W hsU.ge).hom := by
    ext x
    have hcomp : inl.app U.val ≫ sP.appLE UP.val W hPW.ge = s.appLE U.val W hsU.ge := by
      rw [hinl_app, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun f : Γ(C.total, U) ⟶ R' => f.hom x) hcomp
  have hcomm : sA.comp pA = sB.comp pB := by
    ext x
    have h1 : inl.app U.val ≫ sP.appLE UP.val W hPW.ge = s.appLE U.val W hsU.ge := by
      rw [hinl_app, Scheme.Hom.appLE_comp_appLE]
    have h2 : inr.app U.val ≫ sQ.appLE UQ.val W hQW.ge =
        (sQ ≫ inr).appLE U.val W hsQ_U.ge := by
      rw [hinr_app, Scheme.Hom.appLE_comp_appLE]
    have h3 : s.appLE U.val W hsU.ge = (sQ ≫ inr).appLE U.val W hsQ_U.ge :=
      happLE_congr hs_eq _ _
    exact congrArg (fun f : Γ(C.total, U) ⟶ R' => f.hom x) (h1.trans (h3.trans h2.symm))
  -- Pullback property from sectionGluing_normalizationSequence.
  have hnorm := sectionGluing_normalizationSequence P Q U.val (hPW.trans hQW.symm)
  have hpb_cat := isPullback_appLE_of_isPullback_app hPW hQW hnorm
  have hpb : ∀ (x : Γ(P.total, UP)) (y : Γ(Q.total, UQ)),
      sA x = sB y → ∃! z : Γ(C.total, U), pA z = x ∧ pB z = y :=
    fun x y hxy => existsUnique_of_isPullback_commRingCat hpb_cat x y hxy
  -- Step 5: Restrict the regular generators a and b to UP and UQ.
  have hkerP : RingHom.ker (sA : Γ(P.total, UP) →+* R') =
      Ideal.span {(P.total.presheaf.map (homOfLE hUP_le_VP).op).hom a} := by
    have hmap := sP.ker.map_ideal hUP_le_VP
    rw [ha_eq, Ideal.map_span, Set.image_singleton] at hmap
    rw [hmap, Scheme.Hom.ker_apply]
    have hres_inj : Function.Injective ((Spec (.of R)).presheaf.map (homOfLE hPW.ge).op).hom := by
      rw [Subsingleton.elim (homOfLE hPW.ge) (eqToHom hPW.symm)]
      exact (ConcreteCategory.bijective_of_isIso _).1
    exact RingHom.ker_comp_of_injective (sP.app UP.val).hom hres_inj
  have hkerQ : RingHom.ker (sB : Γ(Q.total, UQ) →+* R') =
      Ideal.span {(Q.total.presheaf.map (homOfLE hUQ_le_VQ).op).hom b} := by
    have hmap := sQ.ker.map_ideal hUQ_le_VQ
    rw [hb_eq, Ideal.map_span, Set.image_singleton] at hmap
    rw [hmap, Scheme.Hom.ker_apply]
    have hres_inj : Function.Injective ((Spec (.of R)).presheaf.map (homOfLE hQW.ge).op).hom := by
      rw [Subsingleton.elim (homOfLE hQW.ge) (eqToHom hQW.symm)]
      exact (ConcreteCategory.bijective_of_isIso _).1
    exact RingHom.ker_comp_of_injective (sQ.app UQ.val).hom hres_inj
  have hregP : IsSMulRegular Γ(P.total, UP)
      ((P.total.presheaf.map (homOfLE hUP_le_VP).op).hom a) := by
    let : Algebra Γ(P.total, VP) Γ(P.total, UP) :=
      (P.total.presheaf.map (homOfLE hUP_le_VP).op).hom.toAlgebra
    have : Module.Flat Γ(P.total, VP) Γ(P.total, UP) :=
      Stacks.AlgebraicGeometry.IsAffineOpen.moduleFlat_presheaf_map UP.property VP.property hUP_le_VP
    exact ha_reg.of_flat
  have hregQ : IsSMulRegular Γ(Q.total, UQ)
      ((Q.total.presheaf.map (homOfLE hUQ_le_VQ).op).hom b) := by
    let : Algebra Γ(Q.total, VQ) Γ(Q.total, UQ) :=
      (Q.total.presheaf.map (homOfLE hUQ_le_VQ).op).hom.toAlgebra
    have : Module.Flat Γ(Q.total, VQ) Γ(Q.total, UQ) :=
      Stacks.AlgebraicGeometry.IsAffineOpen.moduleFlat_presheaf_map UQ.property VQ.property hUQ_le_VQ
    exact hb_reg.of_flat
  rw [← hsC_eq]
  exact fittingIdeal_kaehlerDifferential_le_ker_of_pullback sA sB pA pB hcomm hpb
    _ hregP hkerP _ hregQ hkerQ

end HodgeAtoms
