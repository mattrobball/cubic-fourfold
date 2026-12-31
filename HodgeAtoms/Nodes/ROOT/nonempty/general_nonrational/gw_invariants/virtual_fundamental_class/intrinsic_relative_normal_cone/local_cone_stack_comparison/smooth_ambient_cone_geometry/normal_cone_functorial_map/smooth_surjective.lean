module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing.normalConeAmbientGluingIso
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.chart_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.graded_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_functorial_map.normal_cone_chart
import Hironaka.Scheme.Smooth.SmoothAmbientLift

/-!
# The normal cone comparison morphism is smooth and surjective
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "GradedChart" j:arg =>
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered (Scheme.Hom.ker j))

variable {U U' P P' : Scheme.{u}}
  {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
  [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]

/-- The chart-determined morphism `α : C' ⟶ h^* C` is smooth and surjective: over every affine
chart pair it is the spectrum of the graded map of a smooth ring homomorphism, tensored with the
étale map of the quotient rings. -/
theorem smooth_surjective_of_chart (eq : i' ≫ q = h ≫ i)
    (α : (Over.mk i'.normalConeToBase) ⟶ (Over.pullback h).obj (Over.mk i.normalConeToBase))
    (hα : ∀ (O : P.affineOpens) (O' : P'.affineOpens) (le : O'.1 ≤ q ⁻¹ᵁ O.1),
      let φ := (q.app O.1 ≫ P'.presheaf.map (homOfLE le).op).hom
      ∃ hφ : i.ker.ideal O ≤ (i'.ker.ideal O').comap φ,
        ∀ (T : Scheme.{u}) (c : T ⟶ i'.normalCone)
          (χ : T ⟶ Spec (CommRingCat.of (i'.ker.ideal O').AssociatedGraded)),
          c ≫ (HodgeAtoms.normalConeAmbientGluingIso i').hom.left ≫
            pullback.fst (GradedChart i').toBase i' = χ ≫ (GradedChart i').cover.f O' →
          c ≫ α.left ≫ pullback.fst i.normalConeToBase h ≫
            (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
            pullback.fst (GradedChart i).toBase i =
            χ ≫ Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map φ hφ)) ≫
              (GradedChart i).cover.f O) :
    Smooth α.left ∧ Surjective α.left := by
  -- A standard smooth affine chart pair around every point of `U'`.
  have hchart : ∀ u' : U', ∃ (O : P.affineOpens) (O' : P'.affineOpens)
      (le : O'.1 ≤ q ⁻¹ᵁ O.1), i' u' ∈ O'.1 ∧ (q.appLE O.1 O'.1 le).hom.IsStandardSmooth := by
    intro u'
    obtain ⟨O, hO, hxO, -⟩ := exists_isAffineOpen_mem_and_subset
      (U := (⊤ : P.Opens)) (x := q (i' u')) (by simp)
    obtain ⟨W, hW, hxW, hWle⟩ := exists_isAffineOpen_mem_and_subset
      (U := q ⁻¹ᵁ O) (x := i' u') hxO
    obtain ⟨t, ht, hsm⟩ := AlgebraicGeometry.exists_basicOpen_isStandardSmooth_appLE q hO hW
      hWle hxW
    exact ⟨⟨O, hO⟩, ⟨P'.basicOpen t, hW.basicOpen t⟩, (P'.basicOpen_le t).trans hWle, ht, hsm⟩
  choose O O' le hmem hsm using hchart
  -- The chart of `α` over each such pair.
  have key : ∀ u' : U', ∃ (W X : Scheme.{u}) (ι : W ⟶ pullback i.normalConeToBase h)
      (κ : X ⟶ i'.normalCone) (β : X ⟶ W), IsOpenImmersion ι ∧ IsPullback κ β α.left ι ∧
        Smooth β ∧ Surjective β ∧
        ∀ d : ↥(pullback i.normalConeToBase h),
          pullback.snd i.normalConeToBase h d = u' → d ∈ Set.range ι := by
    intro u'
    have le' : i' ⁻¹ᵁ (O' u').1 ≤ h ⁻¹ᵁ (i ⁻¹ᵁ (O u').1) :=
      le_trans (i'.preimage_mono (le u'))
        (le_of_eq (congrArg (fun f : U' ⟶ P => f ⁻¹ᵁ (O u').1) eq))
    have hV : IsAffineOpen (i ⁻¹ᵁ (O u').1) := (O u').2.preimage i
    have hV' : IsAffineOpen (i' ⁻¹ᵁ (O' u').1) := (O' u').2.preimage i'
    set I := i.ker.ideal (O u') with hI
    set J := i'.ker.ideal (O' u') with hJ
    set φ : Γ(P, (O u').1) →+* Γ(P', (O' u').1) :=
      (q.app (O u').1 ≫ P'.presheaf.map (homOfLE (le u')).op).hom with hφdef
    set ψ : Γ(U, i ⁻¹ᵁ (O u').1) →+* Γ(U', i' ⁻¹ᵁ (O' u').1) :=
      (h.appLE (i ⁻¹ᵁ (O u').1) (i' ⁻¹ᵁ (O' u').1) le').hom with hψdef
    have hψet : ψ.Etale := Etale.etale_appLE h hV hV' le'
    obtain ⟨hφ, hαc⟩ := hα (O u') (O' u') (le u')
    -- Identify the quotient rings with the rings of the closed subschemes.
    have hIker : I = RingHom.ker (i.app (O u').1).hom := Scheme.Hom.ker_apply i (O u')
    have hJker : J = RingHom.ker (i'.app (O' u').1).hom := Scheme.Hom.ker_apply i' (O' u')
    let ε : (Γ(P, (O u').1) ⧸ I) ≃+* Γ(U, i ⁻¹ᵁ (O u').1) :=
      (Ideal.quotEquivOfEq hIker).trans
        (RingHom.quotientKerEquivOfSurjective (i.app_surjective _ (O u').2))
    let ε' : (Γ(P', (O' u').1) ⧸ J) ≃+* Γ(U', i' ⁻¹ᵁ (O' u').1) :=
      (Ideal.quotEquivOfEq hJker).trans
        (RingHom.quotientKerEquivOfSurjective (i'.app_surjective _ (O' u').2))
    have hε : ∀ a, ε (Ideal.Quotient.mk I a) = i.app (O u').1 a := fun _ => rfl
    have hε' : ∀ b, ε' (Ideal.Quotient.mk J b) = i'.app (O' u').1 b := fun _ => rfl
    have hεs : ∀ a, ε.symm (i.app (O u').1 a) = Ideal.Quotient.mk I a := fun a => by
      rw [← hε, RingEquiv.symm_apply_apply]
    have hεs' : ∀ b, ε'.symm (i'.app (O' u').1 b) = Ideal.Quotient.mk J b := fun b => by
      rw [← hε', RingEquiv.symm_apply_apply]
    have hsq : ∀ a, ψ (i.app (O u').1 a) = i'.app (O' u').1 (φ a) := by
      intro a
      have e1 : i.app (O u').1 ≫ h.appLE (i ⁻¹ᵁ (O u').1) (i' ⁻¹ᵁ (O' u').1) le' =
          q.appLE (O u').1 (O' u').1 (le u') ≫ i'.app (O' u').1 := by
        rw [← Scheme.Hom.appLE_eq_app i', ← Scheme.Hom.appLE_eq_app i,
          Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
        simp only [eq]
      exact congrArg (fun f => f.hom a) e1
    have hquot : Ideal.quotientMap J φ hφ =
        (ε'.symm.toRingHom.comp ψ).comp ε.toRingHom := by
      apply Ideal.Quotient.ringHom_ext
      apply RingHom.ext
      intro a
      show Ideal.Quotient.mk J (φ a) = ε'.symm (ψ (ε (Ideal.Quotient.mk I a)))
      rw [hε, hsq, hεs']
    have het : (Ideal.quotientMap J φ hφ).Etale := by
      rw [hquot]
      exact RingHom.Etale.respectsIso.2 _ ε (RingHom.Etale.respectsIso.1 ψ ε'.symm hψet)
    have hφsm : φ.IsStandardSmooth := hsm u'
    obtain ⟨T, _, l, r, g, hpoT, hg₁, hg₂, hgsm, ρg, hρg⟩ :=
      exists_smooth_associatedGraded_tensorMap φ hφsm I J hφ het
    -- The affine charts of the two normal cones.
    let σ : Γ(U, i ⁻¹ᵁ (O u').1) →+* I.AssociatedGraded :=
      (algebraMap (Γ(P, (O u').1) ⧸ I) I.AssociatedGraded).comp ε.symm.toRingHom
    let σ' : Γ(U', i' ⁻¹ᵁ (O' u').1) →+* J.AssociatedGraded :=
      (algebraMap (Γ(P', (O' u').1) ⧸ J) J.AssociatedGraded).comp ε'.symm.toRingHom
    obtain ⟨κ, hκc, hκ⟩ := exists_normalCone_chart i (O u') hV σ (by
      apply RingHom.ext
      intro a
      show algebraMap (Γ(P, (O u').1) ⧸ I) I.AssociatedGraded (ε.symm (i.app (O u').1 a)) = _
      rw [hεs]
      exact Ideal.AssociatedGraded.algebraMap_quotient_mk a)
    obtain ⟨κ', hκ'c, hκ'⟩ := exists_normalCone_chart i' (O' u') hV' σ' (by
      apply RingHom.ext
      intro b
      show algebraMap (Γ(P', (O' u').1) ⧸ J) J.AssociatedGraded (ε'.symm (i'.app (O' u').1 b)) = _
      rw [hεs']
      exact Ideal.AssociatedGraded.algebraMap_quotient_mk b)
    -- The chart `W = Spec (gr_I A ⊗ B ⧸ J)` of the pullback of the cone.
    let ρ : Γ(U', i' ⁻¹ᵁ (O' u').1) →+* T := r.comp ε'.symm.toRingHom
    have hpo : IsPushout
        (CommRingCat.ofHom (R := Γ(U, i ⁻¹ᵁ (O u').1)) (S := I.AssociatedGraded) σ)
        (CommRingCat.ofHom ψ) (CommRingCat.ofHom (R := I.AssociatedGraded) (S := T) l)
        (CommRingCat.ofHom ρ) := by
      refine hpoT.of_iso ε.toCommRingCatIso (Iso.refl _) ε'.toCommRingCatIso (Iso.refl _)
        ?_ ?_ ?_ ?_
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        show algebraMap (Γ(P, (O u').1) ⧸ I) I.AssociatedGraded x =
          algebraMap (Γ(P, (O u').1) ⧸ I) I.AssociatedGraded (ε.symm (ε x))
        rw [RingEquiv.symm_apply_apply]
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        show ε' (Ideal.quotientMap J φ hφ x) = ψ (ε x)
        rw [hquot]
        show ε' (ε'.symm (ψ (ε x))) = ψ (ε x)
        rw [RingEquiv.apply_symm_apply]
      · rfl
      · apply CommRingCat.hom_ext
        apply RingHom.ext
        intro x
        show r x = r (ε'.symm (ε' x))
        rw [RingEquiv.symm_apply_apply]
    have hspec := isPullback_SpecMap_of_isPushout _ _ _ _ hpo
    have hfromψ : Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec = hV'.fromSpec ≫ h :=
      IsAffineOpen.SpecMap_appLE_fromSpec h hV hV' le'
    have hbig := hspec.paste_horiz hκ
    rw [hfromψ] at hbig
    have hw : (Spec.map (CommRingCat.ofHom l) ≫ κ) ≫ i.normalConeToBase =
        (Spec.map (CommRingCat.ofHom ρ) ≫ hV'.fromSpec) ≫ h := by
      rw [hbig.w, Category.assoc]
    let ι := pullback.lift (f := i.normalConeToBase) (g := h) _ _ hw
    have hι : IsPullback ι (Spec.map (CommRingCat.ofHom ρ))
        (pullback.snd i.normalConeToBase h) hV'.fromSpec := by
      refine IsPullback.of_right (h₁₂ := pullback.fst i.normalConeToBase h) (h₂₂ := h) ?_
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback i.normalConeToBase h)
      rw [pullback.lift_fst]
      exact hbig
    let β := Spec.map (CommRingCat.ofHom (R := T) (S := J.AssociatedGraded) g)
    have hβρ : β ≫ Spec.map (CommRingCat.ofHom ρ) = Spec.map (CommRingCat.ofHom σ') := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply RingHom.ext
      intro x
      exact hg₂ (ε'.symm x)
    have hβl : β ≫ Spec.map (CommRingCat.ofHom l) =
        Spec.map (CommRingCat.ofHom (R := I.AssociatedGraded) (S := J.AssociatedGraded)
          (Ideal.AssociatedGraded.map φ hφ)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply RingHom.ext
      intro x
      exact hg₁ x
    have hαsnd : α.left ≫ pullback.snd i.normalConeToBase h = i'.normalConeToBase := by
      simpa using Over.w α
    have hcomm : κ' ≫ α.left = β ≫ ι := by
      have hsnd : (κ' ≫ α.left) ≫ pullback.snd i.normalConeToBase h =
          (β ≫ ι) ≫ pullback.snd i.normalConeToBase h := by
        rw [Category.assoc, hαsnd, hκ'.w, Category.assoc, pullback.lift_snd, ← Category.assoc,
          hβρ]
      refine pullback.hom_ext ?_ hsnd
      apply (cancel_mono ((HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
        pullback.fst (GradedChart i).toBase i)).mp
      have h1 := (hαc _ κ' (𝟙 _) (hκ'c.trans (Category.id_comp _).symm)).trans
        (Category.id_comp _)
      have h2 : (β ≫ ι) ≫ pullback.fst i.normalConeToBase h =
          Spec.map (CommRingCat.ofHom (R := I.AssociatedGraded) (S := J.AssociatedGraded)
          (Ideal.AssociatedGraded.map φ hφ)) ≫ κ :=
        (Category.assoc _ _ _).trans ((congrArg (β ≫ ·) (pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ κ) hβl)))
      have h3 := (congrArg (· ≫ (HodgeAtoms.normalConeAmbientGluingIso i).hom.left ≫
        pullback.fst (GradedChart i).toBase i) h2).trans ((Category.assoc _ _ _).trans
          (congrArg (Spec.map (CommRingCat.ofHom (R := I.AssociatedGraded)
            (S := J.AssociatedGraded) (Ideal.AssociatedGraded.map φ hφ)) ≫ ·) hκc))
      exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (h1.trans h3.symm))
    have hpb : IsPullback κ' β α.left ι := by
      refine IsPullback.of_bot (v₂₁ := Spec.map (CommRingCat.ofHom ρ))
        (v₂₂ := pullback.snd i.normalConeToBase h) (h₃₁ := hV'.fromSpec) ?_ hcomm hι
      rw [hβρ, hαsnd]
      exact hκ'
    have hι' : IsOpenImmersion ι :=
      MorphismProperty.of_isPullback (P := @IsOpenImmersion) hι.flip inferInstance
    refine ⟨_, _, ι, κ', β, hι', hpb, ?_, ?_, ?_⟩
    · exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hgsm
    · have hsec : Spec.map (CommRingCat.ofHom ρg) ≫ β = 𝟙 _ := by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hρg, CommRingCat.ofHom_id, Spec.map_id]
      have : Surjective (Spec.map (CommRingCat.ofHom ρg) ≫ β) := by
        rw [hsec]
        infer_instance
      exact Surjective.of_comp (Spec.map (CommRingCat.ofHom ρg)) β
    · intro d hd
      have hmemd : pullback.snd i.normalConeToBase h d ∈ Set.range hV'.fromSpec := by
        rw [hV'.range_fromSpec, hd]
        exact hmem u'
      obtain ⟨y, hy⟩ := hmemd
      obtain ⟨w, hw, -⟩ := Scheme.exists_preimage_of_isPullback hι d y hy.symm
      exact ⟨w, hw⟩
  choose W X ι κ β hι hpb hsmβ hsurjβ hcov using key
  let 𝒰 : (pullback i.normalConeToBase h).OpenCover :=
    Scheme.Cover.mkOfCovers U' W ι
      (fun d => by
        obtain ⟨w, hw⟩ := hcov _ d rfl
        exact ⟨_, w, hw⟩) hι
  have hP : ∀ (Q : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget Q],
      (∀ u', Q (β u')) → Q α.left := by
    intro Q _ hQ
    refine IsZariskiLocalAtTarget.of_openCover (P := Q) 𝒰 (fun u' => ?_)
    show Q (pullback.snd α.left (ι u'))
    rw [← MorphismProperty.cancel_left_of_respectsIso Q (hpb u').isoPullback.hom,
      (hpb u').isoPullback_hom_snd]
    exact hQ u'
  have : IsZariskiLocalAtTarget (@Smooth : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth) (Q := RingHom.Smooth)
  exact ⟨hP @Smooth hsmβ, hP @Surjective hsurjβ⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
