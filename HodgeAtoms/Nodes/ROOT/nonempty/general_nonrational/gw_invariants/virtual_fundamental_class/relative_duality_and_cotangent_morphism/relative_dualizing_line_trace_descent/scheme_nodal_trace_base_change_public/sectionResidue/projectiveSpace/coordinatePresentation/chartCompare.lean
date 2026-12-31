module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap
public import Mathlib.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.frameChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIsoOpenImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.quotientSnoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.coordinatePresentation.wedgeMod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.coordinatePresentation.standardChart

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "U[" X "]" => SheafOfModules.unit (X).ringCatSheaf
set_option quotPrecheck false in
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

/-- On an affine open contained in the `j`-th standard chart of projective `n`-space, two Koszul
maps for a section `σ` coming from two presentations in differential wedge frames of a basis `b`
and a shear `b'` of `b` along `b j` are equal. -/
theorem projectiveResidue_chartCompare
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b b' : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (j : ULift.{u} (Fin (n + 1))) (d : ULift.{u} (Fin (n + 1)) → R)
    (hd : d j = 0) (hb' : ∀ i, b' i = b i - d i • b j)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    {B : CommRingCat.{u}} (aB : Spec B ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion aB]
    (haB_le : aB ''ᵁ ⊤ ≤ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j)))
    (r₀ r₁ : Fin n → B)
    (k₀ : V[B, r₀] ⟶ Spec (CommRingCat.of R)) (sq₀ : IsPullback k₀ quot[B, r₀] σ aB)
    (k₁ : V[B, r₁] ⟶ Spec (CommRingCat.of R)) (sq₁ : IsPullback k₁ quot[B, r₁] σ aB)
    (t₀ t₁ : (pullback aB).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
      tilde (ModuleCat.of B B))
    (hreg₁ : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn r₁))
    (ht₀ : IsFrameOfSection aB t₀
      ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (aB ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) aB r₀)))
    (ht₁ : IsFrameOfSection aB t₁
      ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
        (op (aB ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) aB r₁)))
    (τ₀ τ₁ : L[aB].obj (R[σ].obj ((D[Spec (CommRingCat.of R), -1]).obj U[Spec (CommRingCat.of R)])) ⟶
      L[aB].obj ((D[Proj (homogeneousSubmodule R M), -1 - (n : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ)))))
    (hτ₀ : IsSchemeAffineKoszulMap σ U[Spec (CommRingCat.of R)]
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) r₀ aB k₀ sq₀
      (structureSheafFrame k₀) t₀ τ₀)
    (hτ₁ : IsSchemeAffineKoszulMap σ U[Spec (CommRingCat.of R)]
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) r₁ aB k₁ sq₁
      (structureSheafFrame k₁) t₁ τ₁) :
    τ₀ = τ₁ := by
  let H := homogeneousSubmodule R M
  let P := Proj H
  let T := Proj.twistingSheaf H (-(n + 1 : ℤ))
  let I₀ : Ideal B := Ideal.span (Set.range (dotProductEquiv B (Fin n) r₀))
  let I₁ : Ideal B := Ideal.span (Set.range (dotProductEquiv B (Fin n) r₁))
  -- Step 1: Both sequences generate the same ideal `I₀ = I₁`, and `k₀, k₁` agree heterogeneously.
  have hI : I₀ = I₁ := by
    let eV : V[B, r₀] ≅ V[B, r₁] := IsPullback.isoIsPullback _ _ sq₀ sq₁
    have hV_hom : eV.hom ≫ quot[B, r₁] = quot[B, r₀] :=
      IsPullback.isoIsPullback_hom_snd _ _ sq₀ sq₁
    have hV_inv : eV.inv ≫ quot[B, r₀] = quot[B, r₁] :=
      IsPullback.isoIsPullback_inv_snd _ _ sq₀ sq₁
    let φ₁ : CommRingCat.of (B ⧸ I₁) ⟶ CommRingCat.of (B ⧸ I₀) :=
      (Spec.fullyFaithful.preimage (X := op (CommRingCat.of (B ⧸ I₀)))
        (Y := op (CommRingCat.of (B ⧸ I₁))) eV.hom).unop
    let φ₂ : CommRingCat.of (B ⧸ I₀) ⟶ CommRingCat.of (B ⧸ I₁) :=
      (Spec.fullyFaithful.preimage (X := op (CommRingCat.of (B ⧸ I₁)))
        (Y := op (CommRingCat.of (B ⧸ I₀))) eV.inv).unop
    have hφ₁_map : Spec.map φ₁ = eV.hom := Spec.fullyFaithful.map_preimage eV.hom
    have hφ₂_map : Spec.map φ₂ = eV.inv := Spec.fullyFaithful.map_preimage eV.inv
    have hφ₁ : CommRingCat.ofHom (Ideal.Quotient.mk I₁) ≫ φ₁ =
        CommRingCat.ofHom (Ideal.Quotient.mk I₀) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ₁_map]
      exact hV_hom
    have hφ₂ : CommRingCat.ofHom (Ideal.Quotient.mk I₀) ≫ φ₂ =
        CommRingCat.ofHom (Ideal.Quotient.mk I₁) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hφ₂_map]
      exact hV_inv
    ext x
    constructor
    · intro hx
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      have hx' := ConcreteCategory.congr_hom hφ₂ x
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at hx'
      rw [← hx', hx, map_zero]
    · intro hx
      rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      have hx' := ConcreteCategory.congr_hom hφ₁ x
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
        CommRingCat.hom_ofHom] at hx'
      rw [← hx', hx, map_zero]
  have : Mono σ := (IsSplitMono.mk' ⟨projToSpec R M, hσ⟩).mono
  have hk_and_frame :
      ∀ (J₀ J₁ : Ideal B) (_ : J₀ = J₁)
        (k₀' : Spec (CommRingCat.of (B ⧸ J₀)) ⟶ Spec (CommRingCat.of R))
        (k₁' : Spec (CommRingCat.of (B ⧸ J₁)) ⟶ Spec (CommRingCat.of R)),
        k₀' ≫ σ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₀)) ≫ aB →
        k₁' ≫ σ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J₁)) ≫ aB →
        HEq k₀' k₁' ∧ HEq (structureSheafFrame k₀') (structureSheafFrame k₁') := by
    rintro J _ rfl k₀' k₁' h0 h1
    have hk : k₀' = k₁' := (cancel_mono σ).mp (h0.trans h1.symm)
    subst hk
    exact ⟨HEq.rfl, HEq.rfl⟩
  obtain ⟨hk_heq, hframe_heq⟩ := hk_and_frame I₀ I₁ hI k₀ k₁ sq₀.w sq₁.w
  -- Step 2: Express `r₁` as a matrix `c` times `r₀`, and define `G = toLin' cᵀ`.
  have hmem (m : Fin n) : r₁ m ∈ Ideal.span (Set.range r₀) := by
    rw [← span_range_dotProductEquiv_eq r₀]
    change r₁ m ∈ I₀
    rw [hI]
    change r₁ m ∈ Ideal.span (Set.range (dotProductEquiv B (Fin n) r₁))
    rw [span_range_dotProductEquiv_eq r₁]
    exact Ideal.subset_span ⟨m, rfl⟩
  choose cRows hcRows using fun m : Fin n => Ideal.mem_span_range_iff_exists_fun.mp (hmem m)
  let c : Matrix (Fin n) (Fin n) B := Matrix.of cRows
  have hc (m : Fin n) : r₁ m = ∑ l, c m l * r₀ l := (hcRows m).symm
  let G : (Fin n → B) →ₗ[B] (Fin n → B) := c.transpose.mulVecLin
  have hG : (dotProductEquiv B (Fin n) r₀) ∘ₗ G = dotProductEquiv B (Fin n) r₁ := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, dotProductEquiv_apply_apply, dotProduct, G,
      Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply]
    calc ∑ l, r₀ l * ∑ m, c m l * v m
        = ∑ l, ∑ m, r₀ l * (c m l * v m) := Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
      _ = ∑ m, ∑ l, r₀ l * (c m l * v m) := Finset.sum_comm
      _ = ∑ m, (∑ l, c m l * r₀ l) * v m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ m, r₁ m * v m := Finset.sum_congr rfl fun m _ => by rw [← hc m]
  have hdetG : LinearMap.det G = c.det := by
    rw [Matrix.det_mulVecLin, Matrix.det_transpose]
  -- Step 3: Read `t₀⁻¹ ≪≫ t₁` as multiplication by `y : B` and show `y * det G ≡ 1 mod I₁`.
  let ψ : ModuleCat.of B B ≅ ModuleCat.of B B :=
    (tilde.fullyFaithfulFunctor (R := B)).preimageIso (t₀.symm ≪≫ t₁)
  have hψ_map : (tilde.functor B).mapIso ψ = t₀.symm ≪≫ t₁ :=
    Iso.ext ((tilde.fullyFaithfulFunctor (R := B)).map_preimage (t₀.symm ≪≫ t₁).hom)
  have ht₁_eq : t₀ ≪≫ (tilde.functor B).mapIso ψ = t₁ := by
    rw [hψ_map]
    exact Iso.ext (t₀.hom_inv_id_assoc t₁.hom)
  let y : B := ψ.hom (1 : B)
  have hψ : ψ.hom = y • 𝟙 (ModuleCat.of B B) := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun u => ?_
    change ψ.hom u = y * u
    have hsm := ψ.hom.hom.map_smul u (1 : B)
    simp only [smul_eq_mul, mul_one] at hsm
    rw [hsm, mul_comm]
  obtain ⟨z, hz⟩ := affineChartWedge_linearComb_mod (projToSpec R M) aB r₀ r₁ c hc
  let eb := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
    (op (aB ''ᵁ ⊤))
  let eb' := (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
    (op (aB ''ᵁ ⊤))
  have heb_eq : eb = eb' :=
    projectiveSpaceDifferentialTwist_eq_on_basicOpen_of_shear n b b' j d hd hb' (aB ''ᵁ ⊤) haB_le
  have heb_smul (u : Γ(P, aB ''ᵁ ⊤))
      (x : ((SheafOfModules.exteriorPower P.sheaf n).obj (relativeDifferentialSheaf (projToSpec R M))).val.obj
        (op (aB ''ᵁ ⊤))) : eb (u • x) = u • eb x :=
    eb.hom.map_smul u x
  have hw : eb' (affineChartWedge (projToSpec R M) aB r₁) =
      affineChartSection aB c.det • eb (affineChartWedge (projToSpec R M) aB r₀) +
        ∑ l, affineChartSection aB (r₀ l) • eb (z l) := by
    calc eb' (affineChartWedge (projToSpec R M) aB r₁)
        = eb (affineChartWedge (projToSpec R M) aB r₁) :=
          ConcreteCategory.congr_hom heb_eq.symm (affineChartWedge (projToSpec R M) aB r₁)
      _ = eb (affineChartSection aB c.det • affineChartWedge (projToSpec R M) aB r₀ +
            ∑ l, affineChartSection aB (r₀ l) • z l) := congrArg eb hz
      _ = eb (affineChartSection aB c.det • affineChartWedge (projToSpec R M) aB r₀) +
            eb (∑ l, affineChartSection aB (r₀ l) • z l) := eb.hom.map_add _ _
      _ = affineChartSection aB c.det • eb (affineChartWedge (projToSpec R M) aB r₀) +
            ∑ l, affineChartSection aB (r₀ l) • eb (z l) := by
          rw [heb_smul, map_sum eb.hom]
          congr 1
          refine Finset.sum_congr rfl fun l _ => heb_smul _ _
  have hyc : Ideal.Quotient.mk I₀ (y * c.det) = 1 :=
    isFrameOfSection_det_unit_mod aB t₀ t₁ ψ (congrArg Iso.hom ht₁_eq.symm) r₀ c.det
      (eb (affineChartWedge (projToSpec R M) aB r₀))
      (eb' (affineChartWedge (projToSpec R M) aB r₁))
      (fun l => eb (z l)) hw ht₀ ht₁
  have hydet : Ideal.Quotient.mk I₁ (y * LinearMap.det G) = 1 := by
    rw [hdetG]
    have htr : ∀ (J₀ J₁ : Ideal B) (_ : J₀ = J₁),
        Ideal.Quotient.mk J₀ (y * c.det) = 1 → Ideal.Quotient.mk J₁ (y * c.det) = 1 := by
      rintro J _ rfl h; exact h
    exact htr I₀ I₁ hI hyc
  -- Step 4: Apply `IsSchemeAffineKoszulMap.frameChange` and conclude by uniqueness.
  let θ : ModuleCat.of (B ⧸ I₁) (ULift.{u} (B ⧸ I₁)) ≅
      ModuleCat.of (B ⧸ I₁) (ULift.{u} (B ⧸ I₁)) := Iso.refl _
  have hθ : θ.hom = Ideal.Quotient.mk I₁ (y * LinearMap.det G) • 𝟙 _ := by
    rw [hydet, one_smul]
    rfl
  have hτ₀' := IsSchemeAffineKoszulMap.frameChange σ U[Spec (CommRingCat.of R)] T r₀ r₁ hI G hG
    hreg₁ aB k₀ k₁ hk_heq sq₀ sq₁ (structureSheafFrame k₀) (structureSheafFrame k₁) hframe_heq
    t₀ y ψ hψ θ hθ τ₀ hτ₀
  have hθ_map : structureSheafFrame k₁ ≪≫
      (tilde.functor (CommRingCat.of (B ⧸ I₁))).mapIso θ = structureSheafFrame k₁ := by
    apply Iso.ext
    change (structureSheafFrame k₁).hom ≫ tilde.map (𝟙 _) = (structureSheafFrame k₁).hom
    rw [tilde.map_id, Category.comp_id]
  have hτ₀'' : IsSchemeAffineKoszulMap σ U[Spec (CommRingCat.of R)] T r₁ aB k₁ sq₁
      (structureSheafFrame k₁) t₁ τ₀ :=
    (congrArg₂ (fun α β => IsSchemeAffineKoszulMap σ U[Spec (CommRingCat.of R)] T r₁ aB k₁ sq₁
      α β τ₀) hθ_map ht₁_eq).mp hτ₀'
  exact (IsSchemeAffineKoszulMap.existsUnique σ U[Spec (CommRingCat.of R)] T r₁ aB k₁ sq₁
    (structureSheafFrame k₁) t₁ hreg₁
    (isSchemeAffineBaseChangeMap_isIso_of_isOpenImmersion σ U[Spec (CommRingCat.of R)] r₁ aB k₁
      sq₁ (structureSheafFrame k₁))).unique hτ₀'' hτ₁

end HodgeAtoms
