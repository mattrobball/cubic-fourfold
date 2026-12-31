module
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.fibre_criterion_algebra
public section
open TensorProduct Function
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace HodgeAtoms

/-- If the base change of a morphism along `m` is an isomorphism, so is its base change along
`l ≫ m`. -/
theorem isIso_snd_comp_of_isIso_snd {X Y Y' W : Scheme.{u}} (φ : X ⟶ Y) (m : Y' ⟶ Y) (l : W ⟶ Y')
    [IsIso (pullback.snd φ m)] : IsIso (pullback.snd φ (l ≫ m)) := by
  have h := IsPullback.of_right' (IsPullback.of_hasPullback φ (l ≫ m)) (IsPullback.of_hasPullback φ m)
  exact (MorphismProperty.isomorphisms Scheme).of_isPullback h
    ((MorphismProperty.isomorphisms.iff _).2 ‹_›)

/-- A morphism whose base changes to all geometric points of the base are isomorphisms is
injective on points. -/
theorem injective_of_isIso_geometric_fibres {X Y S : Scheme.{u}} (φ : X ⟶ Y) (g : Y ⟶ S)
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      IsIso (pullback.snd φ (pullback.fst g s))) : Function.Injective φ := by
  intro x₁ x₂ hx
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback x₁ x₂ hx
  let K := AlgebraicClosure ((pullback φ φ).residueField z)
  let a : Spec (.of K) ⟶ pullback φ φ :=
    Spec.map (CommRingCat.ofHom (algebraMap ((pullback φ φ).residueField z) K)) ≫
      (pullback φ φ).fromSpecResidueField z
  have ha (o : Spec (.of K)) : a o = z := by
    change ((pullback φ φ).fromSpecResidueField z) _ = z
    have : ((pullback φ φ).fromSpecResidueField z) (Spec.map (CommRingCat.ofHom
        (algebraMap ((pullback φ φ).residueField z) K)) o) ∈
        Set.range ((pullback φ φ).fromSpecResidueField z) := ⟨_, rfl⟩
    rwa [Scheme.range_fromSpecResidueField] at this
  let s : Spec (.of K) ⟶ S := a ≫ pullback.fst φ φ ≫ φ ≫ g
  let c : Spec (.of K) ⟶ pullback g s := pullback.lift (a ≫ pullback.fst φ φ ≫ φ) (𝟙 _)
    (by simp [s])
  have := h K s
  have hc : c ≫ pullback.fst g s = a ≫ pullback.fst φ φ ≫ φ := pullback.lift_fst _ _ _
  have := isIso_snd_comp_of_isIso_snd φ (pullback.fst g s) c
  have e (b : Spec (.of K) ⟶ X) (hb : b ≫ φ = c ≫ pullback.fst g s) :
      b = inv (pullback.snd φ (c ≫ pullback.fst g s)) ≫ pullback.fst φ (c ≫ pullback.fst g s) := by
    have hl : pullback.lift b (𝟙 _) (by rw [hb, Category.id_comp]) =
        inv (pullback.snd φ (c ≫ pullback.fst g s)) := by
      rw [← cancel_mono (pullback.snd φ (c ≫ pullback.fst g s)), IsIso.inv_hom_id]
      exact pullback.lift_snd _ _ _
    rw [← hl]; exact (pullback.lift_fst _ _ _).symm
  have e12 : a ≫ pullback.fst φ φ = a ≫ pullback.snd φ φ :=
    (e _ (by rw [hc, Category.assoc])).trans (e _ (by
      rw [hc, Category.assoc, pullback.condition])).symm
  have o : Spec (.of K) := (⊥ : PrimeSpectrum K)
  have := congrArg (fun f : Spec (.of K) ⟶ X => f o) e12
  simp only [Scheme.Hom.comp_apply, ha] at this
  rw [hz₁, hz₂] at this
  exact this

/-- The affine case of the fibre criterion. -/
theorem bijective_of_isIso_geometric_fibres {A B D : Type u} [CommRing A] [CommRing B]
    [CommRing D] [Algebra A B] [Algebra A D] [Algebra B D] [IsScalarTower A B D]
    [Module.Finite B D] [Module.Flat A D] [Algebra.FiniteType A B] [Algebra.FinitePresentation A D]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra A K],
      IsIso (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap B D)))
        (Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[A] K)))))) :
    Function.Bijective (algebraMap B D) := by
  refine bijective_algebraMap_of_bijective_fibres (A := A) fun p _ => ?_
  let K := AlgebraicClosure p.ResidueField
  let f : B →ₗ[A] D := (IsScalarTower.toAlgHom A B D).toLinearMap
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct B D (B ⊗[A] K))
  have hiso : IsIso (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (B ⊗[A] K) →ₐ[B] D ⊗[B] (B ⊗[A] K)).toRingHom)) := by
    have := h K
    have e : Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (B ⊗[A] K) →ₐ[B] D ⊗[B] (B ⊗[A] K)).toRingHom) =
        sq.isoPullback.hom ≫ pullback.snd _ _ := sq.isoPullback_hom_snd.symm
    rw [e]
    infer_instance
  have hb : Function.Bijective
      (Algebra.TensorProduct.includeRight : (B ⊗[A] K) →ₐ[B] D ⊗[B] (B ⊗[A] K)) := by
    have : IsIso (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (B ⊗[A] K) →ₐ[B] D ⊗[B] (B ⊗[A] K)).toRingHom) := by
      have h1 : IsIso (Scheme.Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (B ⊗[A] K) →ₐ[B] D ⊗[B] (B ⊗[A] K)).toRingHom).op) := hiso
      have := isIso_of_reflects_iso (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        (B ⊗[A] K) →ₐ[B] D ⊗[B] (B ⊗[A] K)).toRingHom).op Scheme.Spec
      exact isIso_of_op _
    exact ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : (B ⊗[A] K) →ₐ[B] D ⊗[B] (B ⊗[A] K)).toRingHom)
  have hr : Function.Bijective (f.rTensor K) := by
    have e : ⇑(f.rTensor K) = (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B D K) ∘
        (Algebra.TensorProduct.includeRight : (B ⊗[A] K) →ₐ[B] D ⊗[B] (B ⊗[A] K)) := by
      funext x
      induction x using TensorProduct.inductionOn with
      | tmul b k =>
        change (algebraMap B D b) ⊗ₜ[A] k = (b • (1 : D)) ⊗ₜ[A] k
        rw [Algebra.smul_def, mul_one]
      | add x y hx hy => simp only [map_add, Function.comp_apply] at hx hy ⊢; rw [hx, hy]
    rw [e]
    exact (LinearEquiv.bijective _).comp hb
  have hl : ⇑(f.lTensor K) = (TensorProduct.comm A D K) ∘ (f.rTensor K) ∘
      (TensorProduct.comm A K B) := by
    funext x
    exact (LinearMap.comm_comp_rTensor_comp_comm_eq (Q := K) f).symm ▸ rfl
  change Function.Bijective (f.lTensor K)
  rw [hl]
  exact (LinearEquiv.bijective _).comp (hr.comp (LinearEquiv.bijective _))

/-- **Fibre criterion for isomorphisms.** Let `X` be proper, flat and locally of finite
presentation over `S`, and let `Y` be separated and locally of finite type over `S`. A morphism
`X ⟶ Y` over `S` that is an isomorphism on all geometric fibres over `S` is an isomorphism. -/
theorem isIso_of_isIso_geometric_fibres {X Y S : Scheme.{u}} (φ : X ⟶ Y) (g : Y ⟶ S)
    [IsProper (φ ≫ g)] [Flat (φ ≫ g)] [LocallyOfFinitePresentation (φ ≫ g)]
    [IsSeparated g] [LocallyOfFiniteType g]
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      IsIso (pullback.snd φ (pullback.fst g s))) : IsIso φ := by
  have : IsProper φ := IsProper.of_comp φ g
  have : LocallyQuasiFinite φ := .of_injective (injective_of_isIso_geometric_fibres φ g h)
  have : IsFinite φ := IsFinite.of_isProper_of_locallyQuasiFinite φ
  let ι := {U : Y.affineOpens × S.affineOpens // U.1.1 ≤ g ⁻¹ᵁ U.2.1}
  have hι : (⨆ i : ι, i.1.1.1) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (x := g y) (U := ⊤) trivial
    obtain ⟨U, hU, hyU, hUV⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := y)
      (U := g ⁻¹ᵁ V) hyV
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨(⟨U, hU⟩, ⟨V, hV⟩), hUV⟩, hyU⟩
  refine (MorphismProperty.isomorphisms.iff _).1 (IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := MorphismProperty.isomorphisms Scheme) (fun i : ι => i.1.1.1) hι ?_)
  rintro ⟨⟨⟨U, hU'⟩, ⟨V, hV'⟩⟩, hUV⟩
  have hU : IsAffineOpen U := hU'
  have hV : IsAffineOpen V := hV'
  refine (MorphismProperty.isomorphisms.iff _).2 ((isIso_morphismRestrict_iff_isIso_app φ hU).2 ?_)
  have hD : IsAffineOpen (φ ⁻¹ᵁ U) := hU.preimage φ
  let _ : Algebra Γ(S, V) Γ(Y, U) := (g.appLE V U hUV).hom.toAlgebra
  let _ : Algebra Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := (φ.app U).hom.toAlgebra
  let _ : Algebra Γ(S, V) Γ(X, φ ⁻¹ᵁ U) :=
    ((φ ≫ g).appLE V (φ ⁻¹ᵁ U) (fun x hx => hUV hx)).hom.toAlgebra
  have : IsScalarTower Γ(S, V) Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := .of_algebraMap_eq' (by
    change _ = (φ.app U).hom.comp (g.appLE V U hUV).hom
    rw [← CommRingCat.hom_comp, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    rfl)
  have : Module.Finite Γ(Y, U) Γ(X, φ ⁻¹ᵁ U) := φ.finite_app U hU
  have : Module.Flat Γ(S, V) Γ(X, φ ⁻¹ᵁ U) := (φ ≫ g).flat_appLE hV hD _
  have : Algebra.FiniteType Γ(S, V) Γ(Y, U) := g.finiteType_appLE hV hU _
  have : Algebra.FinitePresentation Γ(S, V) Γ(X, φ ⁻¹ᵁ U) :=
    (φ ≫ g).finitePresentation_appLE hV hD _
  rw [ConcreteCategory.isIso_iff_bijective]
  refine bijective_of_isIso_geometric_fibres (A := Γ(S, V)) (B := Γ(Y, U))
    (D := Γ(X, φ ⁻¹ᵁ U)) fun K _ _ _ => ?_
  let s : Spec (.of K) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) K)) ≫ hV.fromSpec
  let c : Spec (.of (Γ(Y, U) ⊗[Γ(S, V)] K)) ⟶ Spec Γ(Y, U) :=
    Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) (Γ(Y, U) ⊗[Γ(S, V)] K)))
  have hcg : (c ≫ hU.fromSpec) ≫ g = Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : K →ₐ[Γ(S, V)] Γ(Y, U) ⊗[Γ(S, V)] K).toRingHom) ≫ s := by
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec g hV hU hUV, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext a
    exact ((Algebra.TensorProduct.includeRight :
      K →ₐ[Γ(S, V)] Γ(Y, U) ⊗[Γ(S, V)] K).commutes a).symm
  let l := pullback.lift (c ≫ hU.fromSpec) _ hcg
  have hl : l ≫ pullback.fst g s = c ≫ hU.fromSpec := pullback.lift_fst _ _ _
  have := h K s
  have h1 : IsIso (pullback.snd φ (c ≫ hU.fromSpec)) := by
    rw [← hl]; exact isIso_snd_comp_of_isIso_snd φ (pullback.fst g s) l
  have sq : IsPullback hD.fromSpec (Spec.map (φ.app U)) φ hU.fromSpec := by
    refine (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
    · have := IsAffineOpen.SpecMap_appLE_fromSpec φ hU hD le_rfl
      rw [← Scheme.Hom.app_eq_appLE] at this
      exact this.symm
    · rw [hU.opensRange_fromSpec, hD.opensRange_fromSpec]
  have sq' := (IsPullback.of_hasPullback (Spec.map (φ.app U)) c).paste_horiz sq
  have e : pullback.snd (Spec.map (φ.app U)) c =
      sq'.isoPullback.hom ≫ pullback.snd φ (c ≫ hU.fromSpec) := sq'.isoPullback_hom_snd.symm
  change IsIso (pullback.snd (Spec.map (φ.app U)) c)
  rw [e]
  infer_instance
end HodgeAtoms
