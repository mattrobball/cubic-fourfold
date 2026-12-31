module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.affineFrameSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.transposeSections
import StacksFrontier.AlgebraicGeometry.SectionsColimit.PullbackComp
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open Scheme.Modules (pullback)
open Stacks.AlgebraicGeometry.SectionsColimit

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "μ[" A ", " y "]" =>
  ((tildeSelf (R := CommRingCat.of A)).inv ≫
    (tilde.functor (CommRingCat.of A)).map (y • 𝟙 (ModuleCat.of A A)) ≫ (tildeSelf (R := CommRingCat.of A)).hom :
      𝟙_ (Spec (CommRingCat.of A)).Modules ⟶ 𝟙_ (Spec (CommRingCat.of A)).Modules)

/-- An endomorphism of the unit commutes with every map to the unit. -/
theorem unitEnd_whisker_comp {𝒱 : Type*} [Category 𝒱] [MonoidalCategory 𝒱] (d : 𝟙_ 𝒱 ⟶ 𝟙_ 𝒱) {H : 𝒱}
    (e : 𝟙_ 𝒱 ⊗ H ⟶ 𝟙_ 𝒱) : d ▷ H ≫ e = e ≫ d := by
  obtain ⟨e', rfl⟩ : ∃ e' : H ⟶ 𝟙_ 𝒱, e = (λ_ H).hom ≫ e' := ⟨(λ_ H).inv ≫ e, by simp⟩
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal, rightUnitor_naturality]
  simp only [Category.assoc]

/-- The diagram chase for `pre_app_comp_unitNatIso_inv`. -/
theorem unitEval_chase {𝒱 : Type*} [Category 𝒱] [MonoidalCategory 𝒱] (d : 𝟙_ 𝒱 ⟶ 𝟙_ 𝒱) {H : 𝒱}
    (p : H ⟶ H) (e : 𝟙_ 𝒱 ⊗ H ⟶ 𝟙_ 𝒱) (h : 𝟙_ 𝒱 ◁ p ≫ e = d ▷ H ≫ e) :
    p ≫ (λ_ H).inv ≫ e = ((λ_ H).inv ≫ e) ≫ d := by
  rw [leftUnitor_inv_naturality_assoc, h, unitEnd_whisker_comp, Category.assoc]

/-- In a closed monoidal category, restricting along an endomorphism `d` of the unit is multiplying the
value by `d`. -/
theorem pre_app_comp_unitNatIso_inv {𝒱 : Type*} [Category 𝒱] [MonoidalCategory 𝒱] [Closed (𝟙_ 𝒱)]
    (d : 𝟙_ 𝒱 ⟶ 𝟙_ 𝒱) :
    (MonoidalClosed.pre d).app (𝟙_ 𝒱) ≫ MonoidalClosed.unitNatIso.inv.app (𝟙_ 𝒱) =
      MonoidalClosed.unitNatIso.inv.app (𝟙_ 𝒱) ≫ d := by
  rw [MonoidalClosed.unitNatIso_inv_app]
  exact unitEval_chase d _ _ (MonoidalClosed.id_tensor_pre_app_comp_ev d _)

/-- The diagram chase for `unitFactors_scale`. -/
theorem unitFactors_chase {𝒱 : Type*} [Category 𝒱] [MonoidalCategory 𝒱] {H : 𝒱}
    (e d : 𝟙_ 𝒱 ⟶ 𝟙_ 𝒱) (p : H ⟶ H) (ν : H ⟶ 𝟙_ 𝒱) (h : p ≫ ν = ν ≫ d) :
    (e ⊗ₘ p) ≫ (𝟙_ 𝒱 ◁ ν) ≫ (ρ_ (𝟙_ 𝒱)).hom = (𝟙_ 𝒱 ◁ ν) ≫ (ρ_ (𝟙_ 𝒱)).hom ≫ e ≫ d := by
  have h1 : 𝟙_ 𝒱 ◁ d ≫ (ρ_ (𝟙_ 𝒱)).hom = (ρ_ (𝟙_ 𝒱)).hom ≫ d := by
    rw [← unitors_equal, leftUnitor_naturality]
  rw [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc, h1,
    ← whisker_exchange_assoc, rightUnitor_naturality_assoc]

/-- Multiplying the two factors of `𝟙 ⊗ [𝟙, 𝟙]` by endomorphisms of the unit multiplies the unit by
their composite. -/
theorem unitFactors_scale {𝒱 : Type*} [Category 𝒱] [MonoidalCategory 𝒱] [Closed (𝟙_ 𝒱)]
    (e d : 𝟙_ 𝒱 ⟶ 𝟙_ 𝒱) :
    (e ⊗ₘ (MonoidalClosed.pre d).app (𝟙_ 𝒱)) ≫
        (𝟙_ 𝒱 ◁ MonoidalClosed.unitNatIso.inv.app (𝟙_ 𝒱)) ≫ (ρ_ (𝟙_ 𝒱)).hom =
      (𝟙_ 𝒱 ◁ MonoidalClosed.unitNatIso.inv.app (𝟙_ 𝒱)) ≫ (ρ_ (𝟙_ 𝒱)).hom ≫ e ≫ d :=
  unitFactors_chase e d _ _ (pre_app_comp_unitNatIso_inv d)

/-- Conjugating by an isomorphism respects composition. -/
theorem conj_comp_chase {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (F : 𝒜 ⥤ ℬ) {X : 𝒜} {U : ℬ}
    (e : F.obj X ≅ U) (p q : X ⟶ X) :
    (e.inv ≫ F.map p ≫ e.hom) ≫ (e.inv ≫ F.map q ≫ e.hom) = e.inv ≫ F.map (p ≫ q) ≫ e.hom := by
  simp

/-- The diagram chase for `unitScalar_comp_ulift`. -/
theorem conj_comp_ulift_chase {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (F : 𝒜 ⥤ ℬ) {X X' : 𝒜} {U : ℬ}
    (e : F.obj X ≅ U) (p : X ⟶ X) (v : X ⟶ X') (p' : X' ⟶ X') (h : p ≫ v = v ≫ p') :
    (e.inv ≫ F.map p ≫ e.hom) ≫ e.inv ≫ F.map v = (e.inv ≫ F.map v) ≫ F.map p' := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← F.map_comp, h, F.map_comp]

/-- Conjugating by an isomorphism respects sums. -/
theorem conj_sum_chase {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Preadditive 𝒜] [Preadditive ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] {X : 𝒜} {U : ℬ} (e : F.obj X ≅ U) {ι : Type*} (s : Finset ι) (p : ι → (X ⟶ X)) :
    e.inv ≫ F.map (∑ j ∈ s, p j) ≫ e.hom = ∑ j ∈ s, e.inv ≫ F.map (p j) ≫ e.hom := by
  rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- Multiplications compose. -/
theorem unitScalar_comp (A : Type u) [CommRing A] (y z : A) : μ[A, y] ≫ μ[A, z] = μ[A, (y * z)] := by
  have h : (y • 𝟙 (ModuleCat.of A A)) ≫ (z • 𝟙 (ModuleCat.of A A)) = (y * z) • 𝟙 (ModuleCat.of A A) := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul]
  rw [← h]
  exact conj_comp_chase (tilde.functor (CommRingCat.of A)) tildeSelf _ _

/-- Multiplication by a sum. -/
theorem unitScalar_sum (A : Type u) [CommRing A] {ι : Type*} (s : Finset ι) (y : ι → A) :
    μ[A, (∑ j ∈ s, y j)] = ∑ j ∈ s, μ[A, (y j)] := by
  have : (tilde.functor (CommRingCat.of A)).Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  rw [Finset.sum_smul]
  exact conj_sum_chase (tilde.functor (CommRingCat.of A)) (U := 𝟙_ (Spec (CommRingCat.of A)).Modules)
    tildeSelf s _

/-- The sheaf of the ring in the larger universe form: multiplication on the structure sheaf is
multiplication on the module. -/
theorem unitScalar_comp_ulift (B : Type u) [CommRing B] (b : B) :
    μ[B, b] ≫ (tildeSelf (R := CommRingCat.of B)).inv ≫ (tilde.functor (CommRingCat.of B)).map
        (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv =
      ((tildeSelf (R := CommRingCat.of B)).inv ≫ (tilde.functor (CommRingCat.of B)).map
        (ULift.moduleEquiv.toModuleIso : ModuleCat.of B (ULift.{u} B) ≅ ModuleCat.of B B).inv) ≫
        (tilde.functor (CommRingCat.of B)).map (b • 𝟙 (ModuleCat.of B (ULift.{u} B))) := by
  refine conj_comp_ulift_chase (tilde.functor (CommRingCat.of B)) tildeSelf _ _ _ ?_
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The frame `affineSelfFrame` of the pullback of the structure sheaf commutes with multiplication. -/
theorem affineSelfFrame_smul {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') (y : A) :
    (pullback (Spec.map (CommRingCat.ofHom φ))).map
        ((tilde.functor (CommRingCat.of A)).map (y • 𝟙 (ModuleCat.of A A))) ≫
        (affineSelfFrame (Spec.map (CommRingCat.ofHom φ))).hom =
      (affineSelfFrame (Spec.map (CommRingCat.ofHom φ))).hom ≫
        (tilde.functor (CommRingCat.of A')).map (φ y • 𝟙 (ModuleCat.of A' A')) := by
  refine pullback_tilde_hom_ext _ fun m => ?_
  have h1 := moduleSpecΓ_map_tilde_map_apply (A := CommRingCat.of A) (y • 𝟙 (ModuleCat.of A A)) m
  have h2 := affineSelfFrame_section φ (y * m)
  have h3 := affineSelfFrame_section φ m
  have h4 := moduleSpecΓ_map_tilde_map_apply (A := CommRingCat.of A') (φ y • 𝟙 (ModuleCat.of A' A')) (φ m)
  have h5 := moduleSpecΓ_map_pullback_map_unit_apply (Spec.map (CommRingCat.ofHom φ))
    ((tilde.functor (CommRingCat.of A)).map (y • 𝟙 (ModuleCat.of A A)))
    (((tilde.toTildeΓNatIso (R := CommRingCat.of A)).hom.app (ModuleCat.of A A)).hom m)
  have h6 : (y • 𝟙 (ModuleCat.of A A) : ModuleCat.of A A ⟶ ModuleCat.of A A).hom m = y * m := rfl
  have h7 : (φ y • 𝟙 (ModuleCat.of A' A') : ModuleCat.of A' A' ⟶ ModuleCat.of A' A').hom (φ m) =
    φ (y * m) := (map_mul φ y m).symm
  rw [h6] at h1
  rw [h7] at h4
  rw [h1] at h5
  exact (specSections_comp_two _ _ _ h5 h2).trans (specSections_comp_two _ _ _ h3 h4).symm

/-- The diagram chase for `unitScalar_pullback`. -/
theorem unitScalar_chase {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (F : 𝒜 ⥤ ℬ) {X U : 𝒜} {X' U' : ℬ}
    (e : X ≅ U) (e' : X' ≅ U') (n : F.obj U ≅ U') (y : X ⟶ X) (y' : X' ⟶ X')
    (h : F.map y ≫ (F.mapIso e ≪≫ n ≪≫ e'.symm).hom = (F.mapIso e ≪≫ n ≪≫ e'.symm).hom ≫ y') :
    F.map (e.inv ≫ y ≫ e.hom) ≫ n.hom = n.hom ≫ e'.inv ≫ y' ≫ e'.hom := by
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc] at h
  have h' := congrArg (fun z => F.map e.inv ≫ z ≫ e'.hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← F.map_comp_assoc] at h'
  simpa using h'

/-- Multiplication by a ring element pulls back to multiplication by its image. -/
theorem unitScalar_pullback {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A') (y : A) :
    (pullback (Spec.map (CommRingCat.ofHom φ))).map μ[A, y] ≫
        (Scheme.Modules.pullbackObjUnitIso (Spec.map (CommRingCat.ofHom φ))).hom =
      (Scheme.Modules.pullbackObjUnitIso (Spec.map (CommRingCat.ofHom φ))).hom ≫ μ[A', (φ y)] := by
  have h := affineSelfFrame_smul φ y
  rw [affineSelfFrame_eq] at h
  exact unitScalar_chase _ _ _ _ _ _ h

end HodgeAtoms
