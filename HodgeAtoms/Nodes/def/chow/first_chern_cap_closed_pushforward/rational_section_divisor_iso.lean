module

import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor

/-!
# Comparison of rational-section divisors along a scheme isomorphism

If `φ : W₁ ≅ W₂` is an isomorphism of integral locally Noetherian schemes and
`ψ : φ.hom^* M₂ ≅ M₁` identifies invertible modules on `W₂` and `W₁`, then the divisor of any
nonzero rational section of `M₂` equals the pushforward along `φ.hom` of the divisor of any
nonzero rational section of `M₁` plus a principal divisor on `W₁`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Order TopologicalSpace

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

/-- Along an isomorphism `φ : W₁ ≅ W₂` of integral locally Noetherian schemes with an isomorphism
`ψ : φ.hom^* M₂ ≅ M₁` of invertible modules, the divisor of any nonzero rational section `e₂` of
`M₂` equals the pushforward along `φ.hom` of the divisor of any nonzero rational section `e₁` of
`M₁` plus a principal divisor on `W₁`. -/
theorem exists_rationalSectionDivisor_eq_map_add_div_of_iso
    {W₁ W₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral W₁] [IsLocallyNoetherian W₁]
    [AlgebraicGeometry.IsIntegral W₂] [IsLocallyNoetherian W₂]
    (φ : W₁ ≅ W₂) (M₁ : W₁.Modules) [SheafOfModules.isInvertible W₁ M₁]
    (M₂ : W₂.Modules) [SheafOfModules.isInvertible W₂ M₂]
    (ψ : (Scheme.Modules.pullback φ.hom).obj M₂ ≅ M₁)
    {U₁ : W₁.Opens}
    (e₁ : _root_.SheafOfModules.free (R := W₁.ringCatSheaf.over U₁) PUnit ≅ M₁.over U₁)
    (hU₁ : Dense (U₁ : Set W₁))
    {U₂ : W₂.Opens}
    (e₂ : _root_.SheafOfModules.free (R := W₂.ringCatSheaf.over U₂) PUnit ≅ M₂.over U₂)
    (hU₂ : Dense (U₂ : Set W₂)) :
    ∃ f : W₁.functionFieldˣ,
      rationalSectionDivisor M₂ e₂ hU₂ =
        AlgebraicCycle.map φ.hom height height
          (rationalSectionDivisor M₁ e₁ hU₁ + AlgebraicCycle.div f) := by
  let M : W₁.Modules := (Scheme.Modules.pushforward φ.inv).obj M₂
  let η : M ≅ M₁ :=
    (Scheme.Modules.pushforwardCongr (show φ.inv = inv φ.hom by simp)).app M₂ ≪≫
      ((φ.hom.pullbackIsoPushforwardInv).app M₂).symm ≪≫ ψ
  have hφ_hom_inv (y : W₂) : φ.hom (φ.inv y) = y :=
    congr_fun (congr_arg (fun g : W₂ ⟶ W₂ ↦ (g : W₂ → W₂)) φ.inv_hom_id) y
  have hφ_inv_hom (x : W₁) : φ.inv (φ.hom x) = x :=
    congr_fun (congr_arg (fun g : W₁ ⟶ W₁ ↦ (g : W₁ → W₁)) φ.hom_inv_id) x
  have hpre_eq (A : W₁.Opens) : φ.hom ⁻¹ᵁ (φ.inv ⁻¹ᵁ A) = A := by
    ext x
    change φ.inv (φ.hom x) ∈ A ↔ x ∈ A
    rw [hφ_inv_hom]
  have happ_hom_inv (A : W₁.Opens) :
      φ.hom.appLE (φ.inv ⁻¹ᵁ A) A (hpre_eq A).ge ≫ φ.inv.app A = 𝟙 _ := by
    rw [Scheme.Hom.appLE, Category.assoc, φ.inv.naturality, ← Category.assoc,
      ← Scheme.Hom.comp_app]
    have hle : φ.inv ⁻¹ᵁ A ≤ (φ.inv ≫ φ.hom) ⁻¹ᵁ (φ.inv ⁻¹ᵁ A) := by
      rw [Scheme.Hom.comp_preimage]
      intro y hy
      change φ.inv (φ.hom (φ.inv y)) ∈ A
      rwa [hφ_hom_inv]
    have h : Scheme.Hom.appLE (φ.inv ≫ φ.hom) (φ.inv ⁻¹ᵁ A) (φ.inv ⁻¹ᵁ A) hle = 𝟙 _ := by
      revert hle
      rw [φ.inv_hom_id]
      intro hle
      rw [Scheme.Hom.appLE]
      simp only [Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (W₂.presheaf.map_id _)
    simpa [Scheme.Hom.appLE] using h
  -- Identify sections of `M₂` over `φ.inv ⁻¹ᵁ A` with sections of `M₁` over `A` via `η`.
  let Φ (A : W₁.Opens) (s : Γ(M₂, φ.inv ⁻¹ᵁ A)) : Γ(M₁, A) :=
    η.hom.val.app (op A) s
  let Φ_inv (A : W₁.Opens) (s : Γ(M₁, A)) : Γ(M₂, φ.inv ⁻¹ᵁ A) :=
    η.inv.val.app (op A) s
  have hΦ_inv_hom (A : W₁.Opens) (s : Γ(M₂, φ.inv ⁻¹ᵁ A)) : Φ_inv A (Φ A s) = s :=
    Iso.hom_inv_id_apply ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso η |>.app
      (op A)) s
  have hΦ_hom_inv (A : W₁.Opens) (s : Γ(M₁, A)) : Φ A (Φ_inv A s) = s :=
    Iso.inv_hom_id_apply ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).mapIso η |>.app
      (op A)) s
  have hΦ_smul (A : W₁.Opens) (r : Γ(W₂, φ.inv ⁻¹ᵁ A)) (s : Γ(M₂, φ.inv ⁻¹ᵁ A)) :
      Φ A (r • s) = (φ.hom.appLE (φ.inv ⁻¹ᵁ A) A (hpre_eq A).ge r) • Φ A s := by
    let r₁ : Γ(W₁, A) := φ.hom.appLE (φ.inv ⁻¹ᵁ A) A (hpre_eq A).ge r
    have hr : φ.inv.app A r₁ = r := ConcreteCategory.congr_hom (happ_hom_inv A) r
    have hsm := (η.hom.val.app (op A)).hom.map_smul (r₁ : W₁.ringCatSheaf.obj.obj (op A))
      (s : M.val.obj (op A))
    change Φ A ((φ.inv.app A r₁) • s) = r₁ • Φ A s at hsm
    rwa [hr] at hsm
  have hΦ_nat {B A : W₁.Opens} (j : B ⟶ A) (s : Γ(M₂, φ.inv ⁻¹ᵁ A)) :
      M₁.presheaf.map j.op (Φ A s) =
        Φ B (M₂.presheaf.map ((Opens.map φ.inv.base).map j).op s) :=
    (((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
      η.hom).naturality_apply j.op s).symm
  -- On any open `A` where both `M₁` and `M₂` are trivialized, the transported generator of `M₂`
  -- is a regular unit multiple of the generator of `M₁`.
  have hcomp_basis : ∀ {V₁ : W₁.Opens} {V₂ : W₂.Opens}
      (t₁ : _root_.SheafOfModules.free (R := W₁.ringCatSheaf.over V₁) PUnit ≅ M₁.over V₁)
      (t₂ : _root_.SheafOfModules.free (R := W₂.ringCatSheaf.over V₂) PUnit ≅ M₂.over V₂)
      {A : W₁.Opens} (hA₁ : A ≤ V₁) (hA₂ : φ.inv ⁻¹ᵁ A ≤ V₂),
      ∃ u : Γ(W₁, A)ˣ,
        Φ A (M₂.presheaf.map (homOfLE hA₂).op (trivializationGenerator M₂ t₂)) =
          (u : Γ(W₁, A)) • M₁.presheaf.map (homOfLE hA₁).op (trivializationGenerator M₁ t₁) := by
    intro V₁ V₂ t₁ t₂ A hA₁ hA₂
    obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M₁ t₁ (homOfLE hA₁)
      (Φ A (M₂.presheaf.map (homOfLE hA₂).op (trivializationGenerator M₂ t₂)))
    obtain ⟨s₂, hs₂, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M₂ t₂ (homOfLE hA₂)
      (Φ_inv A (M₁.presheaf.map (homOfLE hA₁).op (trivializationGenerator M₁ t₁)))
    obtain ⟨r₁, -, huniq⟩ := existsUnique_eq_smul_map_trivializationGenerator M₁ t₁ (homOfLE hA₁)
      (M₁.presheaf.map (homOfLE hA₁).op (trivializationGenerator M₁ t₁))
    have hsr : φ.hom.appLE (φ.inv ⁻¹ᵁ A) A (hpre_eq A).ge s₂ * r = 1 := by
      refine (huniq (φ.hom.appLE (φ.inv ⁻¹ᵁ A) A (hpre_eq A).ge s₂ * r) ?_).trans
        (huniq 1 (one_smul _ _).symm).symm
      beta_reduce
      rw [mul_smul, ← hr, ← hΦ_smul, ← hs₂, hΦ_hom_inv]
    exact ⟨Units.mkOfMulEqOne r (φ.hom.appLE (φ.inv ⁻¹ᵁ A) A (hpre_eq A).ge s₂)
      (by rw [mul_comm, hsr]), hr⟩
  -- Compare the two dense trivializations `e₁` and `e₂` on the nonempty overlap `O = U₁ ⊓ φ⁻¹ U₂`.
  have hU₁' : Dense ((φ.hom ⁻¹ᵁ U₂ : W₁.Opens) : Set W₁) := by
    rw [dense_iff_inter_open]
    intro V hV ⟨x, hxV⟩
    obtain ⟨y, hyV, hyU₂⟩ := hU₂.inter_open_nonempty (φ.inv ⁻¹' V)
      (hV.preimage φ.inv.continuous) ⟨φ.hom x, by simpa [hφ_inv_hom] using hxV⟩
    exact ⟨φ.inv y, hyV, by change φ.hom (φ.inv y) ∈ U₂; rwa [hφ_hom_inv]⟩
  let O : W₁.Opens := U₁ ⊓ (φ.hom ⁻¹ᵁ U₂)
  have hO_nonempty : Nonempty O := Opens.nonempty_coeSort.mpr
    (hU₁'.inter_open_nonempty U₁ U₁.isOpen hU₁.nonempty)
  have hO_le₁ : O ≤ U₁ := inf_le_left
  have hO_le₂ : φ.inv ⁻¹ᵁ O ≤ U₂ := fun y hy ↦ by
    have hy2 : φ.inv y ∈ φ.hom ⁻¹ᵁ U₂ := (inf_le_right : O ≤ φ.hom ⁻¹ᵁ U₂) hy
    simpa [hφ_hom_inv] using hy2
  obtain ⟨w₀, hw₀⟩ := hcomp_basis e₁ e₂ hO_le₁ hO_le₂
  have : Nonempty U₁ := hU₁.nonempty.to_subtype
  have : Nonempty U₂ := hU₂.nonempty.to_subtype
  -- The constant rational function `f` accounting for the discrepancy between `e₁` and `e₂`.
  let c₂ : W₁.functionFieldˣ :=
    Units.map (Scheme.Hom.functionFieldMap φ.hom).hom.toMonoidHom
      (trivializationGeneratorRationalUnit M₂ e₂ hU₂ e₂)
  let c₁ : W₁.functionFieldˣ := trivializationGeneratorRationalUnit M₁ e₁ hU₁ e₁
  let w₀_unit : W₁.functionFieldˣ :=
    Units.map (W₁.germToFunctionField O).hom.toMonoidHom w₀
  let f : W₁.functionFieldˣ := c₂⁻¹ * w₀_unit * c₁
  refine ⟨f, ?_⟩
  ext y
  have hy : y = φ.hom (φ.inv y) := (hφ_hom_inv y).symm
  rw [hy]
  generalize φ.inv y = x
  rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
    Function.locallyFinsuppWithin.coe_add, Pi.add_apply, AlgebraicCycle.div_apply]
  obtain ⟨V₂, t₂, hxV₂⟩ := exists_mem_trivialization M₂ (φ.hom x)
  obtain ⟨V₁, t₁, hxV₁⟩ := exists_mem_trivialization M₁ x
  have : Nonempty V₂ := ⟨⟨φ.hom x, hxV₂⟩⟩
  have : Nonempty V₁ := ⟨⟨x, hxV₁⟩⟩
  rw [rationalSectionDivisor_apply M₂ e₂ hU₂ t₂ hxV₂,
    rationalSectionDivisor_apply M₁ e₁ hU₁ t₁ hxV₁]
  -- Compare the local bases `t₁` and `t₂` on `T = V₁ ⊓ φ⁻¹ V₂` containing `x`.
  let T : W₁.Opens := V₁ ⊓ (φ.hom ⁻¹ᵁ V₂)
  have hxT : x ∈ T := ⟨hxV₁, hxV₂⟩
  have : Nonempty T := ⟨⟨x, hxT⟩⟩
  have hT_le₂ : φ.inv ⁻¹ᵁ T ≤ V₂ := fun z hz ↦ by
    have : φ.inv z ∈ φ.hom ⁻¹ᵁ V₂ := hz.2
    simpa [hφ_hom_inv] using this
  obtain ⟨v, hv⟩ := hcomp_basis t₁ t₂ (inf_le_left : T ≤ V₁) hT_le₂
  -- Work on the nonempty overlap `Q = T ⊓ O`, where all four trivializations are defined.
  let Q : W₁.Opens := T ⊓ O
  have hQ_ne : Nonempty Q := Opens.nonempty_coeSort.mpr
    ((hU₁.inter_of_isOpen_left hU₁' U₁.isOpen).inter_open_nonempty T T.isOpen ⟨x, hxT⟩)
  have : Nonempty (φ.inv ⁻¹ᵁ Q : W₂.Opens) := by
    obtain ⟨q, hq⟩ := hQ_ne
    exact ⟨⟨φ.hom q, by change φ.inv (φ.hom q) ∈ Q; rwa [hφ_inv_hom]⟩⟩
  have hQ_le_V₂ : φ.inv ⁻¹ᵁ Q ≤ V₂ := fun z hz ↦ hT_le₂ hz.1
  have hQ_le_U₂ : φ.inv ⁻¹ᵁ Q ≤ U₂ := fun z hz ↦ hO_le₂ hz.2
  -- Transition unit `u₂` between `t₂` and `e₂` on `φ.inv ⁻¹ᵁ Q`.
  obtain ⟨u₂, hu₂, -⟩ := existsUnique_map_trivializationGenerator_eq_smul M₂ t₂ e₂
    (homOfLE hQ_le_V₂) (homOfLE hQ_le_U₂)
  -- Read `hu₂` in `W₂.functionField`.
  have hrat₂ :
      (trivializationGeneratorRationalUnit M₂ e₂ hU₂ t₂ : W₂.functionField) =
        W₂.germToFunctionField (φ.inv ⁻¹ᵁ Q) (u₂ : Γ(W₂, φ.inv ⁻¹ᵁ Q)) *
          (trivializationGeneratorRationalUnit M₂ e₂ hU₂ e₂ : W₂.functionField) := by
    have h := congrArg (rationalFunction M₂ e₂ hU₂ (φ.inv ⁻¹ᵁ Q)) hu₂
    rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
      ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit] at h
    exact h
  -- Transport `hu₂` to `M₁` over `Q` via `Φ Q`, then read in `W₁.functionField`.
  have hΦ_hu₂ :
      (W₁.presheaf.map (homOfLE (inf_le_left : Q ≤ T)).op (v : Γ(W₁, T))) •
        M₁.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : Q ≤ V₁)).op
          (trivializationGenerator M₁ t₁) =
      (φ.hom.appLE (φ.inv ⁻¹ᵁ Q) Q (hpre_eq Q).ge (u₂ : Γ(W₂, φ.inv ⁻¹ᵁ Q)) *
        W₁.presheaf.map (homOfLE (inf_le_right : Q ≤ O)).op (w₀ : Γ(W₁, O))) •
        M₁.presheaf.map (homOfLE (inf_le_right.trans inf_le_left : Q ≤ U₁)).op
          (trivializationGenerator M₁ e₁) := by
    have h1 := congrArg (Φ Q) hu₂
    rw [hΦ_smul] at h1
    have hL : Φ Q (M₂.presheaf.map (homOfLE hQ_le_V₂).op (trivializationGenerator M₂ t₂)) =
        (W₁.presheaf.map (homOfLE (inf_le_left : Q ≤ T)).op (v : Γ(W₁, T))) •
          M₁.presheaf.map (homOfLE (inf_le_left.trans inf_le_left : Q ≤ V₁)).op
            (trivializationGenerator M₁ t₁) := by
      have hnat := hΦ_nat (homOfLE (inf_le_left : Q ≤ T))
        (M₂.presheaf.map (homOfLE hT_le₂).op (trivializationGenerator M₂ t₂))
      have hcomp : M₂.presheaf.map ((Opens.map φ.inv.base).map (homOfLE (inf_le_left : Q ≤ T))).op
          (M₂.presheaf.map (homOfLE hT_le₂).op (trivializationGenerator M₂ t₂)) =
          M₂.presheaf.map (homOfLE hQ_le_V₂).op (trivializationGenerator M₂ t₂) := by
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 2
      rw [← hcomp, ← hnat, hv, M₁.map_smul]
      congr 1
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2
    have hR : Φ Q (M₂.presheaf.map (homOfLE hQ_le_U₂).op (trivializationGenerator M₂ e₂)) =
        (W₁.presheaf.map (homOfLE (inf_le_right : Q ≤ O)).op (w₀ : Γ(W₁, O))) •
          M₁.presheaf.map (homOfLE (inf_le_right.trans inf_le_left : Q ≤ U₁)).op
            (trivializationGenerator M₁ e₁) := by
      have hnat := hΦ_nat (homOfLE (inf_le_right : Q ≤ O))
        (M₂.presheaf.map (homOfLE hO_le₂).op (trivializationGenerator M₂ e₂))
      have hcomp : M₂.presheaf.map ((Opens.map φ.inv.base).map (homOfLE (inf_le_right : Q ≤ O))).op
          (M₂.presheaf.map (homOfLE hO_le₂).op (trivializationGenerator M₂ e₂)) =
          M₂.presheaf.map (homOfLE hQ_le_U₂).op (trivializationGenerator M₂ e₂) := by
        simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        congr 2
      rw [← hcomp, ← hnat, hw₀, M₁.map_smul]
      congr 1
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2
    rw [hL, hR, smul_smul] at h1
    exact h1
  have hgerm_u₂ :
      W₁.germToFunctionField Q
          (φ.hom.appLE (φ.inv ⁻¹ᵁ Q) Q (hpre_eq Q).ge (u₂ : Γ(W₂, φ.inv ⁻¹ᵁ Q))) =
        (Scheme.Hom.functionFieldMap φ.hom)
          (W₂.germToFunctionField (φ.inv ⁻¹ᵁ Q) (u₂ : Γ(W₂, φ.inv ⁻¹ᵁ Q))) := by
    have hg := ConcreteCategory.congr_hom
      (Scheme.Hom.germToFunctionField_functionFieldMap φ.hom (φ.inv ⁻¹ᵁ Q))
      (u₂ : Γ(W₂, φ.inv ⁻¹ᵁ Q))
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hg
    rw [hg, Scheme.Hom.appLE, CommRingCat.comp_apply,
      W₁.presheaf.germ_res_apply (homOfLE (hpre_eq Q).ge) (genericPoint W₁)]
  have hrat₁ :
      W₁.germToFunctionField T (v : Γ(W₁, T)) *
          (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField) =
        (Scheme.Hom.functionFieldMap φ.hom)
            (W₂.germToFunctionField (φ.inv ⁻¹ᵁ Q) (u₂ : Γ(W₂, φ.inv ⁻¹ᵁ Q))) *
          W₁.germToFunctionField O (w₀ : Γ(W₁, O)) *
          (trivializationGeneratorRationalUnit M₁ e₁ hU₁ e₁ : W₁.functionField) := by
    have h := congrArg (rationalFunction M₁ e₁ hU₁ Q) hΦ_hu₂
    rw [rationalFunction_smul, rationalFunction_smul, rationalFunction_map, rationalFunction_map,
      ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit,
      map_mul, hgerm_u₂,
      W₁.presheaf.germ_res_apply (homOfLE (inf_le_left : Q ≤ T)) (genericPoint W₁),
      W₁.presheaf.germ_res_apply (homOfLE (inf_le_right : Q ≤ O)) (genericPoint W₁)] at h
    simpa [mul_assoc] using h
  -- Relate the two inverse rational units in `W₁.functionField`.
  let v_unit : W₁.functionFieldˣ :=
    Units.map (W₁.germToFunctionField T).hom.toMonoidHom v
  have hrel :
      (Scheme.Hom.functionFieldMap φ.hom)
          ((trivializationGeneratorRationalUnit M₂ e₂ hU₂ t₂)⁻¹ : W₂.functionFieldˣ) =
        (v_unit⁻¹ : W₁.functionFieldˣ) *
          ((trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁)⁻¹ : W₁.functionFieldˣ) *
          (f : W₁.functionField) := by
    have hrat₂' := congrArg (Scheme.Hom.functionFieldMap φ.hom) hrat₂
    rw [map_mul] at hrat₂'
    have hmul :
        (v_unit : W₁.functionField) *
            (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField) *
            (c₂ : W₁.functionField) =
          (Scheme.Hom.functionFieldMap φ.hom)
              (trivializationGeneratorRationalUnit M₂ e₂ hU₂ t₂ : W₂.functionField) *
            (w₀_unit : W₁.functionField) * (c₁ : W₁.functionField) := by
      change W₁.germToFunctionField T (v : Γ(W₁, T)) *
          (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField) *
          (Scheme.Hom.functionFieldMap φ.hom)
            (trivializationGeneratorRationalUnit M₂ e₂ hU₂ e₂ : W₂.functionField) =
        (Scheme.Hom.functionFieldMap φ.hom)
            (trivializationGeneratorRationalUnit M₂ e₂ hU₂ t₂ : W₂.functionField) *
          W₁.germToFunctionField O (w₀ : Γ(W₁, O)) *
          (trivializationGeneratorRationalUnit M₁ e₁ hU₁ e₁ : W₁.functionField)
      rw [hrat₁, hrat₂']
      ring
    have hne_t₁ :
        (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField) ≠ 0 :=
      Units.ne_zero _
    have hne_v : (v_unit : W₁.functionField) ≠ 0 := Units.ne_zero _
    have hne_c₂ : (c₂ : W₁.functionField) ≠ 0 := Units.ne_zero _
    rw [Units.val_inv_eq_inv_val, map_inv₀, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    simp only [f, Units.val_mul, Units.val_inv_eq_inv_val]
    have hmul' :
        (Scheme.Hom.functionFieldMap φ.hom)
            (trivializationGeneratorRationalUnit M₂ e₂ hU₂ t₂ : W₂.functionField) *
          ((v_unit : W₁.functionField)⁻¹ *
            (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField)⁻¹ *
            ((c₂ : W₁.functionField)⁻¹ * (w₀_unit : W₁.functionField) * (c₁ : W₁.functionField))) =
          1 := by
      calc
        _ = (Scheme.Hom.functionFieldMap φ.hom
              (trivializationGeneratorRationalUnit M₂ e₂ hU₂ t₂ : W₂.functionField) *
            (w₀_unit : W₁.functionField) * (c₁ : W₁.functionField)) *
            ((v_unit : W₁.functionField)⁻¹ *
              (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField)⁻¹ *
              (c₂ : W₁.functionField)⁻¹) := by ring
        _ = ((v_unit : W₁.functionField) *
              (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField) *
              (c₂ : W₁.functionField)) *
            ((v_unit : W₁.functionField)⁻¹ *
              (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField)⁻¹ *
              (c₂ : W₁.functionField)⁻¹) := by rw [hmul]
        _ = ((v_unit : W₁.functionField) * (v_unit : W₁.functionField)⁻¹) *
            ((trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField) *
              (trivializationGeneratorRationalUnit M₁ e₁ hU₁ t₁ : W₁.functionField)⁻¹) *
            ((c₂ : W₁.functionField) * (c₂ : W₁.functionField)⁻¹) := by ring
        _ = 1 := by
          rw [mul_inv_cancel₀ hne_v, mul_inv_cancel₀ hne_t₁, mul_inv_cancel₀ hne_c₂,
            one_mul, one_mul]
    exact (eq_inv_of_mul_eq_one_right hmul').symm
  rw [← Scheme.ord_functionFieldMap φ.hom _ x, hrel,
    Scheme.ord_mul (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) (Units.ne_zero _),
    Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _)]
  have hv0 : W₁.ord (v_unit⁻¹ : W₁.functionFieldˣ) x = 0 := by
    rw [Units.val_inv_eq_inv_val, Scheme.ord_inv]
    change -(W₁.ord (W₁.germToFunctionField T (v : Γ(W₁, T))) x) = 0
    rw [Scheme.ord_of_isUnit v.isUnit hxT, neg_zero]
  rw [hv0, zero_add]

end HodgeAtoms.Chow
