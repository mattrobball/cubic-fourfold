module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

/-- Let `F`, `G` be `𝒪_Y`-modules with global sections `s`, `t` such that the maps
`𝒪_Y → F`, `1 ↦ s` and `𝒪_Y → G`, `1 ↦ t` are isomorphisms. Then the map
`𝒪_Y → F ⊗_{𝒪_Y} G`, `1 ↦ s ⊗ t` exists and is an isomorphism (the tensor product and the
section map `⊗` are those of `module_tensor`). Moreover `⊗` on global sections satisfies
`(a • s) ⊗ (b • t) = (a * b) • (s ⊗ t)` and is additive in each variable. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.tensor_generators"]
theorem «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.tensor_generators»
    (Y : Scheme.{u}) (F G : Y.Modules) (s : Γ(F, ⊤)) (t : Γ(G, ⊤))
    (hs : ∃ φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ F,
      φ.app ⊤ (1 : Γ(Y, ⊤)) = s ∧ IsIso φ)
    (ht : ∃ ψ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ G,
      ψ.app ⊤ (1 : Γ(Y, ⊤)) = t ∧ IsIso ψ) :
    let T := «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor» Y F G
    ((∃ χ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ T.1,
        χ.app ⊤ (1 : Γ(Y, ⊤)) = T.2 ⊤ s t) ∧
      ∀ χ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ T.1,
        χ.app ⊤ (1 : Γ(Y, ⊤)) = T.2 ⊤ s t → IsIso χ) ∧
    ∀ (a b : Γ(Y, ⊤)) (s₁ s₁' : Γ(F, ⊤)) (t₁ t₁' : Γ(G, ⊤)),
      T.2 ⊤ (a • s₁) (b • t₁) = (a * b) • T.2 ⊤ s₁ t₁ ∧
      T.2 ⊤ (s₁ + s₁') t₁ = T.2 ⊤ s₁ t₁ + T.2 ⊤ s₁' t₁ ∧
      T.2 ⊤ s₁ (t₁ + t₁') = T.2 ⊤ s₁ t₁ + T.2 ⊤ s₁ t₁' := by
  intro T₀
  let P : PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) :=
    (show PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from F.val) ⊗
      (show PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from G.val)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)
  -- Up to the defining equality of the tensor product, `T₀` is the sheafification of `P`
  -- with the unit of `adj` as section map.
  let T : Σ T : Y.Modules, ∀ U : Y.Opens, Γ(F, U) → Γ(G, U) → Γ(T, U) :=
    ⟨(PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P,
      fun U s t => (adj.unit.app P).app (Opposite.op U) (s ⊗ₜ[Γ(Y, U)] t)⟩
  have hT : T₀ = T := by
    have key : ∀ (S T' : Y.Modules) (h : S = T')
        (f : ∀ U : Y.Opens, Γ(F, U) → Γ(G, U) → Γ(S, U)),
        (⟨T', fun U s t => Scheme.Modules.Hom.app (eqToHom h) U (f U s t)⟩ :
          Σ T : Y.Modules, ∀ U : Y.Opens, Γ(F, U) → Γ(G, U) → Γ(T, U)) = ⟨S, f⟩ := by
      rintro S T' rfl f
      rfl
    apply key
  clear_value T₀
  subst hT
  -- A morphism out of `𝒪_Y` is determined by the image of `1` on global sections.
  have uniq : ∀ (M : Y.Modules)
      (χ χ' : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ M),
      χ.app ⊤ (1 : Γ(Y, ⊤)) = χ'.app ⊤ (1 : Γ(Y, ⊤)) → χ = χ' := by
    intro M χ χ' h
    apply (SheafOfModules.unitHomEquiv M).injective
    apply Subtype.ext
    funext U
    have h1 := ((SheafOfModules.unitHomEquiv M) χ).property (homOfLE le_top : U.unop ⟶ ⊤).op
    have h2 := ((SheafOfModules.unitHomEquiv M) χ').property (homOfLE le_top : U.unop ⟶ ⊤).op
    exact h1.symm.trans ((congrArg _ h).trans h2)
  refine ⟨?_, ?_⟩
  · obtain ⟨φ, rfl, hφ⟩ := hs
    obtain ⟨ψ, rfl, hψ⟩ := ht
    -- The map `1 ↦ s ⊗ t` is the sheafification of `𝒪 ≅ 𝒪 ⊗ 𝒪 ≅ F ⊗ G`, preceded by the
    -- inverse of the counit at the sheaf `𝒪`.
    let O' : PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) :=
      (SheafOfModules.unit Y.ringCatSheaf).val
    let φ' : 𝟙_ (PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat)) ⟶
        (show PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from F.val) :=
      (SheafOfModules.forget _).map φ
    let ψ' : O' ⟶
        (show PresheafOfModules.{u} (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from G.val) :=
      (SheafOfModules.forget _).map ψ
    have hφ' : IsIso (show SheafOfModules.unit _ ⟶ F from φ) := hφ
    have hψ' : IsIso (show SheafOfModules.unit _ ⟶ G from ψ) := hψ
    have : IsIso φ' :=
      Functor.map_isIso (SheafOfModules.forget _) (show SheafOfModules.unit _ ⟶ F from φ)
    have : IsIso ψ' :=
      Functor.map_isIso (SheafOfModules.forget _) (show SheafOfModules.unit _ ⟶ G from ψ)
    let g : O' ⟶ P := (λ_ O').inv ≫ (φ' ⊗ₘ ψ')
    have : IsIso (φ' ⊗ₘ ψ') := MonoidalCategory.tensor_isIso φ' ψ'
    have hg : IsIso g := IsIso.comp_isIso
    have hg' : IsIso (C := PresheafOfModules.{u} Y.ringCatSheaf.obj) g := hg
    have hsg : IsIso ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map g) :=
      Functor.map_isIso _ _
    let χ : SheafOfModules.unit Y.ringCatSheaf ⟶
        (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj P :=
      inv (adj.counit.app (SheafOfModules.unit Y.ringCatSheaf)) ≫
        (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).map g
    have hχ : IsIso χ := IsIso.comp_isIso' inferInstance hsg
    have key : (SheafOfModules.forget _ ⋙
        PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)).map χ = g ≫ adj.unit.app P := by
      have tri := adj.right_triangle_components (SheafOfModules.unit Y.ringCatSheaf)
      simp only [χ, Functor.map_comp, Functor.map_inv]
      rw [IsIso.inv_eq_of_inv_hom_id tri]
      exact (adj.unit.naturality g).symm
    let χY : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ T.1 := χ
    have hχY : IsIso χY := hχ
    have hχ1 :
        χY.app ⊤ (1 : Γ(Y, ⊤)) = T.2 ⊤ (φ.app ⊤ (1 : Γ(Y, ⊤))) (ψ.app ⊤ (1 : Γ(Y, ⊤))) :=
      congrArg (fun f => f.app (Opposite.op ⊤) (1 : Γ(Y, ⊤))) key
    refine ⟨⟨χY, hχ1⟩, fun χ' hχ' => ?_⟩
    rw [uniq _ χ' χY (hχ'.trans hχ1.symm)]
    exact hχY
  · intro a b s₁ s₁' t₁ t₁'
    let L := ((adj.unit.app P).app (Opposite.op ⊤)).hom
    have hL : ∀ (x : Γ(F, ⊤)) (y : Γ(G, ⊤)), T.2 ⊤ x y = L (x ⊗ₜ[Γ(Y, ⊤)] y) :=
      fun _ _ => rfl
    simp only [hL]
    refine ⟨?_, ?_, ?_⟩
    · have e : (a • s₁) ⊗ₜ[Γ(Y, ⊤)] (b • t₁) = (a * b) • (s₁ ⊗ₜ[Γ(Y, ⊤)] t₁) := by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm,
          TensorProduct.smul_tmul']
      exact (congrArg L e).trans (L.map_smul _ _)
    · exact (congrArg L (TensorProduct.add_tmul (R := Γ(Y, ⊤)) s₁ s₁' t₁)).trans (L.map_add _ _)
    · exact (congrArg L (TensorProduct.tmul_add (R := Γ(Y, ⊤)) s₁ t₁ t₁')).trans (L.map_add _ _)
