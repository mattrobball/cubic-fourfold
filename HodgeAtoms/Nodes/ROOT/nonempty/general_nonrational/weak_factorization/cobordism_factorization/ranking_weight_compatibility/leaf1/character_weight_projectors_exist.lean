module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Opposite
open scoped MonObj TensorProduct

@[expose] public section

namespace HodgeAtoms

section
variable {R : Type} [CommRing R]

local notation "S" => Spec (CommRingCat.of R)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "C" => MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))

/-- Under the same setup and the single family ρ_U from normalized_affine_character_comodules,
given the exact family W from character_weight_subsheaves_exist, write
Eb b = (W b).toSheafOfModules and incl b = (W b).ι. There exists a family of native
morphisms P b : E ⟶ Eb b such that incl b ≫ P b = 𝟙 (Eb b) for every b, incl b ≫ P c = 0
whenever b ≠ c, and for every affine U and s : M_U, Scheme.Modules.Hom.app (incl b) U
(Scheme.Modules.Hom.app (P b) U s) equals TauCeti.Comodule.weightProj R
(TauCeti.SplitTorus.characterGroup (Fin 1)) M_U (Multiplicative.ofAdd (α := Fin 1 →₀ ℤ)
(Finsupp.single (0 : Fin 1) b)) s. These are projectors for the same W and the same ρ_U;
no new weight family is chosen.
-/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_projectors_exist"]
theorem character_weight_projectors_exist
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E)
    (haq : (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) =
      (Over.forget S).map (snd G (Over.mk p))) :
    let Y : Scheme := (G ⊗ Over.mk p).left
    let q : Y ⟶ X := (Over.forget S).map (snd G (Over.mk p))
    let π : Y ⟶ (G).left := (Over.forget S).map (fst G (Over.mk p))
    let hG : (G).left = Spec (CommRingCat.of C) :=
      TauCeti.DiagonalizableGroup.groupScheme_X_left R (TauCeti.SplitTorus.characterGroup (Fin 1))
    letI : X.Over S := ⟨p⟩
    letI : Y.Over S := ⟨(G ⊗ Over.mk p).hom⟩
    letI : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
      letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
      Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
    letI : ∀ U : X.Opens,
        Module R (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) := fun U =>
      letI : Module Γ(Y, q ⁻¹ᵁ U)
          (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))) :=
        (((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U))).isModule
      Module.compHom _ ((Y.baseRingToStructurePresheaf R).app (op (q ⁻¹ᵁ U))).hom
    let A := {U : X.Opens // IsAffineOpen U}
    let M := fun U : A => E.val.obj (op U.1)
    let N := fun U : A => ((Scheme.Modules.pullback q).obj E).val.obj (op (q ⁻¹ᵁ U.1))
    ∀ (ρ : (U : A) → TauCeti.Comodule R C (M U))
      (κ : (U : A) → (M U ⊗[R] C) ≃ₗ[R] N U),
      (∀ (U : A) (s : M U) (z : C),
        κ U (s ⊗ₜ[R] z) =
          (Y.presheaf.map (q ⁻¹ᵁ U.1).leTop.op
            (π.appTop (hG.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of C)).inv z))) •
              (q.pullbackSections E U.1 s)) →
      (∀ (U : A) (s : M U),
        κ U ((ρ U).coact s) =
          L.pullbackIso.hom.app (q ⁻¹ᵁ U.1)
            (((Scheme.Modules.pullbackCongr haq).inv.app E).app (q ⁻¹ᵁ U.1)
              (q.pullbackSections E U.1 s))) →
      (∀ (U V : A) (hVU : V.1 ≤ U.1),
        letI : TauCeti.Comodule R C (M U) := ρ U
        letI : TauCeti.Comodule R C (M V) := ρ V
        ∃ r : TauCeti.Comodule.Hom R C (M U) (M V),
          ∀ s : M U, r.toLinearMap s = (E.val.map (homOfLE hVU).op).hom s) →
      ∀ (W : ℤ → SheafOfModules.Submodule E),
        (∀ b : ℤ,
          let Eb := (W b).toSheafOfModules
          let incl : Eb ⟶ E := (W b).ι
          ∀ U : A,
            letI : TauCeti.Comodule R C (M U) := ρ U
            Set.range (Scheme.Modules.Hom.app incl U.1) =
              (TauCeti.DiagonalizableGroup.weightSpace (M U) (CoalgHom.id R C)
                (Multiplicative.ofAdd (α := Fin 1 →₀ ℤ)
                  (Finsupp.single (0 : Fin 1) b)) : Set (M U))) →
        let Eb := fun b : ℤ => (W b).toSheafOfModules
        let incl := fun b : ℤ => (W b).ι
        ∃ P : (b : ℤ) → (E ⟶ Eb b),
          (∀ b : ℤ, incl b ≫ P b = 𝟙 (Eb b)) ∧
          (∀ (b c : ℤ), b ≠ c → incl b ≫ P c = 0) ∧
          (∀ (b : ℤ) (U : A) (s : M U),
            letI : TauCeti.Comodule R C (M U) := ρ U
            Scheme.Modules.Hom.app (incl b) U.1 (Scheme.Modules.Hom.app (P b) U.1 s) =
              TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1)) (M U)
                (Multiplicative.ofAdd (α := Fin 1 →₀ ℤ)
                  (Finsupp.single (0 : Fin 1) b)) s) := by
  intro Y q π hG A M N ρ κ hκ hρ hres W hW Eb incl
  classical
  let : X.Over S := ⟨p⟩
  let : ∀ U : X.Opens, Module R (E.val.obj (op U)) := fun U =>
    letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  let χ (b : ℤ) : TauCeti.SplitTorus.characterGroup (Fin 1) :=
    Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)
  have χ_injective : Function.Injective χ := by
    intro b c h
    have h' := congrArg (fun g : Multiplicative (Fin 1 →₀ ℤ) =>
      Multiplicative.toAdd g (0 : Fin 1)) h
    change Finsupp.single (0 : Fin 1) b 0 = Finsupp.single (0 : Fin 1) c 0 at h'
    simpa using h'
  let proj (b : ℤ) (U : A) : M U →ₗ[R] M U :=
    letI : TauCeti.Comodule R C (M U) := ρ U
    TauCeti.Comodule.weightProj R _ (M U) (χ b)
  have restrict_proj (b : ℤ) (U V : A) (h : V.1 ≤ U.1) (s : M U) :
      E.val.map (homOfLE h).op (proj b U s) =
        proj b V (E.val.map (homOfLE h).op s) := by
    let : TauCeti.Comodule R C (M U) := ρ U
    let : TauCeti.Comodule R C (M V) := ρ V
    obtain ⟨r, hr⟩ := hres U V h
    change (E.val.map (homOfLE h).op).hom (proj b U s) =
      proj b V ((E.val.map (homOfLE h).op).hom s)
    rw [← hr, ← hr]
    exact r.map_weightProj (χ b) s
  have range_eq_weight (b : ℤ) (U : A) :
      letI : TauCeti.Comodule R C (M U) := ρ U
      Set.range (Scheme.Modules.Hom.app (incl b) U.1) =
        (TauCeti.Comodule.weightSpace R _ (M U) (χ b) : Set (M U)) := by
    let : TauCeti.Comodule R C (M U) := ρ U
    have hId : TauCeti.DiagonalizableGroup.weightSpace (M U) (CoalgHom.id R C) (χ b) =
        TauCeti.Comodule.weightSpace R _ (M U) (χ b) := by
      refine Submodule.ext fun (s : M U) => ?_
      simp only [TauCeti.DiagonalizableGroup.mem_weightSpace, TauCeti.Comodule.mem_weightSpace]
      rw [show (CoalgHom.id R C).toLinearMap = LinearMap.id from rfl,
        TensorProduct.map_id, LinearMap.id_apply]
    exact (hW b U).trans (congrArg SetLike.coe hId)
  have proj_range (b : ℤ) (U : A) (s : M U) :
      proj b U s ∈ Set.range (Scheme.Modules.Hom.app (incl b) U.1) := by
    let : TauCeti.Comodule R C (M U) := ρ U
    rw [range_eq_weight]
    exact TauCeti.Comodule.weightProj_mem_weightSpace (χ b) s
  -- Multiplication by a regular function is a comodule endomorphism. The
  -- comparison κ identifies its action on tensors with pullback multiplication.
  have smul_proj (b : ℤ) (U : A) (r : Γ(X, U.1)) (s : Γ(E, U.1)) :
      (proj b U (r • s) : Γ(E, U.1)) = r • (show Γ(E, U.1) from proj b U s) := by
    let : TauCeti.Comodule R C (M U) := ρ U
    let scale : M U →ₗ[R] M U :=
      { toFun := fun t => r • (show Γ(E, U.1) from t)
        map_add' := fun t v => smul_add r (show Γ(E, U.1) from t) v
        map_smul' := by
          intro a t
          change r • (((X.baseRingToStructurePresheaf R).app (op U.1) a) •
            (show Γ(E, U.1) from t)) =
              ((X.baseRingToStructurePresheaf R).app (op U.1) a) •
                (r • (show Γ(E, U.1) from t))
          exact smul_comm _ _ _ }
    let a : Γ(Y, q ⁻¹ᵁ U.1) := q.app U.1 r
    let Q := (Scheme.Modules.pullback q).obj E
    let scalePullback (w : N U) : N U := a • (show Γ(Q, q ⁻¹ᵁ U.1) from w)
    have tensor_scale (t : M U ⊗[R] C) :
        κ U (TensorProduct.map scale LinearMap.id t) = scalePullback (κ U t) := by
      induction t using TensorProduct.inductionOn with
      | tmul v z =>
        rw [TensorProduct.map_tmul, LinearMap.id_apply, hκ, hκ]
        change _ • q.pullbackSections E U.1 (r • (show Γ(E, U.1) from v)) = _
        rw [(q.pullbackSections E U.1).map_smulₛₗ]
        exact smul_comm _ _ _
      | add t v ht hv =>
        rw [map_add, map_add, map_add, ht, hv]
        exact (smul_add a (show Γ(Q, q ⁻¹ᵁ U.1) from κ U t) (κ U v)).symm
    let f : TauCeti.Comodule.Hom R C (M U) (M U) :=
      { toLinearMap := scale
        map_coact := by
          apply LinearMap.ext
          intro v
          change TensorProduct.map scale LinearMap.id ((ρ U).coact v) =
            (ρ U).coact (scale v)
          apply (κ U).injective
          rw [tensor_scale, hρ U v, hρ U (scale v)]
          change _ = L.pullbackIso.hom.app _ (((Scheme.Modules.pullbackCongr haq).inv.app E).app _
            (q.pullbackSections E U.1 (r • (show Γ(E, U.1) from v))))
          rw [(q.pullbackSections E U.1).map_smulₛₗ, Scheme.Modules.Hom.app_smul,
            Scheme.Modules.Hom.app_smul] }
    exact (f.map_weightProj (χ b) s).symm
  have incl_injective (b : ℤ) (U : X.Opens) :
      Function.Injective (Scheme.Modules.Hom.app (incl b) U) :=
    Subtype.val_injective
  let B : A → X.Opens := Subtype.val
  have hB : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    convert X.isBasis_affineOpens using 1
    change Set.range (Subtype.val : {U // U ∈ X.affineOpens} → X.Opens) = _
    exact Subtype.range_coe
  -- Extend the compatible affine maps as maps of abelian sheaves, then
  -- check linearity on the same basis.
  have exists_projector (b : ℤ) : ∃ P : E ⟶ Eb b,
      ∀ (U : A) (s : M U),
        Scheme.Modules.Hom.app (incl b) U.1 (Scheme.Modules.Hom.app P U.1 s) =
          proj b U s := by
    let F : X.Modules := Eb b
    let F' : TopCat.Sheaf Ab X := ⟨F.presheaf, F.isSheaf⟩
    let localProj (U : A) (s : M U) : Γ(F, U.1) :=
      ⟨proj b U s, by
        obtain ⟨t, ht⟩ := proj_range b U s
        change (t : (W b).obj (op U.1)).val = proj b U s at ht
        exact ht ▸ t.property⟩
    let α : (inducedFunctor B).op ⋙ E.presheaf ⟶ (inducedFunctor B).op ⋙ F'.1 :=
      { app := fun U => AddCommGrpCat.ofHom
          { toFun := localProj U.unop
            map_zero' := Subtype.ext (map_zero (proj b U.unop))
            map_add' := fun s t => Subtype.ext (map_add (proj b U.unop) s t) }
        naturality := by
          intro U V f
          ext s
          apply Subtype.ext
          have h : V.unop.1 ≤ U.unop.1 := leOfHom ((inducedFunctor B).map f.unop)
          exact (restrict_proj b U.unop V.unop h s).symm }
    let φ : E.presheaf ⟶ F.presheaf :=
      TopCat.Sheaf.restrictHomEquivHom E.presheaf F' hB α
    have φ_app (U : A) (s : M U) : φ.app (op U.1) s = localProj U s := by
      have h : φ.app (op U.1) = α.app (op U) :=
        TopCat.Sheaf.extend_hom_app E.presheaf F' hB α U
      exact ConcreteCategory.congr_hom h s
    have φ_smul (U : X.Opens) (r : Γ(X, U)) (s : Γ(E, U)) :
        φ.app (op U) (r • s) = r • (show Γ(F, U) from φ.app (op U) s) := by
      refine TopCat.Presheaf.IsSheaf.section_ext F.isSheaf ?_
      intro x hx
      obtain ⟨V, hV, hxV, hVU⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
      let V' : A := ⟨V, hV⟩
      refine ⟨V, hVU, hxV, ?_⟩
      rw [← φ.naturality_apply, E.map_smul, F.map_smul, ← φ.naturality_apply]
      let rV := X.presheaf.map (homOfLE hVU).op r
      let sV := E.presheaf.map (homOfLE hVU).op s
      change φ.app (op V'.1) (rV • sV) = rV • (show Γ(F, V'.1) from φ.app (op V'.1) sV)
      rw [φ_app V' (rV • sV), φ_app V' sV]
      exact Subtype.ext (smul_proj b V' rV sV)
    let P : E ⟶ Eb b := ⟨PresheafOfModules.homMk φ (fun U r s => φ_smul U.unop r s)⟩
    refine ⟨P, fun U s => ?_⟩
    change Scheme.Modules.Hom.app (incl b) U.1 (φ.app (op U.1) s) = proj b U s
    rw [φ_app]
    rfl
  choose P hP using exists_projector
  have hom_ext_affine {F H : X.Modules} (f g : F ⟶ H)
      (h : ∀ (U : A) (s : Γ(F, U.1)), f.app U.1 s = g.app U.1 s) : f = g := by
    apply (Scheme.Modules.toPresheaf X).map_injective
    apply TopCat.Sheaf.hom_ext F.presheaf ⟨H.presheaf, H.isSheaf⟩ hB
    intro U
    ext s
    exact h U s
  refine ⟨P, ?_, ?_, hP⟩
  · intro b
    apply hom_ext_affine
    intro U s
    change Scheme.Modules.Hom.app (P b) U.1
      (Scheme.Modules.Hom.app (incl b) U.1 s) = s
    apply incl_injective b U.1
    rw [hP b U (Scheme.Modules.Hom.app (incl b) U.1 s)]
    let : TauCeti.Comodule R C (M U) := ρ U
    let v : M U := Scheme.Modules.Hom.app (incl b) U.1 s
    have hv : v ∈ TauCeti.Comodule.weightSpace R _ (M U) (χ b) :=
      (range_eq_weight b U).le ⟨s, rfl⟩
    exact TauCeti.Comodule.weightProj_of_mem (V := M U) hv
  · intro b c hbc
    apply hom_ext_affine
    intro U s
    change Scheme.Modules.Hom.app (P c) U.1
      (Scheme.Modules.Hom.app (incl b) U.1 s) = 0
    apply incl_injective c U.1
    rw [hP c U (Scheme.Modules.Hom.app (incl b) U.1 s), map_zero]
    let : TauCeti.Comodule R C (M U) := ρ U
    let v : M U := Scheme.Modules.Hom.app (incl b) U.1 s
    have hv : v ∈ TauCeti.Comodule.weightSpace R _ (M U) (χ b) :=
      (range_eq_weight b U).le ⟨s, rfl⟩
    exact TauCeti.Comodule.weightProj_of_mem_of_ne (V := M U) (χ_injective.ne hbc.symm) hv

end

end HodgeAtoms
