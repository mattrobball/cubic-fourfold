module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.hom_of_section.api
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory

open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section CommutativeTrivialTorsor

variable {S : Scheme.{u}} (Tgrp : Grp (Over S))
  [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Tgrp.X
omit [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
/-- For a commutative group object `Tgrp.X` over `S`, multiplication on `U ⟶ Tgrp.X` is commutative. -/
private lemma hom_mul_comm [IsCommMonObj Tgrp.X] {U : Over S} (g₁ g₂ : U ⟶ Tgrp.X) :
    g₁ * g₂ = g₂ * g₁ := by
  rw [Hom.mul_def, Hom.mul_def]
  conv_lhs => rw [← IsCommMonObj.mul_comm (X := Tgrp.X), ← Category.assoc]
  have hbraid : lift g₁ g₂ ≫ (β_ Tgrp.X Tgrp.X).hom = lift g₂ g₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp
  rw [hbraid]

omit [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
/-- Compatibility of `ModObj` point action with a `Mod`-morphism. -/
private lemma modHom_smul_comp' {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G E₁ E₂ : C} [GrpObj G] [ModObj G E₁] [ModObj G E₂]
    (φ : E₁ ⟶ E₂) [h : IsModHom G φ] {U : C} (g : U ⟶ G) (s : U ⟶ E₁) :
    (g • s) ≫ φ = g • (s ≫ φ) := by
  have hmod : γ[G, E₁] ≫ φ = (G ◁ φ) ≫ γ[G, E₂] := h.smul_hom
  change (lift g s ≫ γ[G, E₁]) ≫ φ = lift g (s ≫ φ) ≫ γ[G, E₂]
  rw [Category.assoc, hmod, lift_whiskerLeft_assoc]

omit [IsAffineHom Tgrp.X.hom] in
/-- Base projection of `(trivialTorsorFunctor Tgrp).obj U`. -/
private lemma ttfBaseEq' (U : Over S) : ((trivialTorsorFunctor Tgrp).obj U).base = U :=
  congrArg (fun F => F.obj U) (trivialTorsorFunctor_forget Tgrp)

omit [IsAffineHom Tgrp.X.hom] in
/-- Base morphism of `(trivialTorsorFunctor Tgrp).map f`. -/
private lemma ttfMapBase' {U' U : Over S} (f : U' ⟶ U) :
    ((trivialTorsorFunctor Tgrp).map f).base =
      eqToHom (ttfBaseEq' Tgrp U') ≫ f ≫ eqToHom (ttfBaseEq' Tgrp U).symm := by
  have h := Functor.congr_hom (trivialTorsorFunctor_forget Tgrp) f
  dsimp only [Functor.comp_map, Functor.id_map] at h
  change ((trivialTorsorFunctor Tgrp).map f).base = _
  rw [← Category.assoc]
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Every torsor morphism `ψ : triv(U') ⟶ triv(U)` over `f : U' ⟶ U` factors as a right
translation followed by `(trivialTorsorFunctor Tgrp).map f`. -/
private lemma exists_rightTranslation_comp_map {U' U : Over S} (f : U' ⟶ U)
    (ψ : (trivialTorsorFunctor Tgrp).obj U' ⟶ (trivialTorsorFunctor Tgrp).obj U)
    (hψ : ψ.base = eqToHom (ttfBaseEq' Tgrp U') ≫ f ≫ eqToHom (ttfBaseEq' Tgrp U).symm) :
    ∃ h : U' ⟶ Tgrp.X,
      ψ = trivialTorsorRightTranslation Tgrp h ≫ (trivialTorsorFunctor Tgrp).map f := by
  let _ : ModObj T ((trivialTorsorFunctor Tgrp).obj U).fiber.E :=
    ((trivialTorsorFunctor Tgrp).obj U).fiber.act
  let _ : ModObj T ((trivialTorsorFunctor Tgrp).obj U').fiber.E :=
    ((trivialTorsorFunctor Tgrp).obj U').fiber.act
  let _ : IsFppfGTorsor (G := T) ((trivialTorsorFunctor Tgrp).obj U).fiber.π :=
    ((trivialTorsorFunctor Tgrp).obj U).fiber.isTorsor
  let φ := (trivialTorsorFunctor Tgrp).map f
  let _ : IsModHom T ((torsorTotalSpace Tgrp).map φ).hom := ((torsorTotalSpace Tgrp).map φ).isModHom
  let sec' := (trivialTorsorPointedFamily Tgrp).sec U'
  let s₁ : ((trivialTorsorFunctor Tgrp).obj U').base ⟶
      ((torsorTotalSpace Tgrp).obj ((trivialTorsorFunctor Tgrp).obj U)).X :=
    sec' ≫ ((torsorTotalSpace Tgrp).map φ).hom
  let s₂ : ((trivialTorsorFunctor Tgrp).obj U').base ⟶
      ((torsorTotalSpace Tgrp).obj ((trivialTorsorFunctor Tgrp).obj U)).X :=
    sec' ≫ ((torsorTotalSpace Tgrp).map ψ).hom
  have hπ : s₂ ≫ ((trivialTorsorFunctor Tgrp).obj U).fiber.π =
      s₁ ≫ ((trivialTorsorFunctor Tgrp).obj U).fiber.π := by
    dsimp only [s₁, s₂, φ]
    rw [Category.assoc, torsorTotalSpace_map_π ψ, Category.assoc, torsorTotalSpace_map_π,
      hψ, ttfMapBase']
  let h₀ : ((trivialTorsorFunctor Tgrp).obj U').base ⟶ T :=
    torsorDiff (G := T) ((trivialTorsorFunctor Tgrp).obj U).fiber.π s₁ s₂ hπ
  have hh₀ : h₀ • s₁ = s₂ :=
    torsorDiff_smul (G := T) ((trivialTorsorFunctor Tgrp).obj U).fiber.π s₁ s₂ hπ
  let h : U' ⟶ T := eqToHom (ttfBaseEq' Tgrp U').symm ≫ h₀
  refine ⟨h, ?_⟩
  let f' : U' ⟶ ((trivialTorsorFunctor Tgrp).obj U).base := f ≫ eqToHom (ttfBaseEq' Tgrp U).symm
  let s_base : U' ⟶ ((torsorTotalSpace Tgrp).obj ((trivialTorsorFunctor Tgrp).obj U)).X :=
    eqToHom (ttfBaseEq' Tgrp U').symm ≫ s₂
  have hsπ : s_base ≫ ((trivialTorsorFunctor Tgrp).obj U).fiber.π = f' := by
    dsimp only [s_base, s₂, f']
    rw [Category.assoc, Category.assoc, torsorTotalSpace_map_π ψ, hψ,
      ← Category.assoc sec', (trivialTorsorPointedFamily Tgrp).sec_π U', Category.id_comp,
      ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  obtain ⟨α₀, -, huniq⟩ := trivialTorsorFunctor_existsUnique_hom Tgrp ((trivialTorsorFunctor Tgrp).obj U)
    f' s_base hsπ (ttfBaseEq' Tgrp U')
  have hψ_eq : ψ = α₀ := by
    apply huniq
    refine ⟨hψ, ?_⟩
    dsimp only [s_base, s₂]
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hRh_eq : trivialTorsorRightTranslation Tgrp h ≫ φ = α₀ := by
    apply huniq
    refine ⟨?_, ?_⟩
    · change (trivialTorsorRightTranslation Tgrp h).base ≫ φ.base = _
      rw [trivialTorsorRightTranslation_base, Category.id_comp, ttfMapBase']
    · rw [(torsorTotalSpace Tgrp).map_comp, Mod.comp_hom', ← Category.assoc,
        trivialTorsorRightTranslation_sec, modHom_smul_comp']
      dsimp only [h, s_base]
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
        ← Category.assoc (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
      exact hh₀
  exact hψ_eq.trans hRh_eq.symm

/-- For a commutative group scheme `Tgrp`, right translation commutes with any morphism between
trivial `Tgrp`-torsors over a base morphism `f : U' ⟶ U`. -/
theorem trivialTorsorRightTranslation_comm_of_comm [IsCommMonObj Tgrp.X]
    {U' U : Over S} (f : U' ⟶ U)
    (ψ : (trivialTorsorFunctor Tgrp).obj U' ⟶ (trivialTorsorFunctor Tgrp).obj U)
    (hψ : ψ.base = eqToHom (congrArg (fun F => F.obj U') (trivialTorsorFunctor_forget Tgrp)) ≫ f ≫
      eqToHom (congrArg (fun F => F.obj U) (trivialTorsorFunctor_forget Tgrp)).symm)
    (g : U ⟶ Tgrp.X) :
    trivialTorsorRightTranslation Tgrp (f ≫ g) ≫ ψ =
      ψ ≫ trivialTorsorRightTranslation Tgrp g := by
  obtain ⟨h, rfl⟩ := exists_rightTranslation_comp_map Tgrp f ψ hψ
  calc trivialTorsorRightTranslation Tgrp (f ≫ g) ≫
        (trivialTorsorRightTranslation Tgrp h ≫ (trivialTorsorFunctor Tgrp).map f)
      = (trivialTorsorRightTranslation Tgrp (f ≫ g) ≫ trivialTorsorRightTranslation Tgrp h) ≫
          (trivialTorsorFunctor Tgrp).map f := (Category.assoc _ _ _).symm
    _ = trivialTorsorRightTranslation Tgrp ((f ≫ g) * h) ≫ (trivialTorsorFunctor Tgrp).map f := by
          rw [trivialTorsorRightTranslation_mul]
    _ = trivialTorsorRightTranslation Tgrp (h * (f ≫ g)) ≫ (trivialTorsorFunctor Tgrp).map f := by
          rw [hom_mul_comm Tgrp (f ≫ g) h]
    _ = (trivialTorsorRightTranslation Tgrp h ≫ trivialTorsorRightTranslation Tgrp (f ≫ g)) ≫
          (trivialTorsorFunctor Tgrp).map f := by
          rw [trivialTorsorRightTranslation_mul]
    _ = trivialTorsorRightTranslation Tgrp h ≫
          (trivialTorsorRightTranslation Tgrp (f ≫ g) ≫ (trivialTorsorFunctor Tgrp).map f) :=
          Category.assoc _ _ _
    _ = (trivialTorsorRightTranslation Tgrp h ≫ (trivialTorsorFunctor Tgrp).map f) ≫
          trivialTorsorRightTranslation Tgrp g := by
          rw [trivialTorsorRightTranslation_naturality, Category.assoc]

end CommutativeTrivialTorsor

end HodgeAtoms.Stack
