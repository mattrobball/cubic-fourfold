module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.invariant_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.tightly_toroidal_complete_bridge.toric_restrict_range
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)

/-- A toric morphism which is an isomorphism on tori, restricted over an invariant open of the
target containing the torus, is again a toric morphism of toric varieties. -/
theorem exists_toric_morphism_over_invariant_open (Xp Xq : ToricVariety) (τ : Xp.X ⟶ Xq.X)
    (gg : TauCeti.SplitTorus.groupScheme ℂ (Fin Xp.rank) ⟶
      TauCeti.SplitTorus.groupScheme ℂ (Fin Xq.rank)) [IsIso gg]
    (hsq : Xp.embedding ≫ τ = (Grp.forget (Over 𝐒)).map gg ≫ Xq.embedding)
    (hact : ((Grp.forget (Over 𝐒)).map gg ⊗ₘ τ) ≫ Xq.action.smul = Xp.action.smul ≫ τ)
    {Y2 : Scheme} (j : Y2 ⟶ Xq.X.left) [IsOpenImmersion j]
    (hTq : Set.range Xq.embedding.left ⊆ Set.range j)
    (a0 : (TauCeti.SplitTorus.groupScheme ℂ (Fin Xq.rank)).X ⊗ Over.mk (j ≫ Xq.X.hom) ⟶
      Over.mk (j ≫ Xq.X.hom))
    (ha0 : a0 ≫ (Over.homMk j rfl : Over.mk (j ≫ Xq.X.hom) ⟶ Xq.X) =
      ((TauCeti.SplitTorus.groupScheme ℂ (Fin Xq.rank)).X ◁
        (Over.homMk j rfl : Over.mk (j ≫ Xq.X.hom) ⟶ Xq.X)) ≫ Xq.action.smul) :
    ∃ (Z0 Z1 : ToricVariety) (i0 : Z0.X.left ≅ Y2)
      (i1 : Z1.X.left ≅ (τ.left ⁻¹ᵁ j.opensRange).toScheme) (t : Z1.X ⟶ Z0.X)
      (b : TauCeti.SplitTorus.groupScheme ℂ (Fin Z1.rank) ≅
        TauCeti.SplitTorus.groupScheme ℂ (Fin Z0.rank)),
      Z0.X.hom = i0.hom ≫ j ≫ Xq.X.hom ∧
      Z1.X.hom = i1.hom ≫ (τ.left ⁻¹ᵁ j.opensRange).ι ≫ Xp.X.hom ∧
      t.left ≫ i0.hom ≫ j = i1.hom ≫ (τ.left ⁻¹ᵁ j.opensRange).ι ≫ τ.left ∧
      Z1.embedding ≫ t = (Grp.forget (Over 𝐒)).map b.hom ≫ Z0.embedding ∧
      (∀ z : Z0.X.left, z ∈ Set.range Z0.embedding.left ↔
        j (i0.hom z) ∈ Set.range Xq.embedding.left) ∧
      (∀ x : Xp.X.left, x ∈ Set.range Xp.embedding.left ↔
        τ.left x ∈ Set.range Xq.embedding.left) := by
  classical
  have := Xq.integral
  have := Xq.separated
  have := Xq.locallyOfFiniteType
  have := Xq.quasiCompact
  have : IsOpenImmersion Xq.embedding.left := Xq.embedding_isOpenImmersion
  have := Xp.integral
  have := Xp.separated
  have := Xp.locallyOfFiniteType
  have := Xp.quasiCompact
  have : IsOpenImmersion Xp.embedding.left := Xp.embedding_isOpenImmersion
  have hnoeth : ∀ (Z : ToricVariety), IsNoetherian Z.X.left := by
    intro Z
    have := Z.locallyOfFiniteType
    have := Z.quasiCompact
    have : IsLocallyNoetherian Z.X.left := LocallyOfFiniteType.isLocallyNoetherian Z.X.hom
    have : CompactSpace Z.X.left := QuasiCompact.compactSpace_of_compactSpace Z.X.hom
    exact ⟨⟩
  have := hnoeth Xq
  have := hnoeth Xp
  have : QuasiCompact j := inferInstance
  have htorus_map : ∀ x : Xp.X.left, x ∈ Set.range Xp.embedding.left →
      τ.left x ∈ Set.range Xq.embedding.left := by
    rintro x ⟨s, rfl⟩
    refine ⟨((Grp.forget (Over 𝐒)).map gg).left s, ?_⟩
    have h1 := congrArg CommaMorphism.left hsq
    exact (congrArg (fun m => m s) h1).symm
  have hpre := (isIso_toric_restrict_range τ gg hsq).2
  obtain ⟨Z0, i0, β0, hZ0hom, hZ0emb⟩ := exists_toricVariety_of_invariant_open Xq j hTq a0 ha0
  let J : Over.mk (j ≫ Xq.X.hom) ⟶ Xq.X := Over.homMk j rfl
  have : Mono J.left := inferInstanceAs (Mono j)
  have : Mono J := Over.mono_of_mono_left J
  -- The invariant open of the source.
  let O : Xp.X.left.Opens := τ.left ⁻¹ᵁ j.opensRange
  have hTp : Set.range Xp.embedding.left ⊆ Set.range O.ι := by
    intro x hx
    rw [Scheme.Opens.range_ι]
    exact hTq (htorus_map x hx)
  have hO : ∀ z : O.toScheme, (O.ι ≫ τ.left) z ∈ Set.range j := fun z => z.2
  let τ0 : O.toScheme ⟶ Y2 := IsOpenImmersion.lift j (O.ι ≫ τ.left) (by
    rintro _ ⟨z, rfl⟩
    exact hO z)
  have hτ0 : τ0 ≫ j = O.ι ≫ τ.left := IsOpenImmersion.lift_fac _ _ _
  let J1 : Over.mk (O.ι ≫ Xp.X.hom) ⟶ Xp.X := Over.homMk O.ι rfl
  let τ' : Over.mk (O.ι ≫ Xp.X.hom) ⟶ Over.mk (j ≫ Xq.X.hom) := Over.homMk τ0 (by
    change τ0 ≫ j ≫ Xq.X.hom = O.ι ≫ Xp.X.hom
    rw [← Category.assoc, hτ0, Category.assoc, Over.w τ])
  have hτ' : τ' ≫ J = J1 ≫ τ := Over.OverMorphism.ext hτ0
  let act1 := ((TauCeti.SplitTorus.groupScheme ℂ (Fin Xp.rank)).X ◁ J1) ≫ Xp.action.smul
  have hfac : act1 ≫ τ = (((Grp.forget (Over 𝐒)).map gg ⊗ₘ τ') ≫ a0) ≫ J := by
    have h1 : act1 ≫ τ = ((Grp.forget (Over 𝐒)).map gg ⊗ₘ (J1 ≫ τ)) ≫ Xq.action.smul := by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hact.symm).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Xq.action.smul) ?_)))
      rw [← id_tensorHom]
      exact (tensorHom_comp_tensorHom _ _ _ _).trans
        (congrArg (· ⊗ₘ (J1 ≫ τ)) (Category.id_comp _))
    rw [h1, ← hτ']
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) ha0).symm.trans (Category.assoc _ _ _).symm)
    refine Eq.trans (congrArg (· ≫ Xq.action.smul) ?_) (Category.assoc _ _ _)
    rw [← id_tensorHom]
    exact ((tensorHom_comp_tensorHom _ _ _ _).trans
      (congrArg (· ⊗ₘ (τ' ≫ J)) (Category.comp_id _))).symm
  have hrange1 : Set.range act1.left ⊆ Set.range O.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    have h1 := congrArg CommaMorphism.left hfac
    have h2 : τ.left (act1.left z) =
        j (((((Grp.forget (Over 𝐒)).map gg ⊗ₘ τ') ≫ a0).left) z) :=
      congrArg (fun m => m z) h1
    exact ⟨_, h2.symm⟩
  let a1l := IsOpenImmersion.lift O.ι act1.left hrange1
  have ha1l : a1l ≫ O.ι = act1.left := IsOpenImmersion.lift_fac _ _ _
  let a1 : (TauCeti.SplitTorus.groupScheme ℂ (Fin Xp.rank)).X ⊗ Over.mk (O.ι ≫ Xp.X.hom) ⟶
      Over.mk (O.ι ≫ Xp.X.hom) := Over.homMk a1l (by
    change a1l ≫ O.ι ≫ Xp.X.hom = _
    rw [← Category.assoc, ha1l]
    exact Over.w act1)
  have ha1 : a1 ≫ J1 = act1 := Over.OverMorphism.ext ha1l
  obtain ⟨Z1, i1, β1, hZ1hom, hZ1emb⟩ := exists_toricVariety_of_invariant_open Xp O.ι hTp a1 ha1
  -- The morphism of toric varieties.
  have hi0 : i0.inv ≫ Z0.X.hom = j ≫ Xq.X.hom := by rw [hZ0hom, Iso.inv_hom_id_assoc]
  have hi1 : i1.inv ≫ Z1.X.hom = O.ι ≫ Xp.X.hom := by rw [hZ1hom, Iso.inv_hom_id_assoc]
  let t : Z1.X ⟶ Z0.X := Over.homMk (i1.hom ≫ τ0 ≫ i0.inv) (by
    rw [Category.assoc, Category.assoc, hi0, ← Category.assoc τ0, hτ0, Category.assoc,
      Over.w τ, ← hZ1hom])
  let b := β1 ≪≫ asIso gg ≪≫ β0.symm
  have htsq : Z1.embedding ≫ t = (Grp.forget (Over 𝐒)).map b.hom ≫ Z0.embedding := by
    apply Over.OverMorphism.ext
    rw [← cancel_mono (i0.hom ≫ j)]
    have h1 : (Z1.embedding ≫ t).left ≫ i0.hom ≫ j =
        β1.hom.hom.hom.left ≫ Xp.embedding.left ≫ τ.left := by
      change (Z1.embedding.left ≫ i1.hom ≫ τ0 ≫ i0.inv) ≫ i0.hom ≫ j = _
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [hτ0]
      exact (by simpa only [Category.assoc] using congrArg (· ≫ τ.left) hZ1emb)
    have h2 : Xp.embedding.left ≫ τ.left = gg.hom.hom.left ≫ Xq.embedding.left :=
      congrArg CommaMorphism.left hsq
    have h3 : β0.inv.hom.hom.left ≫ Z0.embedding.left ≫ i0.hom ≫ j = Xq.embedding.left := by
      rw [hZ0emb]
      have h4 : β0.inv.hom.hom.left ≫ β0.hom.hom.hom.left = 𝟙 _ :=
        congrArg (fun m => m.hom.hom.left) β0.inv_hom_id
      rw [← Category.assoc, h4, Category.id_comp]
    rw [h1, h2]
    change _ = ((β1.hom.hom.hom.left ≫ gg.hom.hom.left ≫ β0.inv.hom.hom.left) ≫
      Z0.embedding.left) ≫ i0.hom ≫ j
    simp only [Category.assoc]
    rw [h3]
  have hZ0range : ∀ z : Z0.X.left, z ∈ Set.range Z0.embedding.left ↔
      j (i0.hom z) ∈ Set.range Xq.embedding.left := by
    intro z
    have h4 : β0.inv.hom.hom.left ≫ β0.hom.hom.hom.left = 𝟙 _ :=
      congrArg (fun m => m.hom.hom.left) β0.inv_hom_id
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨β0.hom.hom.hom.left s, (congrArg (fun m => m s) hZ0emb).symm⟩
    · rintro ⟨s, hs⟩
      refine ⟨β0.inv.hom.hom.left s, (i0.hom ≫ j).isOpenEmbedding.injective ?_⟩
      have h1 := congrArg (fun m => m (β0.inv.hom.hom.left s)) hZ0emb
      have h2 := congrArg (fun m => m s) h4
      exact (h1.trans (congrArg Xq.embedding.left h2)).trans hs
  have htw : t.left ≫ i0.hom ≫ j = i1.hom ≫ O.ι ≫ τ.left := by
    change (i1.hom ≫ τ0 ≫ i0.inv) ≫ i0.hom ≫ j = i1.hom ≫ O.ι ≫ τ.left
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hτ0]
  exact ⟨Z0, Z1, i0, i1, t, b, hZ0hom, hZ1hom, htw, htsq, hZ0range,
    fun x => ⟨htorus_map x, hpre x⟩⟩

end HodgeAtoms
