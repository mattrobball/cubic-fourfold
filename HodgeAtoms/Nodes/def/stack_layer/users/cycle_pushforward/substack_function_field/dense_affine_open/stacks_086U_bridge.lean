module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.presheaf_isOpenImmersion_of_etaleAtlas_pullback_open
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEtaleDescent
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import StacksFrontier.AlgebraicGeometry.Size.FiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.Category
import StacksFrontier.AlgebraicGeometry.Spaces.Coproduct
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.QuasiCompactMonomorphicPoint
import StacksFrontier.AlgebraicGeometry.Spaces.DenseSchematicLocusDecent
import StacksFrontier.AlgebraicGeometry.Spaces.EtalePushoutAlgebraic
import StacksFrontier.AlgebraicGeometry.Spaces.PointTopologyEtaleOpen
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresentable
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous

/-!
# Isolated bridge for Stacks Tag 086U (dense schematic open of a decent algebraic space)

The dense open theorem has a pure Mathlib statement. The étale reflection lemma used
also in Stacks 05ZG needs the big fppf site, so only the site definitions are public
among the StacksFrontier imports.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private noncomputable def mkOverHom {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS : B.Contains (⊤_ Scheme.{u})}
    {A C : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS}
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj A ⟶
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj C) : A ⟶ C :=
  Over.homMk (ObjectProperty.homMk f) (by
    ext
    exact terminal.hom_ext _ _)

private theorem toScheme_mkOverHom {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS : B.Contains (⊤_ Scheme.{u})}
    {A C : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS}
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj A ⟶
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj C) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map (mkOverHom f) = f := rfl

private theorem isAlgebraicSpace_restrict
    (F : Scheme.{u}ᵒᵖ ⥤ Type u) (hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F)
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u}))
    (hU₀ : B.Contains U₀) (hR₀ : B.Contains (ha₀_et.rep.pullback a₀)) :
    let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS
    let X : (Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS)ᵒᵖ ⥤ Type u := Q.op ⋙ F
    let U₀_B : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS :=
      Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hU₀ (terminal.from U₀)
    let a₀_B : yoneda.obj U₀_B ⟶ X := (yonedaEquiv (F := X)).symm (yonedaEquiv (F := F) a₀)
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B (⊤_ Scheme.{u}) hS X ∧ Stacks.AlgebraicGeometry.Space.IsEtale B (⊤_ Scheme.{u}) hS a₀_B := by
  classical
  let S := ⊤_ Scheme.{u}
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u := Q.op ⋙ F
  let hr₀ := ha₀_et.rep
  let R₀ := hr₀.pullback a₀
  let s₀ : R₀ ⟶ U₀ := hr₀.fst' a₀
  let t₀ : R₀ ⟶ U₀ := hr₀.snd a₀
  have hs₀_et : Etale s₀ := ha₀_et.property a₀ (yoneda.map t₀) s₀ (hr₀.isPullback' a₀).flip
  have ht₀_et : Etale t₀ := ha₀_et.property_snd a₀
  have hX_sheaf : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) X := by
    have h1 : Presheaf.IsSheaf B.topology (B.inclusion.op ⋙ F) :=
      B.inclusion.op_comp_isSheaf_of_isSheaf B.topology Scheme.fppfTopology F hF_sheaf
    exact (Over.forget (B.obj hS)).op_comp_isSheaf_of_isSheaf
      (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) B.topology (B.inclusion.op ⋙ F) h1
  let U₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hU₀ (terminal.from U₀)
  let R₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hR₀ (terminal.from R₀)
  let s_B : R₀_B ⟶ U₀_B := mkOverHom s₀
  let t_B : R₀_B ⟶ U₀_B := mkOverHom t₀
  let a₀_B : yoneda.obj U₀_B ⟶ X := (yonedaEquiv (F := X)).symm (yonedaEquiv (F := F) a₀)
  have ha₀_B_app : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (f : T ⟶ U₀_B),
      a₀_B.app (op T) f = a₀.app (op (Q.obj T)) (Q.map f) := by
    intro T f
    have h1 : a₀_B.app (op T) f = F.map (Q.map f).op (yonedaEquiv (F := F) a₀) := by
      simp [a₀_B, yonedaEquiv, X]
    rw [h1]
    let fm : Q.obj T ⟶ U₀ := Q.map f
    have hnat := a₀.naturality_apply fm.op (𝟙 U₀)
    change F.map fm.op (a₀.app (op U₀) (𝟙 U₀)) = a₀.app (op (Q.obj T)) fm
    simpa [yonedaEquiv, Category.comp_id] using hnat.symm
  let J := Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS
  let Y_sh : Sheaf J (Type u) := ⟨yoneda.obj U₀_B, (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U₀_B).isSheaf⟩
  let R_sh : Sheaf J (Type u) := ⟨yoneda.obj R₀_B, (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R₀_B).isSheaf⟩
  let Q_sh : Sheaf J (Type u) := ⟨X, hX_sheaf⟩
  let s_sh : R_sh ⟶ Y_sh := ⟨yoneda.map s_B⟩
  let t_sh : R_sh ⟶ Y_sh := ⟨yoneda.map t_B⟩
  let q_sh : Y_sh ⟶ Q_sh := ⟨a₀_B⟩
  have hpb_presheaf : IsPullback (yoneda.map s_B) (yoneda.map t_B) a₀_B a₀_B := by
    have hpb₀ := hr₀.isPullback' a₀
    have hw : yoneda.map s_B ≫ a₀_B = yoneda.map t_B ≫ a₀_B := by
      ext T f
      change a₀_B.app T (f ≫ s_B) = a₀_B.app T (f ≫ t_B)
      rw [ha₀_B_app T.unop (f ≫ s_B), ha₀_B_app T.unop (f ≫ t_B), Q.map_comp, Q.map_comp]
      have hcomm := congrArg (fun ν : yoneda.obj R₀ ⟶ F => ν.app (op (Q.obj T.unop)) (Q.map f)) hpb₀.w
      exact hcomm
    refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_⟩⟩
    · intro c
      let liftObj : ∀ (T : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ) (z : c.pt.obj T), T.unop ⟶ R₀_B := fun T z =>
        mkOverHom (C := R₀_B) (hr₀.lift' (Q.map (c.fst.app T z)) (Q.map (c.snd.app T z)) (by
          apply yonedaEquiv.injective
          have hcond := congrArg (fun ν : c.pt ⟶ X => ν.app T z) c.condition
          change a₀_B.app T (c.fst.app T z) = a₀_B.app T (c.snd.app T z) at hcond
          rw [ha₀_B_app T.unop, ha₀_B_app T.unop] at hcond
          simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
          exact hcond))
      refine
        { app := fun T => TypeCat.ofHom (liftObj T)
          naturality := fun {T₂ T₁} k => by
            ext z
            apply Q.map_injective
            apply hr₀.hom_ext'
            · change Q.map (liftObj T₁ (c.pt.map k z)) ≫ s₀ =
                (Q.map k.unop ≫ Q.map (liftObj T₂ z)) ≫ s₀
              rw [toScheme_mkOverHom, Category.assoc, toScheme_mkOverHom, hr₀.lift'_fst, hr₀.lift'_fst]
              have h := congrArg Q.map (c.fst.naturality_apply k z)
              simp [Q.map_comp]
            · change Q.map (liftObj T₁ (c.pt.map k z)) ≫ t₀ =
                (Q.map k.unop ≫ Q.map (liftObj T₂ z)) ≫ t₀
              rw [toScheme_mkOverHom, Category.assoc, toScheme_mkOverHom, hr₀.lift'_snd, hr₀.lift'_snd]
              have h := congrArg Q.map (c.snd.naturality_apply k z)
              simp [Q.map_comp] }
    · intro c
      ext T z
      apply Q.map_injective
      change Q.map (mkOverHom (C := R₀_B) (hr₀.lift' _ _ _)) ≫ s₀ = Q.map (c.fst.app T z)
      rw [toScheme_mkOverHom]
      exact hr₀.lift'_fst _ _ _
    · intro c
      ext T z
      apply Q.map_injective
      change Q.map (mkOverHom (C := R₀_B) (hr₀.lift' _ _ _)) ≫ t₀ = Q.map (c.snd.app T z)
      rw [toScheme_mkOverHom]
      exact hr₀.lift'_snd _ _ _
    · intro c m hm1 hm2
      ext T z
      apply Q.map_injective
      apply hr₀.hom_ext'
      · change Q.map (m.app T z) ≫ s₀ = Q.map (mkOverHom (C := R₀_B) (hr₀.lift' _ _ _)) ≫ s₀
        rw [toScheme_mkOverHom, hr₀.lift'_fst]
        have h1 := congrArg (fun ν : c.pt ⟶ yoneda.obj U₀_B => Q.map (ν.app T z)) hm1
        change Q.map (m.app T z ≫ s_B) = Q.map (c.fst.app T z) at h1
        rw [Q.map_comp] at h1
        exact h1
      · change Q.map (m.app T z) ≫ t₀ = Q.map (mkOverHom (C := R₀_B) (hr₀.lift' _ _ _)) ≫ t₀
        rw [toScheme_mkOverHom, hr₀.lift'_snd]
        have h2 := congrArg (fun ν : c.pt ⟶ yoneda.obj U₀_B => Q.map (ν.app T z)) hm2
        change Q.map (m.app T z ≫ t_B) = Q.map (c.snd.app T z) at h2
        rw [Q.map_comp] at h2
        exact h2
  have hw_sh : s_sh ≫ q_sh = t_sh ≫ q_sh := Sheaf.hom_ext hpb_presheaf.w
  have hpb_sh : IsPullback s_sh t_sh q_sh q_sh :=
    ⟨⟨hw_sh⟩,
      ⟨PullbackCone.IsLimit.mk hw_sh
        (fun c => ⟨hpb_presheaf.lift c.fst.hom c.snd.hom (congrArg (fun ν => ν.hom) c.condition)⟩)
        (fun c => Sheaf.hom_ext (hpb_presheaf.lift_fst _ _ _))
        (fun c => Sheaf.hom_ext (hpb_presheaf.lift_snd _ _ _))
        (fun c m hm1 hm2 => Sheaf.hom_ext (hpb_presheaf.hom_ext
          (by simpa using congrArg (fun ν => ν.hom) hm1)
          (by simpa using congrArg (fun ν => ν.hom) hm2)))⟩⟩
  have hq_epi : Epi q_sh := by
    refine ⟨fun {Z} f₁ f₂ hf => ?_⟩
    ext T x
    let fx : yoneda.obj (Q.obj T.unop) ⟶ F := (yonedaEquiv (F := F)).symm x
    let P_T := hr₀.pullback fx
    let p₂ : P_T ⟶ Q.obj T.unop := hr₀.snd fx
    let p₁ : P_T ⟶ U₀ := hr₀.fst' fx
    have : Etale p₂ := ha₀_et.property_snd fx
    have : Surjective p₂ := ha₀_surj.property_snd fx
    have hex_aff : ∀ t : Q.obj T.unop, ∃ (W : P_T.Opens) (y : P_T),
        y ∈ W ∧ IsAffine (W : Scheme.{u}) ∧ p₂ y = t := by
      intro t
      obtain ⟨y, hy⟩ := p₂.surjective t
      obtain ⟨W, hW, hyW, -⟩ :=
        TopologicalSpace.Opens.isBasis_iff_nbhd.mp P_T.isBasis_affineOpens
          (TopologicalSpace.Opens.mem_top y)
      exact ⟨W, y, hyW, hW, hy⟩
    choose W_t y_t hyW_t hWaff_t hp2_t using hex_aff
    have hW_cont : ∀ t : Q.obj T.unop, B.Contains (W_t t : Scheme.{u}) := by
      intro t
      have : IsAffine (W_t t : Scheme.{u}) := hWaff_t t
      have : CompactSpace (W_t t : Scheme.{u}) := inferInstance
      have : Etale ((W_t t).ι ≫ p₂) := inferInstance
      exact lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType ((W_t t).ι ≫ p₂)) T.unop.left.property
    let E_pre : PreZeroHypercover.{u + 1} T.unop.left :=
      { I₀ := ULift.{u + 1} (Q.obj T.unop)
        X := fun i => B.obj (hW_cont i.down)
        f := fun i => ObjectProperty.homMk ((W_t i.down).ι ≫ p₂) }
    have hE_fppf : Stacks.AlgebraicGeometry.IsFppfCovering ⟨T.unop.left, E_pre⟩ := by
      refine ⟨?_, ?_⟩
      · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
        intro t
        refine ⟨(W_t t : Scheme.{u}), (W_t t).ι ≫ p₂,
          Presieve.map.of (Presieve.ofArrows.mk (ULift.up t)),
          ⟨y_t t, hyW_t t⟩, hp2_t t⟩
      · intro Z' g hg
        cases hg with
        | of hf' =>
          cases hf' with
          | mk i =>
            have : Etale ((W_t i.down).ι ≫ p₂) := inferInstance
            change Flat ((W_t i.down).ι ≫ p₂) ∧ LocallyOfFinitePresentation ((W_t i.down).ι ≫ p₂)
            exact ⟨inferInstance, inferInstance⟩
    obtain ⟨⟨U', E'⟩, hE'cov, hU', hE'equiv⟩ := B.fppf_has_representative ⟨T.unop.left, E_pre⟩ hE_fppf
    obtain rfl : T.unop.left = U' := hU'
    have hpres_eq : E_pre.presieve₀ = E'.presieve₀ :=
      Stacks.CategoryTheory.PreZeroHypercover.presieve₀_eq_of_combinatoriallyEquivalent hE'equiv
    have hR_mem : Sieve.generate E_pre.presieve₀ ∈ B.topology T.unop.left := by
      rw [hpres_eq]
      exact Precoverage.generate_mem_toGrothendieck ⟨E', rfl, hE'cov⟩
    let S_T : Sieve T.unop := (Sieve.overEquiv T.unop).symm (Sieve.generate E_pre.presieve₀)
    have hST_mem : S_T ∈ J T.unop := by
      change (Sieve.overEquiv T.unop) S_T ∈ B.topology T.unop.left
      simpa [S_T] using hR_mem
    have hZ_sheaf := (isSheaf_iff_isSheaf_of_type J Z.obj).1 Z.property S_T hST_mem
    apply hZ_sheaf.isSeparatedFor (fun V k _ => Z.obj.map k.op (f₁.hom.app T x))
      (f₁.hom.app T x) (f₂.hom.app T x) (fun _ _ _ => rfl)
    intro V k hk
    have hk' : (Sieve.generate E_pre.presieve₀).arrows k.left := hk
    obtain ⟨Z', u', g', hg', hcomp⟩ := hk'
    cases hg' with
    | mk i =>
      let m_sch : Q.obj V ⟶ (W_t i.down : Scheme.{u}) := B.inclusion.map u'
      have hm_sch : m_sch ≫ (W_t i.down).ι ≫ p₂ = Q.map k :=
        congrArg B.inclusion.map hcomp
      let lift_U₀ : V ⟶ U₀_B := mkOverHom (C := U₀_B) (m_sch ≫ (W_t i.down).ι ≫ p₁)
      have hq_lift : q_sh.hom.app (op V) lift_U₀ = X.map k.op x := by
        change a₀_B.app (op V) lift_U₀ = F.map (Q.map k).op x
        rw [ha₀_B_app V lift_U₀, toScheme_mkOverHom, ← hm_sch]
        have hcomm : yoneda.map ((W_t i.down).ι ≫ p₁) ≫ a₀ =
            yoneda.map ((W_t i.down).ι ≫ p₂) ≫ fx := by
          rw [yoneda.map_comp, Category.assoc, yoneda.map_comp, Category.assoc]
          congr 1
          simpa [p₁, p₂] using (hr₀.isPullback' fx).w
        have h1 := congrArg (fun ν : yoneda.obj (W_t i.down : Scheme.{u}) ⟶ F =>
          ν.app (op (Q.obj V)) m_sch) hcomm
        have hL : a₀.app (op (Q.obj V)) (m_sch ≫ (W_t i.down).ι ≫ p₁) =
            fx.app (op (Q.obj V)) (m_sch ≫ (W_t i.down).ι ≫ p₂) := by
          simpa [Category.assoc] using h1
        rw [hL]
        show ((yonedaEquiv (F := F)).symm x).app (op (Q.obj V)) (m_sch ≫ (W_t i.down).ι ≫ p₂) = _
        simp [yonedaEquiv]
      have hf_app := congrArg (fun ν : Y_sh ⟶ Z => ν.hom.app (op V) lift_U₀) hf
      have hL : Z.obj.map k.op (f₁.hom.app T x) = f₁.hom.app (op V) (X.map k.op x) :=
        (f₁.hom.naturality_apply k.op x).symm
      have hR : Z.obj.map k.op (f₂.hom.app T x) = f₂.hom.app (op V) (X.map k.op x) :=
        (f₂.hom.naturality_apply k.op x).symm
      dsimp only
      rw [hL, hR, ← hq_lift]
      exact hf_app.symm
  have hs_et_B : Stacks.AlgebraicGeometry.Space.IsEtale B S hS s_sh.hom := by
    refine (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS (yoneda.map s_B)).2 ?_
    exact (Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_iff B S hS Etale.etale_isStableUnderBaseChange s_B).2 hs₀_et
  have ht_et_B : Stacks.AlgebraicGeometry.Space.IsEtale B S hS t_sh.hom := by
    refine (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS (yoneda.map t_B)).2 ?_
    exact (Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_iff B S hS Etale.etale_isStableUnderBaseChange t_B).2 ht₀_et
  obtain ⟨hX_alg, ha₀_B_et_sp, _⟩ :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_of_isPullback_of_isEtale B S hS
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U₀_B)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R₀_B) hpb_sh hs_et_B ht_et_B
  exact ⟨hX_alg, ha₀_B_et_sp⟩

private theorem pullback_iso_bigFppfOver
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u}))
    {A C P_B : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS} {P : Scheme.{u}}
    (f_B : yoneda.obj A ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)
    (g_B : yoneda.obj C ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)
    (p₁ : P ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj A)
    (p₂ : P ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj C) [Etale p₂]
    (hP : IsPullback (yoneda.map p₁) (yoneda.map p₂)
      ((yonedaEquiv (F := F)).symm (yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) f_B))
      ((yonedaEquiv (F := F)).symm (yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) g_B)))
    (q₁ : P_B ⟶ A) (q₂ : P_B ⟶ C)
    (hPB : IsPullback (yoneda.map q₁) (yoneda.map q₂) f_B g_B) :
    ∃ e : P ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj P_B,
      e.hom ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map q₁ = p₁ ∧
      e.hom ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map q₂ = p₂ := by
  classical
  let S := ⊤_ Scheme.{u}
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X := Q.op ⋙ F
  let f_sch : yoneda.obj (Q.obj A) ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) f_B)
  let g_sch : yoneda.obj (Q.obj C) ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) g_B)
  have hf_app : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (u : T ⟶ A),
      f_B.app (op T) u = f_sch.app (op (Q.obj T)) (Q.map u) := by
    intro T u
    have hnat := f_B.naturality_apply u.op (𝟙 A)
    have hL : f_B.app (op T) u = F.map (Q.map u).op (yonedaEquiv (F := X) f_B) := by
      simpa [yonedaEquiv, X, Q] using hnat
    have hR : f_sch.app (op (Q.obj T)) (Q.map u) = F.map (Q.map u).op (yonedaEquiv (F := X) f_B) := by
      simp [f_sch, yonedaEquiv]
    rw [hL, hR]
  have hg_app : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (u : T ⟶ C),
      g_B.app (op T) u = g_sch.app (op (Q.obj T)) (Q.map u) := by
    intro T u
    have hnat := g_B.naturality_apply u.op (𝟙 C)
    have hL : g_B.app (op T) u = F.map (Q.map u).op (yonedaEquiv (F := X) g_B) := by
      simpa [yonedaEquiv, X, Q] using hnat
    have hR : g_sch.app (op (Q.obj T)) (Q.map u) = F.map (Q.map u).op (yonedaEquiv (F := X) g_B) := by
      simp [g_sch, yonedaEquiv]
    rw [hL, hR]
  have hw_PB : yoneda.map (Q.map q₁) ≫ f_sch = yoneda.map (Q.map q₂) ≫ g_sch := by
    apply yonedaEquiv.injective
    have h1 := congrArg (fun ν : yoneda.obj P_B ⟶ X => ν.app (op P_B) (𝟙 P_B)) hPB.w
    change f_B.app (op P_B) (𝟙 P_B ≫ q₁) = g_B.app (op P_B) (𝟙 P_B ≫ q₂) at h1
    rw [Category.id_comp, Category.id_comp, hf_app, hg_app] at h1
    simpa [yonedaEquiv] using h1
  let inv_mor : Q.obj P_B ⟶ P :=
    yoneda.preimage (hP.lift (yoneda.map (Q.map q₁)) (yoneda.map (Q.map q₂)) hw_PB)
  have hinv₁ : inv_mor ≫ p₁ = Q.map q₁ := yoneda.map_injective (by simp [inv_mor])
  have hinv₂ : inv_mor ≫ p₂ = Q.map q₂ := yoneda.map_injective (by simp [inv_mor])
  let 𝒰 := P.affineCover
  have hAff_in_B : ∀ i : 𝒰.I₀, B.Contains (𝒰.X i) := by
    intro i
    have : IsAffine (𝒰.X i) := inferInstance
    have : CompactSpace (𝒰.X i) := inferInstance
    have : Etale (𝒰.f i ≫ p₂) := inferInstance
    exact lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType (𝒰.f i ≫ p₂)) C.left.property
  let localObj (i : 𝒰.I₀) : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS (hAff_in_B i) (terminal.from _)
  let localLift_B (i : 𝒰.I₀) : localObj i ⟶ P_B :=
    let l₁ : localObj i ⟶ A := mkOverHom (A := localObj i) (C := A) (𝒰.f i ≫ p₁)
    let l₂ : localObj i ⟶ C := mkOverHom (A := localObj i) (C := C) (𝒰.f i ≫ p₂)
    have hl : yoneda.map l₁ ≫ f_B = yoneda.map l₂ ≫ g_B := by
      apply yonedaEquiv.injective
      change f_B.app (op (localObj i)) (𝟙 (localObj i) ≫ l₁) =
        g_B.app (op (localObj i)) (𝟙 (localObj i) ≫ l₂)
      rw [Category.id_comp, Category.id_comp, hf_app, hg_app, toScheme_mkOverHom, toScheme_mkOverHom]
      have h1 := congrArg (fun ν : yoneda.obj P ⟶ F => ν.app (op (𝒰.X i)) (𝒰.f i)) hP.w
      simpa [f_sch, g_sch, yonedaEquiv, op_comp, F.map_comp_apply] using h1
    yoneda.preimage (hPB.lift (yoneda.map l₁) (yoneda.map l₂) hl)
  let localLift (i : 𝒰.I₀) : 𝒰.X i ⟶ Q.obj P_B := Q.map (localLift_B i)
  have hlocal₁ : ∀ i : 𝒰.I₀, localLift i ≫ Q.map q₁ = 𝒰.f i ≫ p₁ := by
    intro i
    dsimp only [localLift]
    rw [← Q.map_comp]
    have h : localLift_B i ≫ q₁ = mkOverHom (A := localObj i) (C := A) (𝒰.f i ≫ p₁) :=
      yoneda.map_injective (by
        rw [yoneda.map_comp]
        dsimp only [localLift_B]
        rw [Functor.map_preimage]
        exact hPB.lift_fst _ _ _)
    rw [h]
    rfl
  have hlocal₂ : ∀ i : 𝒰.I₀, localLift i ≫ Q.map q₂ = 𝒰.f i ≫ p₂ := by
    intro i
    dsimp only [localLift]
    rw [← Q.map_comp]
    have h : localLift_B i ≫ q₂ = mkOverHom (A := localObj i) (C := C) (𝒰.f i ≫ p₂) :=
      yoneda.map_injective (by
        rw [yoneda.map_comp]
        dsimp only [localLift_B]
        rw [Functor.map_preimage]
        exact hPB.lift_snd _ _ _)
    rw [h]
    rfl
  have hlocal_uniq : ∀ {T : Scheme.{u}} (hT : B.Contains T) (m₁ m₂ : T ⟶ Q.obj P_B),
      m₁ ≫ Q.map q₁ = m₂ ≫ Q.map q₁ → m₁ ≫ Q.map q₂ = m₂ ≫ Q.map q₂ → m₁ = m₂ := by
    intro T hT m₁ m₂ hm₁ hm₂
    let T_B := Stacks.AlgebraicGeometry.siteObject B S hS hT (terminal.from T)
    have h : (mkOverHom (A := T_B) (C := P_B) m₁) = mkOverHom (A := T_B) (C := P_B) m₂ :=
      yoneda.map_injective (hPB.hom_ext
        (by rw [← yoneda.map_comp, ← yoneda.map_comp]; congr 1; exact Q.map_injective hm₁)
        (by rw [← yoneda.map_comp, ← yoneda.map_comp]; congr 1; exact Q.map_injective hm₂))
    exact congrArg Q.map h
  let hom_mor : P ⟶ Q.obj P_B := 𝒰.glueMorphisms localLift (fun i j => by
    let W := pullback (𝒰.f i) (𝒰.f j)
    apply W.affineCover.hom_ext
    intro k
    have hU_B : B.Contains (W.affineCover.X k) := by
      have : IsAffine (W.affineCover.X k) := inferInstance
      have : CompactSpace (W.affineCover.X k) := inferInstance
      have : Etale (W.affineCover.f k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ p₂) :=
        inferInstance
      exact lt_of_le_of_lt
        (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType
          (W.affineCover.f k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ p₂))
        C.left.property
    apply hlocal_uniq hU_B
    · simp only [Category.assoc, hlocal₁]
      rw [pullback.condition_assoc]
    · simp only [Category.assoc, hlocal₂]
      rw [pullback.condition_assoc])
  have hhom₁ : hom_mor ≫ Q.map q₁ = p₁ := by
    apply 𝒰.hom_ext
    intro V
    simpa [hom_mor, 𝒰] using hlocal₁ V
  have hhom₂ : hom_mor ≫ Q.map q₂ = p₂ := by
    apply 𝒰.hom_ext
    intro V
    simpa [hom_mor, 𝒰] using hlocal₂ V
  have hhom_inv : hom_mor ≫ inv_mor = 𝟙 P := by
    apply yoneda.map_injective
    apply hP.hom_ext
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hinv₁, ← yoneda.map_comp, hhom₁,
        yoneda.map_id, Category.id_comp]
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hinv₂, ← yoneda.map_comp, hhom₂,
        yoneda.map_id, Category.id_comp]
  have hinv_hom : inv_mor ≫ hom_mor = 𝟙 (Q.obj P_B) := by
    apply hlocal_uniq P_B.left.property
    · rw [Category.assoc, hhom₁, hinv₁]
      exact (Category.id_comp _).symm
    · rw [Category.assoc, hhom₂, hinv₂]
      exact (Category.id_comp _).symm
  exact ⟨⟨hom_mor, inv_mor, hhom_inv, hinv_hom⟩, hhom₁, hhom₂⟩

/-- A scheme chart of a presheaf with representable diagonal is étale if its
restriction to a big fppf site containing a surjective étale atlas is étale. -/
theorem presheaf_etale_of_bigFppfOver_etale
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hF_diag : yoneda.relativelyRepresentable (Limits.diag F))
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u})) (hU₀ : B.Contains U₀)
    (V : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS)
    (φ : yoneda.obj V ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)
    (hφ_B : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS))) φ) :
    MorphismProperty.presheaf @Etale
      ((yonedaEquiv (F := F)).symm (yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) φ)) := by
  classical
  let S := ⊤_ Scheme.{u}
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X := Q.op ⋙ F
  let hr₀ := ha₀_et.rep
  let U₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hU₀ (terminal.from U₀)
  let a₀_B : yoneda.obj U₀_B ⟶ X := (yonedaEquiv (F := X)).symm (yonedaEquiv (F := F) a₀)
  let φ_sch : yoneda.obj (Q.obj V) ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) φ)
  have hrep_φ : yoneda.relativelyRepresentable φ_sch :=
    (Functor.relativelyRepresentable.diag_iff.1 hF_diag) φ_sch
  have : Etale (hr₀.snd φ_sch) := ha₀_et.property_snd φ_sch
  let repB := hφ_B.rep
  let q₁_B : repB.pullback a₀_B ⟶ V := repB.fst' a₀_B
  let q₂_B : repB.pullback a₀_B ⟶ U₀_B := repB.snd a₀_B
  have hq₂_et : Etale (Q.map q₂_B) := hφ_B.property_snd a₀_B
  have ha₀_sch_eq : (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) a₀_B) = a₀ := by
    apply yonedaEquiv.injective
    simp [a₀_B, yonedaEquiv]
  obtain ⟨e_WV, he_WV₁, _⟩ := pullback_iso_bigFppfOver F B hS a₀_B φ
    (hr₀.fst' φ_sch) (hr₀.snd φ_sch)
    (by rw [ha₀_sch_eq]; exact hr₀.isPullback' φ_sch)
    q₂_B q₁_B (repB.isPullback' a₀_B).flip
  have hWV_p₁_et : Etale (hr₀.fst' φ_sch) := by
    rw [← he_WV₁]
    exact inferInstance
  refine MorphismProperty.relative_of_snd hrep_φ fun T g => ?_
  have : Etale (hr₀.snd g) := ha₀_et.property_snd g
  have : Surjective (hr₀.snd g) := ha₀_surj.property_snd g
  let M_TU := pullback (hrep_φ.snd g) (hr₀.snd g)
  let N_TU := pullback (hr₀.fst' g) (hr₀.fst' φ_sch)
  have hMN_iso : ∃ e : M_TU ≅ N_TU,
      e.hom ≫ pullback.fst (hr₀.fst' g) (hr₀.fst' φ_sch) =
        pullback.snd (hrep_φ.snd g) (hr₀.snd g) := by
    let pb_V := hrep_φ.isPullback' g
    let pb_U := hr₀.isPullback' g
    let pb_VU := hr₀.isPullback' φ_sch
    let toN : M_TU ⟶ N_TU :=
      pullback.lift (pullback.snd (hrep_φ.snd g) (hr₀.snd g))
        (hr₀.lift' (pullback.snd (hrep_φ.snd g) (hr₀.snd g) ≫ hr₀.fst' g)
          (pullback.fst (hrep_φ.snd g) (hr₀.snd g) ≫ hrep_φ.fst' g) (by
            rw [yoneda.map_comp, Category.assoc, pb_U.w, ← Category.assoc, ← yoneda.map_comp,
              ← pullback.condition, yoneda.map_comp, Category.assoc, ← pb_V.w,
              ← Category.assoc, ← yoneda.map_comp]))
        (hr₀.lift'_fst _ _ _).symm
    let toM : N_TU ⟶ M_TU :=
      pullback.lift
        (hrep_φ.lift' (pullback.snd (hr₀.fst' g) (hr₀.fst' φ_sch) ≫ hr₀.snd φ_sch)
          (pullback.fst (hr₀.fst' g) (hr₀.fst' φ_sch) ≫ hr₀.snd g) (by
            rw [yoneda.map_comp, Category.assoc, ← pb_VU.w, ← Category.assoc, ← yoneda.map_comp,
              ← pullback.condition, yoneda.map_comp, Category.assoc, pb_U.w,
              ← Category.assoc, ← yoneda.map_comp]))
        (pullback.fst (hr₀.fst' g) (hr₀.fst' φ_sch))
        (hrep_φ.lift'_snd _ _ _)
    refine ⟨⟨toN, toM, ?_, ?_⟩, pullback.lift_fst _ _ _⟩
    · apply pullback.hom_ext
      · apply hrep_φ.hom_ext'
        · simp only [toN, toM, Category.assoc, pullback.lift_fst_assoc, hrep_φ.lift'_fst,
            pullback.lift_snd_assoc, hr₀.lift'_snd, Category.id_comp]
        · simp only [toN, toM, Category.assoc, pullback.lift_fst_assoc, hrep_φ.lift'_snd,
            pullback.lift_fst, Category.id_comp, pullback.condition]
      · simp only [toN, toM, Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
    · apply pullback.hom_ext
      · simp only [toN, toM, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      · apply hr₀.hom_ext'
        · simp only [toN, toM, Category.assoc, pullback.lift_snd_assoc, hr₀.lift'_fst,
            pullback.lift_snd, Category.id_comp, ← pullback.condition]
        · simp only [toN, toM, Category.assoc, pullback.lift_snd_assoc, hr₀.lift'_snd,
            pullback.lift_fst_assoc, hrep_φ.lift'_fst, Category.id_comp]
  obtain ⟨eMN, heMN⟩ := hMN_iso
  have hpb_et : Etale (pullback.snd (hrep_φ.snd g) (hr₀.snd g)) := by
    rw [← heMN]
    have : Etale (pullback.fst (hr₀.fst' g) (hr₀.fst' φ_sch)) := inferInstance
    exact inferInstance
  exact Stacks.AlgebraicGeometry.Space.etale_descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation.of_isPullback
    (IsPullback.of_hasPullback (hrep_φ.snd g) (hr₀.snd g)).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hpb_et

private theorem isDecentSpace_restrict
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hF_diag : yoneda.relativelyRepresentable (Limits.diag F))
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u})) (hU₀ : B.Contains U₀)
    (hX_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (⊤_ Scheme.{u}) hS
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F))
    (hfin_chart : ∀ (V : Scheme.{u}) [IsAffine V] (φ : yoneda.obj V ⟶ F)
      (_hφ : MorphismProperty.presheaf @Etale φ) (K : Type u) [Field K]
      (x : F.obj (op (Spec (.of K)))),
      {v : V | ∃ (Ω : Type u) (_ : Field Ω) (i : Spec (.of Ω) ⟶ Spec (V.residueField v))
        (j : Spec (.of Ω) ⟶ Spec (.of K)),
        F.map (i ≫ V.fromSpecResidueField v).op (yonedaEquiv φ) = F.map j.op x}.Finite)
    (hfin_rel : ∀ (V : Scheme.{u}) [IsAffine V] (φ : yoneda.obj V ⟶ F)
      (hφ : MorphismProperty.presheaf @Etale φ) (K : Type u) [Field K]
      (x : F.obj (op (Spec (.of K)))),
      {r : hφ.rep.pullback φ | ∃ (Ω : Type u) (_ : Field Ω)
        (i : Spec (.of Ω) ⟶ Spec ((hφ.rep.pullback φ).residueField r))
        (j : Spec (.of Ω) ⟶ Spec (.of K)),
        F.map (i ≫ (hφ.rep.pullback φ).fromSpecResidueField r ≫ hφ.rep.fst' φ).op (yonedaEquiv φ) =
          F.map j.op x}.Finite) :
    Stacks.AlgebraicGeometry.Space.IsDecentSpace B (⊤_ Scheme.{u}) hS
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) := by
  classical
  let S := ⊤_ Scheme.{u}
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X := Q.op ⋙ F
  rw [Stacks.AlgebraicGeometry.Space.isDecentSpace_iff_hasFiniteChartAndRelationFibersAtEveryPoint B S hS X hX_alg]
  intro x V hVaff φ hφ_B
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  let φ_sch : yoneda.obj (Q.obj V) ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) φ)
  have hφ_sch_et : MorphismProperty.presheaf @Etale φ_sch :=
    presheaf_etale_of_bigFppfOver_etale F hF_diag U₀ a₀ ha₀_et ha₀_surj B hS hU₀ V φ hφ_B
  have hpt_to_field : ∀ {W : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (ψ_B : yoneda.obj W ⟶ X)
      (z : Stacks.AlgebraicGeometry.Space.points B S hS (yoneda.obj W)),
      Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj W) ψ_B z = p.class B S hS X →
      ∃ (Ω : Type u) (_ : Field Ω)
        (i : Spec (.of Ω) ⟶ Spec ((Q.obj W).residueField (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS W z)))
        (j : Spec (.of Ω) ⟶ Spec (.of p.carrier)),
        F.map (i ≫ (Q.obj W).fromSpecResidueField (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS W z)).op
          (yonedaEquiv (F := X) ψ_B) = F.map j.op p.value := by
    intro W ψ_B z hz
    let w : Q.obj W := Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS W z
    let qw_spec : B.Contains (Spec ((Q.obj W).residueField w)) :=
      B.residueField_spec_contains W.left.property w
    let qw_fvp : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj W) :=
      { carrier := (Q.obj W).residueField w
        contained := qw_spec
        toBase := terminal.from _
        value := mkOverHom (C := W) ((Q.obj W).fromSpecResidueField w) }
    have hqw_eq : qw_fvp.class B S hS (yoneda.obj W) = z := by
      apply (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS W).injective
      exact (Q.obj W).fromSpecResidueField_apply w _
    rw [← hqw_eq] at hz
    have hcomm := (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff B S hS X _ p).1 hz
    obtain ⟨r, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ := hcomm
    let f₁_sch : Spec (.of r.carrier) ⟶ Spec ((Q.obj W).residueField w) := Q.map f₁
    let f₂_sch : Spec (.of r.carrier) ⟶ Spec (.of p.carrier) := Q.map f₂
    refine ⟨r.carrier, r.field, f₁_sch, f₂_sch, ?_⟩
    have h1 : F.map f₁_sch.op (ψ_B.app (op qw_fvp.siteObject) qw_fvp.value) =
        F.map f₂_sch.op p.value := hf₁.trans hf₂.symm
    have hnat := ψ_B.naturality_apply qw_fvp.value.op (𝟙 W)
    have h2 : ψ_B.app (op qw_fvp.siteObject) qw_fvp.value =
        F.map ((Q.obj W).fromSpecResidueField w).op (yonedaEquiv (F := X) ψ_B) := by
      change ψ_B.app (op qw_fvp.siteObject) (qw_fvp.value ≫ 𝟙 W) =
        X.map qw_fvp.value.op (ψ_B.app (op W) (𝟙 W)) at hnat
      rw [Category.comp_id] at hnat
      exact hnat
    have h1' : F.map f₁_sch.op
        (F.map ((Q.obj W).fromSpecResidueField w).op (yonedaEquiv (F := X) ψ_B)) =
        F.map f₂_sch.op p.value := by
      rw [← h2]
      exact h1
    rw [op_comp, F.map_comp_apply]
    exact h1'
  have : IsAffine (Q.obj V) := hVaff
  refine ⟨?_, ?_⟩
  · have hfin := hfin_chart (Q.obj V) φ_sch hφ_sch_et p.carrier p.value
    refine Set.Finite.of_finite_image (f := Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS V)
      (hfin.subset ?_) (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS V).injective.injOn
    rintro _ ⟨z, hz, rfl⟩
    have hyeq : yonedaEquiv (F := F) φ_sch = yonedaEquiv (F := X) φ := by simp [φ_sch]
    rw [hyeq]
    exact hpt_to_field φ z hz
  · let R_V := hφ_sch_et.rep.pullback φ_sch
    have : Etale (hφ_sch_et.rep.snd φ_sch) := hφ_sch_et.property_snd φ_sch
    let repB_V := hφ_B.rep
    let R_B_obj : Stacks.AlgebraicGeometry.BigFppfOver B S hS := repB_V.pullback φ
    obtain ⟨e_RV, he_RV₁, _⟩ := pullback_iso_bigFppfOver F B hS φ φ
      (hφ_sch_et.rep.fst' φ_sch) (hφ_sch_et.rep.snd φ_sch)
      (hφ_sch_et.rep.isPullback' φ_sch)
      (repB_V.fst' φ) (repB_V.snd φ) (repB_V.isPullback' φ)
    let pbIso : pullback φ φ ≅ yoneda.obj R_B_obj := (repB_V.isPullback' φ).isoPullback.symm
    have hfin := hfin_rel (Q.obj V) φ_sch hφ_sch_et p.carrier p.value
    let f_emb : Stacks.AlgebraicGeometry.Space.points B S hS (pullback φ φ) → R_V :=
      fun z => e_RV.inv (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS R_B_obj
        (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (pullback φ φ) pbIso.hom z))
    have hf_inj : Function.Injective f_emb := by
      intro z₁ z₂ h
      have h1 : Stacks.AlgebraicGeometry.Space.pointsMap B S hS (pullback φ φ) pbIso.hom z₁ =
          Stacks.AlgebraicGeometry.Space.pointsMap B S hS (pullback φ φ) pbIso.hom z₂ :=
        (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS R_B_obj).injective (e_RV.inv.homeomorph.injective h)
      have h2 := congrArg (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj R_B_obj) pbIso.inv) h1
      simpa [← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply, pbIso.hom_inv_id, Stacks.AlgebraicGeometry.Space.pointsMap_id] using h2
    refine Set.Finite.of_finite_image (f := f_emb) (hfin.subset ?_) hf_inj.injOn
    rintro _ ⟨z, hz, rfl⟩
    let z' := Stacks.AlgebraicGeometry.Space.pointsMap B S hS (pullback φ φ) pbIso.hom z
    have hz' : Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj R_B_obj) (yoneda.map (repB_V.fst' φ) ≫ φ) z' =
        p.class B S hS X := by
      dsimp only [z']
      rw [← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply]
      have hcomp : pbIso.hom ≫ yoneda.map (repB_V.fst' φ) ≫ φ = pullback.fst φ φ ≫ φ := by
        rw [← Category.assoc]
        congr 1
        exact (repB_V.isPullback' φ).isoPullback_inv_fst
      rw [hcomp]
      exact hz
    obtain ⟨Ω, instΩ, i, j, hij⟩ := hpt_to_field (yoneda.map (repB_V.fst' φ) ≫ φ) z' hz'
    let r : R_V := f_emb z
    refine ⟨Ω, instΩ, i ≫ Spec.map (e_RV.inv.residueFieldMap _), j, ?_⟩
    have hres_inv : Spec.map (e_RV.inv.residueFieldMap (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS R_B_obj z')) ≫
        R_V.fromSpecResidueField r ≫ hφ_sch_et.rep.fst' φ_sch =
        (Q.obj R_B_obj).fromSpecResidueField (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS R_B_obj z') ≫
          Q.map (repB_V.fst' φ) := by
      rw [← Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
        Category.assoc, ← he_RV₁, Iso.inv_hom_id_assoc]
    have hyeq : yonedaEquiv (F := X) (yoneda.map (repB_V.fst' φ) ≫ φ) =
        F.map (Q.map (repB_V.fst' φ)).op (yonedaEquiv (F := F) φ_sch) := by
      have hφeq : yonedaEquiv (F := F) φ_sch = yonedaEquiv (F := X) φ := by
        simp [φ_sch]
      rw [hφeq]
      have h1 := φ.naturality_apply (repB_V.fst' φ).op (𝟙 V)
      change φ.app (op R_B_obj) (repB_V.fst' φ ≫ 𝟙 V) =
        F.map (Q.map (repB_V.fst' φ)).op (yonedaEquiv (F := X) φ) at h1
      rw [Category.comp_id] at h1
      change φ.app (op R_B_obj) (𝟙 R_B_obj ≫ repB_V.fst' φ) = _
      rw [Category.id_comp]
      exact h1
    rw [← hij, hyeq, ← F.map_comp_apply, ← op_comp]
    congr 2
    simp only [Category.assoc]
    rw [hres_inv]

/-- Pure-Mathlib bridge to Stacks Tag 086U: any fppf sheaf on `Scheme.{u}` with representable
diagonal, an étale surjective atlas `a₀ : h_{U₀} ⟶ F`, and finite fibres for every affine étale
chart and its self-intersection admits a representable open immersion `a : h_U ⟶ F` whose image
meets every nonempty open subset of `U₀`. -/
public theorem exists_dense_open_scheme_of_etaleAtlas_finite_fibres
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hF_diag : yoneda.relativelyRepresentable (Limits.diag F))
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (hfin_chart : ∀ (V : Scheme.{u}) [IsAffine V] (φ : yoneda.obj V ⟶ F)
      (_hφ : MorphismProperty.presheaf @Etale φ) (K : Type u) [Field K]
      (x : F.obj (op (Spec (.of K)))),
      {v : V | ∃ (Ω : Type u) (_ : Field Ω) (i : Spec (.of Ω) ⟶ Spec (V.residueField v))
        (j : Spec (.of Ω) ⟶ Spec (.of K)),
        F.map (i ≫ V.fromSpecResidueField v).op (yonedaEquiv φ) = F.map j.op x}.Finite)
    (hfin_rel : ∀ (V : Scheme.{u}) [IsAffine V] (φ : yoneda.obj V ⟶ F)
      (hφ : MorphismProperty.presheaf @Etale φ) (K : Type u) [Field K]
      (x : F.obj (op (Spec (.of K)))),
      {r : hφ.rep.pullback φ | ∃ (Ω : Type u) (_ : Field Ω)
        (i : Spec (.of Ω) ⟶ Spec ((hφ.rep.pullback φ).residueField r))
        (j : Spec (.of Ω) ⟶ Spec (.of K)),
        F.map (i ≫ (hφ.rep.pullback φ).fromSpecResidueField r ≫ hφ.rep.fst' φ).op (yonedaEquiv φ) =
          F.map j.op x}.Finite) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F),
      MorphismProperty.presheaf @IsOpenImmersion a ∧
      (∀ (O : U₀.Opens), (O : Set U₀).Nonempty →
        ∃ (u : U) (v : U₀), v ∈ O ∧
          ∃ (Ω : Type u) (_ : Field Ω) (i : Spec (.of Ω) ⟶ Spec (U.residueField u))
            (j : Spec (.of Ω) ⟶ Spec (U₀.residueField v)),
            F.map (i ≫ U.fromSpecResidueField u).op (yonedaEquiv a) =
              F.map (j ≫ U₀.fromSpecResidueField v).op (yonedaEquiv a₀)) := by
  classical
  let S : Scheme.{u} := ⊤_ Scheme.{u}
  let hr₀ := ha₀_et.rep
  let R₀ : Scheme.{u} := hr₀.pullback a₀
  have : Small.{u} ({S, U₀, R₀} : Set Scheme.{u}) :=
    let f : ULift.{u} (Fin 3) → ({S, U₀, R₀} : Set Scheme.{u}) := fun k =>
      match k.down with
      | 0 => ⟨S, by simp⟩
      | 1 => ⟨U₀, by simp⟩
      | 2 => ⟨R₀, by simp⟩
    small_of_surjective (f := f) (by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl
      · exact ⟨ULift.up 0, rfl⟩
      · exact ⟨ULift.up 1, rfl⟩
      · exact ⟨ULift.up 2, rfl⟩)
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({S, U₀, R₀} : Set Scheme.{u})
  have hS : B.Contains S := hB S (by simp)
  have hU₀ : B.Contains U₀ := hB U₀ (by simp)
  have hR₀ : B.Contains R₀ := hB R₀ (by simp)
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u := Q.op ⋙ F
  let U₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hU₀ (terminal.from U₀)
  let a₀_B : yoneda.obj U₀_B ⟶ X := (yonedaEquiv (F := X)).symm (yonedaEquiv (F := F) a₀)
  obtain ⟨hX_alg, ha₀_B_et_sp⟩ :=
    isAlgebraicSpace_restrict F hF_sheaf U₀ a₀ ha₀_et ha₀_surj B hS hU₀ hR₀
  have hX_dec : Stacks.AlgebraicGeometry.Space.IsDecentSpace B S hS X :=
    isDecentSpace_restrict F hF_diag U₀ a₀ ha₀_et ha₀_surj B hS hU₀ hX_alg hfin_chart hfin_rel
  obtain ⟨G, hGopen, hGrep, hGdense⟩ :=
    Stacks.AlgebraicGeometry.Space.exists_denseRange_isRepresentable_isOpenSubspace_of_isDecentSpace B S hS hX_alg hX_dec
  let V : Stacks.AlgebraicGeometry.BigFppfOver B S hS := G.toFunctor.reprX
  let eG : yoneda.obj V ≅ G.toFunctor := G.toFunctor.reprW
  let a_B : yoneda.obj V ⟶ X := eG.hom ≫ G.ι
  have ha_B_open : Stacks.AlgebraicGeometry.Space.IsOpenImmersion B S hS a_B := by
    have : (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) Q)).RespectsIso :=
      MorphismProperty.relative_respectsIso _
    exact MorphismProperty.RespectsIso.precomp _ eG.hom G.ι hGopen.2
  let U : Scheme.{u} := Q.obj V
  let a : yoneda.obj U ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) a_B)
  have hp₂_et : Etale (hr₀.snd a) := ha₀_et.property_snd a
  let rep_aB := ha_B_open.rep
  let W₀_B := rep_aB.pullback a₀_B
  let q₁_0 : W₀_B ⟶ V := rep_aB.fst' a₀_B
  let q₂_0 : W₀_B ⟶ U₀_B := rep_aB.snd a₀_B
  have hq₂_0_open : IsOpenImmersion (Q.map q₂_0) := ha_B_open.property_snd a₀_B
  have ha₀_sch_eq : (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) a₀_B) = a₀ := by
    apply yonedaEquiv.injective
    simp [a₀_B, yonedaEquiv]
  obtain ⟨e_W₀, he_W₀₁, _⟩ := pullback_iso_bigFppfOver F B hS a₀_B a_B
    (hr₀.fst' a) (hr₀.snd a)
    (by rw [ha₀_sch_eq]; exact hr₀.isPullback' a)
    q₂_0 q₁_0 (rep_aB.isPullback' a₀_B).flip
  have hp₁_open : IsOpenImmersion (hr₀.fst' a) := by
    rw [← he_W₀₁]
    exact inferInstance
  have ha_open : MorphismProperty.presheaf @IsOpenImmersion a :=
    presheaf_isOpenImmersion_of_etaleAtlas_pullback_open F hF_sheaf U₀ a₀ ha₀_et ha₀_surj U a hp₁_open
  refine ⟨U, a, ha_open, fun O hOne => ?_⟩
  let : TopologicalSpace (Stacks.AlgebraicGeometry.Space.points B S hS X) := Stacks.AlgebraicGeometry.Space.pointTopology B S hS X
  let : TopologicalSpace (Stacks.AlgebraicGeometry.Space.points B S hS (yoneda.obj U₀_B)) :=
    Stacks.AlgebraicGeometry.Space.pointTopology B S hS (yoneda.obj U₀_B)
  have ha₀_B_presheaf_et : (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf a₀_B :=
    (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS a₀_B).1 ha₀_B_et_sp
  have hO_pts_open : IsOpen ((Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B) ⁻¹' (O : Set U₀)) := by
    rw [Stacks.AlgebraicGeometry.Space.isOpen_pointTopology_yoneda_iff_isOpen_image]
    change IsOpen (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B ''
      (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B ⁻¹' (O : Set U₀)))
    rw [Set.image_preimage_eq _ (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B).surjective]
    exact O.isOpen
  have hImg_open : IsOpen (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj U₀_B) a₀_B ''
      ((Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B) ⁻¹' (O : Set U₀))) :=
    Stacks.AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a₀_B ha₀_B_presheaf_et _ hO_pts_open
  obtain ⟨v₀, hv₀⟩ := hOne
  have hImg_ne : (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj U₀_B) a₀_B ''
      ((Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B) ⁻¹' (O : Set U₀))).Nonempty :=
    ⟨_, ⟨(Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B).symm v₀, by simpa using hv₀, rfl⟩⟩
  obtain ⟨_, ⟨⟨y_pt, hy_O, hy_eq⟩, ⟨g, rfl⟩⟩⟩ := hGdense.inter_open_nonempty _ hImg_open hImg_ne
  let u_pt : Stacks.AlgebraicGeometry.Space.points B S hS (yoneda.obj V) :=
    Stacks.AlgebraicGeometry.Space.pointsMap B S hS G.toFunctor eG.inv g
  have hu_eq : Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj V) a_B u_pt =
      Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj U₀_B) a₀_B y_pt := by
    dsimp only [u_pt, a_B]
    rw [← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply, ← Category.assoc, eG.inv_hom_id, Category.id_comp]
    exact hy_eq.symm
  let u : U := Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS V u_pt
  let v : U₀ := Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B y_pt
  let pu_fvp : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj V) :=
    { carrier := U.residueField u
      contained := B.residueField_spec_contains V.left.property u
      toBase := terminal.from _
      value := mkOverHom (C := V) (U.fromSpecResidueField u) }
  let pv_fvp : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj U₀_B) :=
    { carrier := U₀.residueField v
      contained := B.residueField_spec_contains U₀_B.left.property v
      toBase := terminal.from _
      value := mkOverHom (C := U₀_B) (U₀.fromSpecResidueField v) }
  have hpu_eq : pu_fvp.class B S hS (yoneda.obj V) = u_pt := by
    apply (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS V).injective
    exact U.fromSpecResidueField_apply u _
  have hpv_eq : pv_fvp.class B S hS (yoneda.obj U₀_B) = y_pt := by
    apply (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B).injective
    exact U₀.fromSpecResidueField_apply v _
  rw [← hpu_eq, ← hpv_eq] at hu_eq
  obtain ⟨r, ⟨f₁, hf₁⟩, ⟨f₂, hf₂⟩⟩ :=
    (Stacks.AlgebraicGeometry.Space.FieldValuedPoint.class_eq_class_iff B S hS X _ _).1 hu_eq
  let f₁_sch : Spec (.of r.carrier) ⟶ Spec (U.residueField u) := Q.map f₁
  let f₂_sch : Spec (.of r.carrier) ⟶ Spec (U₀.residueField v) := Q.map f₂
  refine ⟨u, v, hy_O, r.carrier, r.field, f₁_sch, f₂_sch, ?_⟩
  have h1 : F.map f₁_sch.op (a_B.app (op pu_fvp.siteObject) pu_fvp.value) =
      F.map f₂_sch.op (a₀_B.app (op pv_fvp.siteObject) pv_fvp.value) := hf₁.trans hf₂.symm
  have hL : a_B.app (op pu_fvp.siteObject) pu_fvp.value =
      F.map (U.fromSpecResidueField u).op (yonedaEquiv (F := F) a) := by
    have haeq : yonedaEquiv (F := F) a = yonedaEquiv (F := X) a_B :=
      Equiv.apply_symm_apply _ _
    rw [haeq]
    have hnat := a_B.naturality_apply pu_fvp.value.op (𝟙 V)
    change a_B.app (op pu_fvp.siteObject) (pu_fvp.value ≫ 𝟙 V) =
      F.map (U.fromSpecResidueField u).op (yonedaEquiv (F := X) a_B) at hnat
    rw [Category.comp_id] at hnat
    exact hnat
  have hR : a₀_B.app (op pv_fvp.siteObject) pv_fvp.value =
      F.map (U₀.fromSpecResidueField v).op (yonedaEquiv (F := F) a₀) := by
    have ha₀eq : yonedaEquiv (F := F) a₀ = yonedaEquiv (F := X) a₀_B :=
      (Equiv.apply_symm_apply _ _).symm
    rw [ha₀eq]
    have hnat := a₀_B.naturality_apply pv_fvp.value.op (𝟙 U₀_B)
    change a₀_B.app (op pv_fvp.siteObject) (pv_fvp.value ≫ 𝟙 U₀_B) =
      F.map (U₀.fromSpecResidueField v).op (yonedaEquiv (F := X) a₀_B) at hnat
    rw [Category.comp_id] at hnat
    exact hnat
  have h1' : F.map f₁_sch.op (F.map (U.fromSpecResidueField u).op (yonedaEquiv (F := F) a)) =
      F.map f₂_sch.op (F.map (U₀.fromSpecResidueField v).op (yonedaEquiv (F := F) a₀)) := by
    rw [← hL, ← hR]
    exact h1
  rw [op_comp, op_comp, F.map_comp_apply, F.map_comp_apply]
  exact h1'

end HodgeAtoms.Stack
