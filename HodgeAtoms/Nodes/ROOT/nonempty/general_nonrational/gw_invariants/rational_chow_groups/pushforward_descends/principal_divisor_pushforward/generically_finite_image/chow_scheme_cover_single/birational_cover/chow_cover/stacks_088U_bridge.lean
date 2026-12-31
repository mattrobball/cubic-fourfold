module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.AlgebraicGeometry.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.presheaf_isOpenImmersion_of_etaleAtlas_pullback_open
import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEtaleDescent
import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import StacksFrontier.AlgebraicGeometry.Size.FiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.Category
import StacksFrontier.AlgebraicGeometry.Spaces.ChowBlowupDiagram088SFrom088U
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.Main
import StacksFrontier.AlgebraicGeometry.Spaces.ClopenLiftOverHenselianPair
import StacksFrontier.AlgebraicGeometry.Spaces.Coproduct
import StacksFrontier.AlgebraicGeometry.Spaces.EtalePushoutAlgebraic
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.AffineBaseSeparatedDescent
import StacksFrontier.AlgebraicGeometry.Spaces.PointTopologyEtaleOpen
import StacksFrontier.AlgebraicGeometry.Spaces.ProperGlobalFunctionsFiniteOverAffine
import StacksFrontier.AlgebraicGeometry.Spaces.SectionsMorphismToProjectiveSpace
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteSchemeCoverInduction
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteCriteria
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.NoetherianStage
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty

/-!
# Isolated bridge for Stacks Tag 088U (Chow's lemma for algebraic spaces over a field)

Imports `StacksFrontier` privately and exposes two pure-Mathlib theorems: a proper birational
scheme cover `p : X₀ ⟶ F` over `Spec K` for any separated finite-type algebraic space `F` over
`Spec K`, and a finite surjective scheme cover of any quasi-compact quasi-separated algebraic
space (Stacks Tag 09YC (1)).
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private noncomputable def mkOverHom {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS : B.Contains (⊤_ Scheme.{u})}
    {A C : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS}
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj A ⟶
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj C) : A ⟶ C :=
  Over.homMk (ObjectProperty.homMk f) (by ext; exact terminal.hom_ext _ _)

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
    let R₀_B : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS :=
      Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hR₀ (terminal.from (ha₀_et.rep.pullback a₀))
    let s_B : R₀_B ⟶ U₀_B := mkOverHom (ha₀_et.rep.fst' a₀)
    let t_B : R₀_B ⟶ U₀_B := mkOverHom (ha₀_et.rep.snd a₀)
    Stacks.AlgebraicGeometry.IsAlgebraicSpace B (⊤_ Scheme.{u}) hS X ∧
      Stacks.AlgebraicGeometry.Space.IsEtale B (⊤_ Scheme.{u}) hS a₀_B ∧
      Stacks.AlgebraicGeometry.Space.IsSurjective B (⊤_ Scheme.{u}) hS a₀_B ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf a₀_B ∧
      IsPullback (yoneda.map s_B) (yoneda.map t_B) a₀_B a₀_B := by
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
      exact congrArg (fun ν : yoneda.obj R₀ ⟶ F => ν.app (op (Q.obj T.unop)) (Q.map f)) hpb₀.w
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
    · intro c; ext T z; apply Q.map_injective
      change Q.map (mkOverHom (C := R₀_B) (hr₀.lift' _ _ _)) ≫ s₀ = Q.map (c.fst.app T z)
      rw [toScheme_mkOverHom]; exact hr₀.lift'_fst _ _ _
    · intro c; ext T z; apply Q.map_injective
      change Q.map (mkOverHom (C := R₀_B) (hr₀.lift' _ _ _)) ≫ t₀ = Q.map (c.snd.app T z)
      rw [toScheme_mkOverHom]; exact hr₀.lift'_snd _ _ _
    · intro c m hm1 hm2; ext T z; apply Q.map_injective; apply hr₀.hom_ext'
      · change Q.map (m.app T z) ≫ s₀ = Q.map (mkOverHom (C := R₀_B) (hr₀.lift' _ _ _)) ≫ s₀
        rw [toScheme_mkOverHom, hr₀.lift'_fst]
        have h1 := congrArg (fun ν : c.pt ⟶ yoneda.obj U₀_B => Q.map (ν.app T z)) hm1
        change Q.map (m.app T z ≫ s_B) = Q.map (c.fst.app T z) at h1
        rw [Q.map_comp] at h1; exact h1
      · change Q.map (m.app T z) ≫ t₀ = Q.map (mkOverHom (C := R₀_B) (hr₀.lift' _ _ _)) ≫ t₀
        rw [toScheme_mkOverHom, hr₀.lift'_snd]
        have h2 := congrArg (fun ν : c.pt ⟶ yoneda.obj U₀_B => Q.map (ν.app T z)) hm2
        change Q.map (m.app T z ≫ t_B) = Q.map (c.snd.app T z) at h2
        rw [Q.map_comp] at h2; exact h2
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
      rw [hpres_eq]; exact Precoverage.generate_mem_toGrothendieck ⟨E', rfl, hE'cov⟩
    let S_T : Sieve T.unop := (Sieve.overEquiv T.unop).symm (Sieve.generate E_pre.presieve₀)
    have hST_mem : S_T ∈ J T.unop := by
      change (Sieve.overEquiv T.unop) S_T ∈ B.topology T.unop.left; simpa [S_T] using hR_mem
    have hZ_sheaf := (isSheaf_iff_isSheaf_of_type J Z.obj).1 Z.property S_T hST_mem
    apply hZ_sheaf.isSeparatedFor (fun V k _ => Z.obj.map k.op (f₁.hom.app T x))
      (f₁.hom.app T x) (f₂.hom.app T x) (fun _ _ _ => rfl)
    intro V k hk
    change (Sieve.generate E_pre.presieve₀).arrows k.left at hk
    obtain ⟨W', u', g', hg', hu'⟩ := hk
    cases hg' with
    | mk i =>
        let t := i.down
        let w : Q.obj V ⟶ U₀ := u'.hom ≫ (W_t t).ι ≫ p₁
        have hlift : a₀_B.app (op V) (mkOverHom w) = X.map k.op x := by
          rw [ha₀_B_app V (mkOverHom w), toScheme_mkOverHom]
          have h1 : a₀.app (op (Q.obj V)) w =
              (yoneda.map (u'.hom ≫ (W_t t).ι) ≫ yoneda.map p₁ ≫ a₀).app (op (Q.obj V)) (𝟙 (Q.obj V)) := by
            simp [w]
          rw [h1, hr₀.isPullback' fx |>.w]
          have h2 : (yoneda.map (u'.hom ≫ (W_t t).ι) ≫ yoneda.map p₂ ≫ fx).app (op (Q.obj V)) (𝟙 (Q.obj V)) =
              fx.app (op (Q.obj V)) (Q.map k) := by
            have hk_eq : Q.map k = u'.hom ≫ (W_t t).ι ≫ p₂ :=
              (congrArg B.inclusion.map hu').symm
            simp [hk_eq, Category.assoc]
          rw [h2]
          have hnat := fx.naturality_apply (Q.map k).op (𝟙 (Q.obj T.unop))
          change fx.app (op (Q.obj V)) (Q.map k ≫ 𝟙 _) =
            F.map (Q.map k).op (fx.app (op (Q.obj T.unop)) (𝟙 _)) at hnat
          rw [Category.comp_id] at hnat
          simp [fx, yonedaEquiv, X]
        have hf12 : f₁.hom.app (op V) (a₀_B.app (op V) (mkOverHom w)) =
            f₂.hom.app (op V) (a₀_B.app (op V) (mkOverHom w)) :=
          congrArg (fun ν : Y_sh ⟶ Z => ν.hom.app (op V) (mkOverHom w)) hf
        rw [hlift] at hf12
        exact (f₂.hom.naturality_apply k.op x).symm.trans (hf12.symm.trans (f₁.hom.naturality_apply k.op x))
  have hs_et_B : Stacks.AlgebraicGeometry.Space.IsEtale B S hS s_sh.hom := by
    refine (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS (yoneda.map s_B)).2 ?_
    exact (Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_iff B S hS Etale.etale_isStableUnderBaseChange s_B).2 hs₀_et
  have ht_et_B : Stacks.AlgebraicGeometry.Space.IsEtale B S hS t_sh.hom := by
    refine (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS (yoneda.map t_B)).2 ?_
    exact (Stacks.AlgebraicGeometry.Space.presheaf_yoneda_map_iff B S hS Etale.etale_isStableUnderBaseChange t_B).2 ht₀_et
  obtain ⟨hX_alg, ha₀_B_et_sp, ha₀_B_surj_sp⟩ :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_of_isPullback_of_isEtale B S hS
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U₀_B)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS R₀_B) hpb_sh hs_et_B ht_et_B
  have ha₀_B_et_pre : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf a₀_B :=
    (Stacks.AlgebraicGeometry.Space.isEtale_iff_presheaf_of_yoneda B S hS a₀_B).1 ha₀_B_et_sp
  exact ⟨hX_alg, ha₀_B_et_sp, ha₀_B_surj_sp, ha₀_B_et_pre, hpb_presheaf⟩

private theorem pullback_iso_bigFppfOver
    (F : Scheme.{u}ᵒᵖ ⥤ Type u) (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u}))
    {A C : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS}
    (φ : yoneda.obj A ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)
    (ψ : yoneda.obj C ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)
    {P : Scheme.{u}} (p₁ : P ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj A)
    (p₂ : P ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj C)
    (hP : IsPullback (yoneda.map p₁) (yoneda.map p₂)
      ((yonedaEquiv (F := F)).symm (yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) φ))
      ((yonedaEquiv (F := F)).symm (yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) ψ)))
    [Etale p₂]
    {P_B : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS} (q₁ : P_B ⟶ A) (q₂ : P_B ⟶ C)
    (hP_B : IsPullback (yoneda.map q₁) (yoneda.map q₂) φ ψ) :
    ∃ e : P ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj P_B,
      e.hom ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map q₁ = p₁ ∧
      e.hom ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map q₂ = p₂ := by
  classical
  let S := ⊤_ Scheme.{u}
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X := Q.op ⋙ F
  let φ_sch : yoneda.obj (Q.obj A) ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) φ)
  let ψ_sch : yoneda.obj (Q.obj C) ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) ψ)
  have hφ_app : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (f : T ⟶ A),
      φ.app (op T) f = φ_sch.app (op (Q.obj T)) (Q.map f) := by
    intro T f
    have hnat := φ.naturality_apply f.op (𝟙 A)
    have h1 : φ.app (op T) f = F.map (Q.map f).op (yonedaEquiv (F := X) φ) := by
      simpa [yonedaEquiv, X, Q] using hnat
    have h2 : φ_sch.app (op (Q.obj T)) (Q.map f) = F.map (Q.map f).op (yonedaEquiv (F := X) φ) := by
      simp [φ_sch, yonedaEquiv]
    rw [h1, h2]
  have hψ_app : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (f : T ⟶ C),
      ψ.app (op T) f = ψ_sch.app (op (Q.obj T)) (Q.map f) := by
    intro T f
    have hnat := ψ.naturality_apply f.op (𝟙 C)
    have h1 : ψ.app (op T) f = F.map (Q.map f).op (yonedaEquiv (F := X) ψ) := by
      simpa [yonedaEquiv, X, Q] using hnat
    have h2 : ψ_sch.app (op (Q.obj T)) (Q.map f) = F.map (Q.map f).op (yonedaEquiv (F := X) ψ) := by
      simp [ψ_sch, yonedaEquiv]
    rw [h1, h2]
  have hcomm_B : yoneda.map (Q.map q₁) ≫ φ_sch = yoneda.map (Q.map q₂) ≫ ψ_sch := by
    apply yonedaEquiv.injective
    have hw := congrArg (fun ν : yoneda.obj P_B ⟶ X => ν.app (op P_B) (𝟙 P_B)) hP_B.w
    change φ.app (op P_B) (𝟙 P_B ≫ q₁) = ψ.app (op P_B) (𝟙 P_B ≫ q₂) at hw
    rw [Category.id_comp, Category.id_comp, hφ_app, hψ_app] at hw
    simpa [yonedaEquiv] using hw
  let inv_mor : Q.obj P_B ⟶ P :=
    yoneda.preimage (hP.lift (yoneda.map (Q.map q₁)) (yoneda.map (Q.map q₂)) hcomm_B)
  have hinv₁ : inv_mor ≫ p₁ = Q.map q₁ := by
    apply yoneda.map_injective; rw [yoneda.map_comp, yoneda.map_preimage]; exact hP.lift_fst _ _ _
  have hinv₂ : inv_mor ≫ p₂ = Q.map q₂ := by
    apply yoneda.map_injective; rw [yoneda.map_comp, yoneda.map_preimage]; exact hP.lift_snd _ _ _
  let 𝒰 := P.affineCover
  have h𝒰_B : ∀ V : 𝒰.I₀, B.Contains (𝒰.X V) := by
    intro V
    have : IsAffine (𝒰.X V) := inferInstance
    have : CompactSpace (𝒰.X V) := inferInstance
    have : Etale (𝒰.f V ≫ p₂) := inferInstance
    exact lt_of_le_of_lt (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType (𝒰.f V ≫ p₂)) C.left.property
  have hlocal_ex : ∀ V : 𝒰.I₀, ∃ g : 𝒰.X V ⟶ Q.obj P_B,
      g ≫ Q.map q₁ = 𝒰.f V ≫ p₁ ∧ g ≫ Q.map q₂ = 𝒰.f V ≫ p₂ := by
    intro V
    let V_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS (h𝒰_B V) (terminal.from (𝒰.X V))
    let f₁ : V_B ⟶ A := mkOverHom (𝒰.f V ≫ p₁)
    let f₂ : V_B ⟶ C := mkOverHom (𝒰.f V ≫ p₂)
    have hf_comm : yoneda.map f₁ ≫ φ = yoneda.map f₂ ≫ ψ := by
      apply yonedaEquiv.injective
      change φ.app (op V_B) (𝟙 V_B ≫ f₁) = ψ.app (op V_B) (𝟙 V_B ≫ f₂)
      rw [Category.id_comp, Category.id_comp, hφ_app, hψ_app, toScheme_mkOverHom, toScheme_mkOverHom]
      exact congrArg (fun ν : yoneda.obj P ⟶ F => ν.app (op (𝒰.X V)) (𝒰.f V)) hP.w
    let g_B : V_B ⟶ P_B := yoneda.preimage (hP_B.lift (yoneda.map f₁) (yoneda.map f₂) hf_comm)
    refine ⟨Q.map g_B, ?_, ?_⟩
    · rw [← Q.map_comp]
      have h1 : g_B ≫ q₁ = f₁ := by
        apply yoneda.map_injective; rw [yoneda.map_comp, yoneda.map_preimage]; exact hP_B.lift_fst _ _ _
      rw [h1]; rfl
    · rw [← Q.map_comp]
      have h2 : g_B ≫ q₂ = f₂ := by
        apply yoneda.map_injective; rw [yoneda.map_comp, yoneda.map_preimage]; exact hP_B.lift_snd _ _ _
      rw [h2]; rfl
  choose localLift hlocal₁ hlocal₂ using hlocal_ex
  have hlocal_uniq : ∀ {W : Scheme.{u}} (hW : B.Contains W) (g₁ g₂ : W ⟶ Q.obj P_B),
      g₁ ≫ Q.map q₁ = g₂ ≫ Q.map q₁ → g₁ ≫ Q.map q₂ = g₂ ≫ Q.map q₂ → g₁ = g₂ := by
    intro W hW g₁ g₂ h1 h2
    let W_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hW (terminal.from W)
    have h : mkOverHom (A := W_B) (C := P_B) g₁ = mkOverHom (A := W_B) (C := P_B) g₂ := by
      apply yoneda.map_injective; apply hP_B.hom_ext
      · rw [← yoneda.map_comp, ← yoneda.map_comp]; congr 1; exact Q.map_injective h1
      · rw [← yoneda.map_comp, ← yoneda.map_comp]; congr 1; exact Q.map_injective h2
    exact congrArg Q.map h
  let hom_mor : P ⟶ Q.obj P_B := 𝒰.glueMorphisms localLift (fun i j => by
    let W := pullback (𝒰.f i) (𝒰.f j)
    apply W.affineCover.hom_ext; intro k
    have hU_B : B.Contains (W.affineCover.X k) := by
      have : IsAffine (W.affineCover.X k) := inferInstance
      have : CompactSpace (W.affineCover.X k) := inferInstance
      have : Etale (W.affineCover.f k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ p₂) := inferInstance
      exact lt_of_le_of_lt
        (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType
          (W.affineCover.f k ≫ pullback.fst (𝒰.f i) (𝒰.f j) ≫ 𝒰.f i ≫ p₂)) C.left.property
    apply hlocal_uniq hU_B
    · simp only [Category.assoc, hlocal₁]; rw [pullback.condition_assoc]
    · simp only [Category.assoc, hlocal₂]; rw [pullback.condition_assoc])
  have hhom₁ : hom_mor ≫ Q.map q₁ = p₁ := by apply 𝒰.hom_ext; intro V; simpa [hom_mor, 𝒰] using hlocal₁ V
  have hhom₂ : hom_mor ≫ Q.map q₂ = p₂ := by apply 𝒰.hom_ext; intro V; simpa [hom_mor, 𝒰] using hlocal₂ V
  have hhom_inv : hom_mor ≫ inv_mor = 𝟙 P := by
    apply yoneda.map_injective; apply hP.hom_ext
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hinv₁, ← yoneda.map_comp, hhom₁,
        yoneda.map_id, Category.id_comp]
    · rw [yoneda.map_comp, Category.assoc, ← yoneda.map_comp, hinv₂, ← yoneda.map_comp, hhom₂,
        yoneda.map_id, Category.id_comp]
  have hinv_hom : inv_mor ≫ hom_mor = 𝟙 (Q.obj P_B) := by
    apply hlocal_uniq P_B.left.property
    · rw [Category.assoc, hhom₁, hinv₁]; exact (Category.id_comp _).symm
    · rw [Category.assoc, hhom₂, hinv₂]; exact (Category.id_comp _).symm
  exact ⟨⟨hom_mor, inv_mor, hhom_inv, hinv_hom⟩, hhom₁, hhom₂⟩

/-- A property of morphisms of schemes that is stable under base change and satisfies fppf descent
holds for a morphism to a sheaf as soon as it holds after base change to an étale atlas. -/
private theorem presheaf_of_etaleAtlas_pullback
    (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (hdesc : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation))
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hF_diag : yoneda.relativelyRepresentable (Limits.diag F))
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (X₀ : Scheme.{u}) (p : yoneda.obj X₀ ⟶ F)
    (hp₁ : P (ha₀_et.rep.fst' p)) :
    P.presheaf p := by
  classical
  let hr₀ := ha₀_et.rep
  have hrep_p : yoneda.relativelyRepresentable p :=
    (Functor.relativelyRepresentable.diag_iff.1 hF_diag) p
  refine MorphismProperty.relative_of_snd hrep_p fun T g => ?_
  have : Etale (hr₀.snd g) := ha₀_et.property_snd g
  have : Surjective (hr₀.snd g) := ha₀_surj.property_snd g
  let M_TU := pullback (hrep_p.snd g) (hr₀.snd g)
  let N_TU := pullback (hr₀.fst' g) (hr₀.fst' p)
  have hMN_iso : ∃ e : M_TU ≅ N_TU,
      e.hom ≫ pullback.fst (hr₀.fst' g) (hr₀.fst' p) =
        pullback.snd (hrep_p.snd g) (hr₀.snd g) := by
    let pb_V := hrep_p.isPullback' g
    let pb_U := hr₀.isPullback' g
    let pb_VU := hr₀.isPullback' p
    let toN : M_TU ⟶ N_TU :=
      pullback.lift (pullback.snd (hrep_p.snd g) (hr₀.snd g))
        (hr₀.lift' (pullback.snd (hrep_p.snd g) (hr₀.snd g) ≫ hr₀.fst' g)
          (pullback.fst (hrep_p.snd g) (hr₀.snd g) ≫ hrep_p.fst' g) (by
            rw [yoneda.map_comp, Category.assoc, pb_U.w, ← Category.assoc, ← yoneda.map_comp,
              ← pullback.condition, yoneda.map_comp, Category.assoc, ← pb_V.w,
              ← Category.assoc, ← yoneda.map_comp]))
        (hr₀.lift'_fst _ _ _).symm
    let toM : N_TU ⟶ M_TU :=
      pullback.lift
        (hrep_p.lift' (pullback.snd (hr₀.fst' g) (hr₀.fst' p) ≫ hr₀.snd p)
          (pullback.fst (hr₀.fst' g) (hr₀.fst' p) ≫ hr₀.snd g) (by
            rw [yoneda.map_comp, Category.assoc, ← pb_VU.w, ← Category.assoc, ← yoneda.map_comp,
              ← pullback.condition, yoneda.map_comp, Category.assoc, pb_U.w,
              ← Category.assoc, ← yoneda.map_comp]))
        (pullback.fst (hr₀.fst' g) (hr₀.fst' p))
        (hrep_p.lift'_snd _ _ _)
    refine ⟨⟨toN, toM, ?_, ?_⟩, pullback.lift_fst _ _ _⟩
    · apply pullback.hom_ext
      · apply hrep_p.hom_ext'
        · simp only [toN, toM, Category.assoc, pullback.lift_fst_assoc, hrep_p.lift'_fst,
            pullback.lift_snd_assoc, hr₀.lift'_snd, Category.id_comp]
        · simp only [toN, toM, Category.assoc, pullback.lift_fst_assoc, hrep_p.lift'_snd,
            pullback.lift_fst, Category.id_comp, pullback.condition]
      · simp only [toN, toM, Category.assoc, pullback.lift_snd, pullback.lift_fst, Category.id_comp]
    · apply pullback.hom_ext
      · simp only [toN, toM, Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
      · apply hr₀.hom_ext'
        · simp only [toN, toM, Category.assoc, pullback.lift_snd_assoc, hr₀.lift'_fst,
            pullback.lift_snd, Category.id_comp, ← pullback.condition]
        · simp only [toN, toM, Category.assoc, pullback.lift_snd_assoc, hr₀.lift'_snd,
            pullback.lift_fst_assoc, hrep_p.lift'_fst, Category.id_comp]
  obtain ⟨eMN, heMN⟩ := hMN_iso
  have hpb_prop : P (pullback.snd (hrep_p.snd g) (hr₀.snd g)) := by
    rw [← heMN]
    exact (P.cancel_left_of_respectsIso eMN.hom _).2 (P.pullback_fst _ _ hp₁)
  exact hdesc.of_isPullback
    (IsPullback.of_hasPullback (hrep_p.snd g) (hr₀.snd g)).flip
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hpb_prop

private theorem presheaf_isProper_of_etaleAtlas_pullback_proper
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hF_diag : yoneda.relativelyRepresentable (Limits.diag F))
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (X₀ : Scheme.{u}) (p : yoneda.obj X₀ ⟶ F)
    (hp₁_proper : IsProper (ha₀_et.rep.fst' p)) :
    MorphismProperty.presheaf @IsProper p := by
  have hdesc_fppf : MorphismProperty.DescendsAlong (@IsProper : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
    have := Stacks.AlgebraicGeometry.isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
    exact (fun (P : MorphismProperty Scheme.{u})
        [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
        [IsZariskiLocalAtTarget P] =>
      (inferInstance : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)))
      @IsProper
  exact presheaf_of_etaleAtlas_pullback @IsProper hdesc_fppf F hF_diag U₀ a₀ ha₀_et ha₀_surj X₀ p
    hp₁_proper

private theorem isAbsolutelySeparated_yoneda_of_isAffine (C : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hZ : C.Contains (⊤_ Scheme.{u})) (V : Stacks.AlgebraicGeometry.BigFppfOver C (⊤_ Scheme.{u}) hZ)
    (hV : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C (⊤_ Scheme.{u}) hZ).obj V)) :
    Stacks.AlgebraicGeometry.Space.IsAbsolutelySeparated C (⊤_ Scheme.{u}) hZ hZ (yoneda.obj V) := by
  have hterm : IsTerminal (Over.mk (𝟙 (C.obj hZ))) := Over.mkIdTerminal
  have hterm' :=
    IsTerminal.isTerminalObj (yoneda (C := Stacks.AlgebraicGeometry.BigFppfOver C (⊤_ Scheme.{u}) hZ)) _ hterm
  have haffV : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C (⊤_ Scheme.{u}) hZ).obj
      ((Over.map (⟨terminal.from (⊤_ Scheme.{u})⟩ : C.obj hZ ⟶ C.obj hZ)).obj V)) := hV
  have haff0 : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme C (⊤_ Scheme.{u}) hZ).obj
      (Over.mk (𝟙 (C.obj hZ)))) := inferInstanceAs (IsAffine (⊤_ Scheme.{u}))
  have hm : Stacks.AlgebraicGeometry.Space.IsSeparated C (⊤_ Scheme.{u}) hZ (yoneda.map (hterm.from
      ((Over.map (⟨terminal.from (⊤_ Scheme.{u})⟩ : C.obj hZ ⟶ C.obj hZ)).obj V))) :=
    Stacks.AlgebraicGeometry.Space.isSeparated_yoneda_map_of_isAffine C (⊤_ Scheme.{u}) hZ _ haffV haff0
  have hiso := (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso
    (⟨terminal.from (⊤_ Scheme.{u})⟩ : C.obj hZ ⟶ C.obj hZ)).app V
  refine (Stacks.AlgebraicGeometry.Space.isSeparatedOver_iff_isSeparated_of_isTerminal C (⊤_ Scheme.{u}) hZ hterm'
    (hiso.hom ≫ yoneda.map (hterm.from
      ((Over.map (⟨terminal.from (⊤_ Scheme.{u})⟩ : C.obj hZ ⟶ C.obj hZ)).obj V)))).2 ?_
  exact Stacks.AlgebraicGeometry.Space.isSeparated_comp C (⊤_ Scheme.{u}) hZ _ _
    (Stacks.AlgebraicGeometry.Space.isSeparated_of_isIso C (⊤_ Scheme.{u}) hZ hiso.hom) hm

private theorem yonedaEquiv_comp_eq {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS : B.Contains (⊤_ Scheme.{u})}
    {F : Scheme.{u}ᵒᵖ ⥤ Type u} {A C : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS}
    (i_B : A ⟶ C)
    (p_B : yoneda.obj C ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)
    (j_B : yoneda.obj A ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)
    (h : yoneda.map i_B ≫ p_B = j_B) :
    yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map i_B) ≫
      (yonedaEquiv (F := F)).symm
        (yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) p_B) =
      (yonedaEquiv (F := F)).symm
        (yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) j_B) := by
  apply yonedaEquiv.injective
  have h1 : p_B.app (op A) (i_B ≫ 𝟙 C) =
      F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map i_B).op (p_B.app (op C) (𝟙 C)) :=
    p_B.naturality_apply i_B.op (𝟙 C)
  have h2 : p_B.app (op A) (𝟙 A ≫ i_B) = j_B.app (op A) (𝟙 A) :=
    congrArg (fun ν : yoneda.obj A ⟶ _ => ν.app (op A) (𝟙 A)) h
  rw [Category.comp_id] at h1
  rw [Category.id_comp] at h2
  simpa [yonedaEquiv] using h1.symm.trans h2

private theorem yonedaEquiv_comp_f_eq {K : Type u} [Field K]
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS : B.Contains (⊤_ Scheme.{u})}
    {hK : B.Contains (Spec (CommRingCat.of K))}
    {F : Scheme.{u}ᵒᵖ ⥤ Type u}
    (f_K : F ⟶ yoneda.obj (Spec (CommRingCat.of K)))
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F ⟶
      yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hK (terminal.from (Spec (CommRingCat.of K)))))
    (hf_app : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS)
        (x : F.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj T))),
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map (f.app (op T) x) =
        f_K.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj T)) x)
    {A : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS}
    (p_B : yoneda.obj A ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)
    (xK_B : A ⟶ Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hK (terminal.from (Spec (CommRingCat.of K))))
    (hxK : yoneda.map xK_B = p_B ≫ f) :
    (yonedaEquiv (F := F)).symm
        (yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F) p_B) ≫ f_K =
      yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map xK_B) := by
  apply yonedaEquiv.injective
  have h1 : yonedaEquiv (p_B ≫ f) = xK_B := by rw [← hxK]; simp [yonedaEquiv]
  have h2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map (f.app (op A) (p_B.app (op A) (𝟙 A))) =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map xK_B :=
    congrArg (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map h1
  rw [hf_app] at h2
  simpa [yonedaEquiv] using h2

private theorem chow088U_from_blowup
    {K : Type u} [Field K]
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (f_K : F ⟶ yoneda.obj (Spec (CommRingCat.of K)))
    (hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hF_diag : yoneda.relativelyRepresentable (Limits.diag F))
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (hU₀_qc : CompactSpace U₀)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hS : B.Contains (⊤_ Scheme.{u}))
    (hK : B.Contains (Spec (CommRingCat.of K)))
    (hU₀ : B.Contains U₀)
    (hX_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (⊤_ Scheme.{u}) hS ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F))
    (ha₀_B_surj_pre : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS)).presheaf
      ((yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)).symm
        (yonedaEquiv (F := F) a₀) :
        yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hU₀ (terminal.from U₀)) ⟶ _))
    (ha₀_B_et_pre : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS)).presheaf
      ((yonedaEquiv (F := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)).symm
        (yonedaEquiv (F := F) a₀) :
        yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hU₀ (terminal.from U₀)) ⟶ _))
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F ⟶
      yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hK (terminal.from (Spec (CommRingCat.of K)))))
    (hf_app : ∀ (T : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS)
        (x : F.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj T))),
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).map (f.app (op T) x) =
        f_K.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).obj T)) x)
    (hY_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B (⊤_ Scheme.{u}) hS
      (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hK (terminal.from (Spec (CommRingCat.of K))))))
    (hf_sep : Stacks.AlgebraicGeometry.Space.IsSeparated B (⊤_ Scheme.{u}) hS f)
    (hf_lft : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B (⊤_ Scheme.{u}) hS f)
    (U_sp : Stacks.AlgebraicGeometry.Space.OpenSubspaces B (⊤_ Scheme.{u}) hS
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F))
    (hU_dense : @DenseRange _
      (Stacks.AlgebraicGeometry.Space.pointTopology B (⊤_ Scheme.{u}) hS ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F)) _
      (Stacks.AlgebraicGeometry.Space.pointsMap B (⊤_ Scheme.{u}) hS U_sp.val.toFunctor U_sp.val.ι))
    (n : ℕ)
    (X' : Stacks.AlgebraicGeometry.AlgebraicSpaces B (⊤_ Scheme.{u}) hS)
    (π : X' ⟶ ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS).op ⋙ F, hX_alg⟩)
    (iP : X'.obj ⟶ pullback
      (terminal.from (yoneda.obj (Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hK (terminal.from (Spec (CommRingCat.of K))))))
      (terminal.from ((Over.post B.inclusion).op ⋙
        yoneda.obj (Over.mk (Stacks.AlgebraicGeometry.projectiveSpaceOver.over n (⊤_ Scheme.{u})).hom))))
    (hadm : Stacks.AlgebraicGeometry.Space.IsAdmissibleBlowup B (⊤_ Scheme.{u}) hS U_sp π)
    (himm : Stacks.AlgebraicGeometry.Space.IsImmersion B (⊤_ Scheme.{u}) hS iP) :
    ∃ (X₀ : Scheme.{u}) (xK : X₀ ⟶ Spec (CommRingCat.of K))
      (p : yoneda.obj X₀ ⟶ F)
      (U : Scheme.{u}) (i : U ⟶ X₀) (j : yoneda.obj U ⟶ F),
      p ≫ f_K = yoneda.map xK ∧
      IsSeparated xK ∧
      LocallyOfFiniteType xK ∧
      QuasiCompact xK ∧
      MorphismProperty.presheaf @IsProper p ∧
      IsOpenImmersion i ∧
      MorphismProperty.presheaf @IsOpenImmersion j ∧
      yoneda.map i ≫ p = j ∧
      (∀ (O : U₀.Opens), (O : Set U₀).Nonempty →
        ∃ (u : U) (v : U₀), v ∈ O ∧
          ∃ (Ω : Type u) (_ : Field Ω)
            (f₁ : Spec (.of Ω) ⟶ Spec (U.residueField u))
            (f₂ : Spec (.of Ω) ⟶ Spec (U₀.residueField v)),
            F.map (f₁ ≫ U.fromSpecResidueField u).op (yonedaEquiv j) =
              F.map (f₂ ≫ U₀.fromSpecResidueField v).op (yonedaEquiv a₀)) := by
  classical
  let S : Scheme.{u} := ⊤_ Scheme.{u}
  let K_sch : Scheme.{u} := Spec (CommRingCat.of K)
  let hr₀ := ha₀_et.rep
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u := Q.op ⋙ F
  let K_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hK (terminal.from K_sch)
  let U₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hU₀ (terminal.from U₀)
  let a₀_B : yoneda.obj U₀_B ⟶ X := (yonedaEquiv (F := X)).symm (yonedaEquiv (F := F) a₀)
  have hπ_proper : Stacks.AlgebraicGeometry.Space.IsProper B S hS π.hom :=
    Stacks.AlgebraicGeometry.Space.IsAdmissibleBlowup.isProper B S hS hadm
  -- Represent `pullback (terminal.from (yoneda.obj K_B)) (terminal.from (ℙⁿ_S))` by a site object `P_K`.
  let P_S : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.Space.projectiveSpaceOverSiteObject B S hS (Stacks.AlgebraicGeometry.Space.baseTerminal B S hS) n
  let PS_pre : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
    (Over.post B.inclusion).op ⋙ yoneda.obj (Over.mk (Stacks.AlgebraicGeometry.projectiveSpaceOver.over n S).hom)
  let ePS : PS_pre ≅ yoneda.obj P_S :=
    NatIso.ofComponents (fun T =>
      { hom := TypeCat.ofHom fun (g : (Over.post B.inclusion).obj T.unop ⟶
          Over.mk (Stacks.AlgebraicGeometry.projectiveSpaceOver.over n S).hom) => mkOverHom (A := T.unop) (C := P_S) g.left
        inv := TypeCat.ofHom fun (g : T.unop ⟶ P_S) =>
          Over.homMk (Q.map g) (terminal.hom_ext _ _)
        hom_inv_id := by ext g; apply Over.OverMorphism.ext; rfl
        inv_hom_id := by ext g; apply Q.map_injective; rfl })
      (fun {T₁ T₂} k => by ext g; apply Q.map_injective; rfl)
  let P_K : Stacks.AlgebraicGeometry.BigFppfOver B S hS := pullback (terminal.from K_B) (terminal.from P_S)
  have hPK_pb : IsPullback (yoneda.map (pullback.fst (terminal.from K_B) (terminal.from P_S)))
      (yoneda.map (pullback.snd (terminal.from K_B) (terminal.from P_S)))
      (terminal.from (yoneda.obj K_B)) (terminal.from (yoneda.obj P_S)) := by
    have hpb := (IsPullback.of_hasPullback (terminal.from K_B) (terminal.from P_S)).map yoneda
    have hterm : IsTerminal (yoneda.obj (⊤_ (Stacks.AlgebraicGeometry.BigFppfOver B S hS))) :=
      IsTerminal.isTerminalObj yoneda _ terminalIsTerminal
    let eTerm : yoneda.obj (⊤_ (Stacks.AlgebraicGeometry.BigFppfOver B S hS)) ≅ ⊤_ ((Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
      hterm.uniqueUpToIso terminalIsTerminal
    have h1 : yoneda.map (terminal.from K_B) ≫ eTerm.hom = terminal.from (yoneda.obj K_B) :=
      terminal.hom_ext _ _
    have h2 : yoneda.map (terminal.from P_S) ≫ eTerm.hom = terminal.from (yoneda.obj P_S) :=
      terminal.hom_ext _ _
    exact hpb.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eTerm
      (by simp) (by simp) (by simpa using h1) (by simpa using h2)
  let ePB_PS : pullback (terminal.from (yoneda.obj K_B)) (terminal.from PS_pre) ≅
      pullback (terminal.from (yoneda.obj K_B)) (terminal.from (yoneda.obj P_S)) :=
    asIso (pullback.map (terminal.from (yoneda.obj K_B)) (terminal.from PS_pre)
      (terminal.from (yoneda.obj K_B)) (terminal.from (yoneda.obj P_S))
      (𝟙 _) ePS.hom (𝟙 _) (by simp) (by exact terminal.hom_ext _ _))
  let ePK : pullback (terminal.from (yoneda.obj K_B)) (terminal.from PS_pre) ≅ yoneda.obj P_K :=
    ePB_PS ≪≫ hPK_pb.isoPullback.symm
  let iP' : X'.obj ⟶ yoneda.obj P_K := iP ≫ ePK.hom
  have hiP'_imm : Stacks.AlgebraicGeometry.Space.IsImmersion B S hS iP' :=
    Stacks.AlgebraicGeometry.Space.isImmersion_comp B S hS iP ePK.hom himm
      (Stacks.AlgebraicGeometry.Space.isImmersion_of_isOpenImmersion B S hS (Stacks.AlgebraicGeometry.Space.isOpenImmersion_of_isIso B S hS ePK.hom))
  -- Represent `X'.obj` by a site object `X₀_B` via `iP'.rep` on `𝟙 (yoneda.obj P_K)`.
  let rep_iP := hiP'_imm.rep
  let X₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := rep_iP.pullback (𝟙 (yoneda.obj P_K))
  let eX' : yoneda.obj X₀_B ≅ X'.obj :=
    (rep_iP.isPullback (𝟙 (yoneda.obj P_K))).isoPullback ≪≫
      asIso (pullback.fst iP' (𝟙 (yoneda.obj P_K)))
  have heX'_hom : eX'.hom = rep_iP.fst (𝟙 (yoneda.obj P_K)) := by
    simp [eX']
  let p_B : yoneda.obj X₀_B ⟶ X := eX'.hom ≫ π.hom
  have hp_B_proper : Stacks.AlgebraicGeometry.Space.IsProper B S hS p_B :=
    Stacks.AlgebraicGeometry.Space.isProper_comp B S hS (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS X₀_B) X'.property hX_alg
      eX'.hom π.hom (Stacks.AlgebraicGeometry.Space.isProper_of_isIso B S hS eX'.hom) hπ_proper
  let X₀ : Scheme.{u} := Q.obj X₀_B
  let p : yoneda.obj X₀ ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) p_B)
  let xK_B : X₀_B ⟶ K_B := yoneda.preimage (p_B ≫ f)
  have hxK_B_map : yoneda.map xK_B = p_B ≫ f := yoneda.map_preimage _
  let xK : X₀ ⟶ K_sch := Q.map xK_B
  have hp_fK : p ≫ f_K = yoneda.map xK :=
    yonedaEquiv_comp_f_eq f_K f hf_app p_B xK_B hxK_B_map
  have hxK_sep : IsSeparated xK := by
    have hsep_B : Stacks.AlgebraicGeometry.Space.IsSeparated B S hS (yoneda.map xK_B) := by
      rw [hxK_B_map]
      exact Stacks.AlgebraicGeometry.Space.isSeparated_comp B S hS p_B f hp_B_proper.1 hf_sep
    exact (Stacks.AlgebraicGeometry.Space.isSeparated_yoneda_map_iff B S hS xK_B).1 hsep_B
  have hxK_lft : LocallyOfFiniteType xK := by
    have hlft_B : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS (yoneda.map xK_B) := by
      rw [hxK_B_map]
      exact Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_comp B S hS (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS X₀_B) hX_alg hY_alg
        p_B f hp_B_proper.2.1.1 hf_lft
    exact (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_yoneda_map_iff B S hS xK_B).1 hlft_B
  -- Upgrade `hp_B_proper` to global `MorphismProperty.presheaf @IsProper p`, and deduce `QuasiCompact xK`.
  let rep_a₀ := ha₀_B_et_pre.rep
  let W_p : Stacks.AlgebraicGeometry.BigFppfOver B S hS := rep_a₀.pullback p_B
  let q₁_p : W_p ⟶ U₀_B := rep_a₀.fst' p_B
  let q₂_p : W_p ⟶ X₀_B := rep_a₀.snd p_B
  have hpb_pB : IsPullback (yoneda.map q₁_p) (yoneda.map q₂_p) a₀_B p_B :=
    rep_a₀.isPullback' p_B
  have hq₁_proper_B : Stacks.AlgebraicGeometry.Space.IsProper B S hS (yoneda.map q₁_p) :=
    Stacks.AlgebraicGeometry.Space.isProper_of_isPullback_presheaf B S hS
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS W_p) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS X₀_B)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U₀_B) hX_alg hpb_pB.flip hp_B_proper
  have hq₁_proper : IsProper (Q.map q₁_p) :=
    (Stacks.AlgebraicGeometry.Space.isProper_yoneda_map_iff B S hS q₁_p).1 hq₁_proper_B
  have hxK_qc : QuasiCompact xK := by
    have : CompactSpace (Q.obj U₀_B) := hU₀_qc
    have : CompactSpace (Q.obj W_p) := QuasiCompact.compactSpace_of_compactSpace (Q.map q₁_p)
    have hq₂_surj : Surjective (Q.map q₂_p) := ha₀_B_surj_pre.property_snd p_B
    have : CompactSpace X₀ := isCompact_univ_iff.mp (by
      rw [← Set.range_eq_univ.2 hq₂_surj.surj]
      exact isCompact_range (Q.map q₂_p).continuous)
    exact quasiCompact_of_compactSpace xK
  have hp_presheaf_proper : MorphismProperty.presheaf @IsProper p := by
    have ha₀_sch_eq : (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) a₀_B) = a₀ := by
      apply yonedaEquiv.injective; simp [a₀_B, yonedaEquiv]
    have : Etale (hr₀.snd p) := ha₀_et.property_snd p
    obtain ⟨e_Wp, he_Wp₁, _⟩ := pullback_iso_bigFppfOver F B hS a₀_B p_B
      (hr₀.fst' p) (hr₀.snd p)
      (by rw [ha₀_sch_eq]; exact hr₀.isPullback' p)
      q₁_p q₂_p hpb_pB
    have hp₁_proper : IsProper (hr₀.fst' p) := by
      rw [← he_Wp₁]; exact inferInstance
    exact presheaf_isProper_of_etaleAtlas_pullback_proper F hF_diag U₀ a₀ ha₀_et ha₀_surj X₀ p hp₁_proper
  -- Build the section `sU : U_sp ⟶ X'` over `U_sp` (same as `ChowBlowupDiagram088SFrom088U`).
  obtain ⟨Zc, _hZcfp, hZcdisj, hZcbl⟩ := hadm
  let OZ := Stacks.AlgebraicGeometry.Space.openComplementOfClosedSubspace B S hS ⟨X, hX_alg⟩ Zc
  have hUOZ : U_sp.val ≤ OZ.val := by
    refine Stacks.AlgebraicGeometry.Space.le_of_range_pointsMap_ι_subset B S hS OZ.property ?_
    change Stacks.AlgebraicGeometry.Space.subspacePointSet B S hS X U_sp.val ⊆ Stacks.AlgebraicGeometry.Space.subspacePointSet B S hS X OZ.val
    rw [Stacks.AlgebraicGeometry.Space.subspacePointSet_openComplement B S hS ⟨X, hX_alg⟩ Zc]
    exact Set.disjoint_left.1 hZcdisj
  have hiso_OZ : IsIso (OZ.val.fromPreimage π.hom) :=
    Stacks.AlgebraicGeometry.Space.isIso_fromPreimage_openComplement hZcbl
  have hrangeU : Subfunctor.range U_sp.val.ι ≤ OZ.val := by
    rw [Subfunctor.range_ι]; exact hUOZ
  let s₀ : U_sp.val.toFunctor ⟶ OZ.val.toFunctor := Subfunctor.lift U_sp.val.ι hrangeU
  have hs₀ι : s₀ ≫ OZ.val.ι = U_sp.val.ι := Subfunctor.lift_ι _ _
  have hs₀open : Stacks.AlgebraicGeometry.Space.IsOpenImmersion B S hS s₀ := by
    refine Stacks.AlgebraicGeometry.Space.isOpenImmersion_of_comp_mono B S hS s₀ OZ.val.ι ?_
    rw [hs₀ι]; exact U_sp.property.2
  have hpreopen : Stacks.AlgebraicGeometry.Space.IsOpenSubspace B S hS (OZ.val.preimage π.hom) :=
    Stacks.AlgebraicGeometry.Space.isOpenSubspace_preimage B S hS π.hom OZ.val hX_alg X'.property OZ.property
  let sU : U_sp.val.toFunctor ⟶ X'.obj :=
    s₀ ≫ inv (OZ.val.fromPreimage π.hom) ≫ (OZ.val.preimage π.hom).ι
  have hsUπ : sU ≫ π.hom = U_sp.val.ι := by
    dsimp only [sU]
    rw [Category.assoc, Category.assoc, ← Subfunctor.fromPreimage_ι OZ.val π.hom,
      IsIso.inv_hom_id_assoc, hs₀ι]
  have hsU_open : Stacks.AlgebraicGeometry.Space.IsOpenImmersion B S hS sU :=
    Stacks.AlgebraicGeometry.Space.isOpenImmersion_comp B S hS s₀ _ hs₀open
      (Stacks.AlgebraicGeometry.Space.isOpenImmersion_comp B S hS _ _ (Stacks.AlgebraicGeometry.Space.isOpenImmersion_of_isIso B S hS _) hpreopen.2)
  let sU' : U_sp.val.toFunctor ⟶ yoneda.obj X₀_B := sU ≫ eX'.inv
  have hsU'_open : Stacks.AlgebraicGeometry.Space.IsOpenImmersion B S hS sU' :=
    Stacks.AlgebraicGeometry.Space.isOpenImmersion_comp B S hS sU eX'.inv hsU_open
      (Stacks.AlgebraicGeometry.Space.isOpenImmersion_of_isIso B S hS eX'.inv)
  -- Represent `U_sp` by a site object `U_B` via `sU'.rep` on `𝟙 (yoneda.obj X₀_B)`.
  let rep_sU := hsU'_open.rep
  let U_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := rep_sU.pullback (𝟙 (yoneda.obj X₀_B))
  let i_B : U_B ⟶ X₀_B := rep_sU.snd (𝟙 (yoneda.obj X₀_B))
  have hi_B_open : IsOpenImmersion (Q.map i_B) := hsU'_open.property_snd (𝟙 (yoneda.obj X₀_B))
  let eU : yoneda.obj U_B ≅ U_sp.val.toFunctor :=
    (rep_sU.isPullback (𝟙 (yoneda.obj X₀_B))).isoPullback ≪≫
      asIso (pullback.fst sU' (𝟙 (yoneda.obj X₀_B)))
  have heU_i : eU.hom ≫ sU' = yoneda.map i_B := by
    have hw := (rep_sU.isPullback (𝟙 (yoneda.obj X₀_B))).w
    simpa [eU, i_B] using hw
  let j_B : yoneda.obj U_B ⟶ X := eU.hom ≫ U_sp.val.ι
  have hj_B_eq : yoneda.map i_B ≫ p_B = j_B := by
    calc yoneda.map i_B ≫ p_B
        = eU.hom ≫ sU' ≫ eX'.hom ≫ π.hom := by rw [← heU_i, Category.assoc]
      _ = eU.hom ≫ sU ≫ (eX'.inv ≫ eX'.hom) ≫ π.hom := by simp only [sU', Category.assoc]
      _ = eU.hom ≫ sU ≫ π.hom := by rw [Iso.inv_hom_id, Category.id_comp]
      _ = j_B := by rw [hsUπ]
  have hj_B_open : Stacks.AlgebraicGeometry.Space.IsOpenImmersion B S hS j_B :=
    Stacks.AlgebraicGeometry.Space.isOpenImmersion_comp B S hS eU.hom U_sp.val.ι
      (Stacks.AlgebraicGeometry.Space.isOpenImmersion_of_isIso B S hS eU.hom) U_sp.property.2
  let U : Scheme.{u} := Q.obj U_B
  let i : U ⟶ X₀ := Q.map i_B
  let j : yoneda.obj U ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) j_B)
  have hij : yoneda.map i ≫ p = j := yonedaEquiv_comp_eq i_B p_B j_B hj_B_eq
  -- Upgrade `hj_B_open` to global `MorphismProperty.presheaf @IsOpenImmersion j`.
  have hj_open : MorphismProperty.presheaf @IsOpenImmersion j := by
    have : Etale (hr₀.snd j) := ha₀_et.property_snd j
    let rep_jB := hj_B_open.rep
    let W₀_B := rep_jB.pullback a₀_B
    let q₁_0 : W₀_B ⟶ U_B := rep_jB.fst' a₀_B
    let q₂_0 : W₀_B ⟶ U₀_B := rep_jB.snd a₀_B
    have hq₂_0_open : IsOpenImmersion (Q.map q₂_0) := hj_B_open.property_snd a₀_B
    have ha₀_sch_eq : (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) a₀_B) = a₀ := by
      apply yonedaEquiv.injective; simp [a₀_B, yonedaEquiv]
    obtain ⟨e_W₀, he_W₀₁, _⟩ := pullback_iso_bigFppfOver F B hS a₀_B j_B
      (hr₀.fst' j) (hr₀.snd j)
      (by rw [ha₀_sch_eq]; exact hr₀.isPullback' j)
      q₂_0 q₁_0 (rep_jB.isPullback' a₀_B).flip
    have hp₁_open : IsOpenImmersion (hr₀.fst' j) := by
      rw [← he_W₀₁]; exact inferInstance
    exact presheaf_isOpenImmersion_of_etaleAtlas_pullback_open F hF_sheaf U₀ a₀ ha₀_et ha₀_surj U j hp₁_open
  refine ⟨X₀, xK, p, U, i, j, hp_fK, hxK_sep, hxK_lft, hxK_qc, hp_presheaf_proper,
    hi_B_open, hj_open, hij, fun O hOne => ?_⟩
  -- Dense-open witness: exact same point-set argument as `stacks_086U_bridge.lean`.
  let : TopologicalSpace (Stacks.AlgebraicGeometry.Space.points B S hS X) := Stacks.AlgebraicGeometry.Space.pointTopology B S hS X
  let : TopologicalSpace (Stacks.AlgebraicGeometry.Space.points B S hS (yoneda.obj U₀_B)) :=
    Stacks.AlgebraicGeometry.Space.pointTopology B S hS (yoneda.obj U₀_B)
  have hO_pts_open : IsOpen ((Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B) ⁻¹' (O : Set U₀)) := by
    rw [Stacks.AlgebraicGeometry.Space.isOpen_pointTopology_yoneda_iff_isOpen_image]
    change IsOpen (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B ''
      (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B ⁻¹' (O : Set U₀)))
    rw [Set.image_preimage_eq _ (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B).surjective]
    exact O.isOpen
  have hImg_open : IsOpen (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj U₀_B) a₀_B ''
      ((Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B) ⁻¹' (O : Set U₀))) :=
    Stacks.AlgebraicGeometry.Space.isOpenMap_pointsMap_of_presheafEtale B S hS a₀_B ha₀_B_et_pre _ hO_pts_open
  obtain ⟨v₀, hv₀⟩ := hOne
  have hImg_ne : (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj U₀_B) a₀_B ''
      ((Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B) ⁻¹' (O : Set U₀))).Nonempty :=
    ⟨_, ⟨(Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B).symm v₀, by simpa using hv₀, rfl⟩⟩
  obtain ⟨_, ⟨⟨y_pt, hy_O, hy_eq⟩, ⟨g, rfl⟩⟩⟩ := hU_dense.inter_open_nonempty _ hImg_open hImg_ne
  let u_pt : Stacks.AlgebraicGeometry.Space.points B S hS (yoneda.obj U_B) :=
    Stacks.AlgebraicGeometry.Space.pointsMap B S hS U_sp.val.toFunctor eU.inv g
  have hu_eq : Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj U_B) j_B u_pt =
      Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj U₀_B) a₀_B y_pt := by
    dsimp only [u_pt, j_B]
    rw [← Stacks.AlgebraicGeometry.Space.pointsMap_comp_apply, ← Category.assoc, eU.inv_hom_id, Category.id_comp]
    exact hy_eq.symm
  let u : U := Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U_B u_pt
  let v : U₀ := Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U₀_B y_pt
  let pu_fvp : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj U_B) :=
    { carrier := U.residueField u
      contained := B.residueField_spec_contains U_B.left.property u
      toBase := terminal.from _
      value := mkOverHom (C := U_B) (U.fromSpecResidueField u) }
  let pv_fvp : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj U₀_B) :=
    { carrier := U₀.residueField v
      contained := B.residueField_spec_contains U₀_B.left.property v
      toBase := terminal.from _
      value := mkOverHom (C := U₀_B) (U₀.fromSpecResidueField v) }
  have hpu_eq : pu_fvp.class B S hS (yoneda.obj U_B) = u_pt := by
    apply (Stacks.AlgebraicGeometry.Space.pointsEquivScheme B S hS U_B).injective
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
  have h1 : F.map f₁_sch.op (j_B.app (op pu_fvp.siteObject) pu_fvp.value) =
      F.map f₂_sch.op (a₀_B.app (op pv_fvp.siteObject) pv_fvp.value) := hf₁.trans hf₂.symm
  have hL : j_B.app (op pu_fvp.siteObject) pu_fvp.value =
      F.map (U.fromSpecResidueField u).op (yonedaEquiv (F := F) j) := by
    have hjeq : yonedaEquiv (F := F) j = yonedaEquiv (F := X) j_B := Equiv.apply_symm_apply _ _
    rw [hjeq]
    have hnat := j_B.naturality_apply pu_fvp.value.op (𝟙 U_B)
    change j_B.app (op pu_fvp.siteObject) (pu_fvp.value ≫ 𝟙 U_B) =
      F.map (U.fromSpecResidueField u).op (yonedaEquiv (F := X) j_B) at hnat
    rw [Category.comp_id] at hnat; exact hnat
  have hR : a₀_B.app (op pv_fvp.siteObject) pv_fvp.value =
      F.map (U₀.fromSpecResidueField v).op (yonedaEquiv (F := F) a₀) := by
    have ha₀eq : yonedaEquiv (F := F) a₀ = yonedaEquiv (F := X) a₀_B := (Equiv.apply_symm_apply _ _).symm
    rw [ha₀eq]
    have hnat := a₀_B.naturality_apply pv_fvp.value.op (𝟙 U₀_B)
    change a₀_B.app (op pv_fvp.siteObject) (pv_fvp.value ≫ 𝟙 U₀_B) =
      F.map (U₀.fromSpecResidueField v).op (yonedaEquiv (F := X) a₀_B) at hnat
    rw [Category.comp_id] at hnat; exact hnat
  have h1' : F.map f₁_sch.op (F.map (U.fromSpecResidueField u).op (yonedaEquiv (F := F) j)) =
      F.map f₂_sch.op (F.map (U₀.fromSpecResidueField v).op (yonedaEquiv (F := F) a₀)) := by
    rw [← hL, ← hR]; exact h1
  rw [op_comp, op_comp, F.map_comp_apply, F.map_comp_apply]
  exact h1'


/-- **Pure-Mathlib bridge to Stacks Tag 088U (Chow's lemma for algebraic spaces over a field).**

Given an algebraic space `F` separated and of finite type over `Spec K` (witnessed by a
quasi-compact étale surjective atlas `a₀ : h_{U₀} ⟶ F` with `U₀ ⟶ Spec K` locally of finite type),
produces a separated finite-type scheme `X₀` over `Spec K`, a representable proper morphism
`p : h_{X₀} ⟶ F` over `Spec K`, and an open subscheme `i : U ⟶ X₀` whose composition `j = i ≫ p`
is a representable open immersion `h_U ⟶ F` meeting every nonempty open of `U₀`. -/
public theorem exists_proper_birational_scheme_cover_over_field
    {K : Type u} [Field K]
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (f_K : F ⟶ yoneda.obj (Spec (CommRingCat.of K)))
    (hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hF_diag : yoneda.relativelyRepresentable (Limits.diag F))
    (hF_sep : MorphismProperty.presheaf @IsClosedImmersion (pullback.diagonal f_K))
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (hU₀_qc : CompactSpace U₀)
    (hU₀_lft : LocallyOfFiniteType (yoneda.preimage (a₀ ≫ f_K))) :
    ∃ (X₀ : Scheme.{u}) (xK : X₀ ⟶ Spec (CommRingCat.of K))
      (p : yoneda.obj X₀ ⟶ F)
      (U : Scheme.{u}) (i : U ⟶ X₀) (j : yoneda.obj U ⟶ F),
      p ≫ f_K = yoneda.map xK ∧
      IsSeparated xK ∧
      LocallyOfFiniteType xK ∧
      QuasiCompact xK ∧
      MorphismProperty.presheaf @IsProper p ∧
      IsOpenImmersion i ∧
      MorphismProperty.presheaf @IsOpenImmersion j ∧
      yoneda.map i ≫ p = j ∧
      (∀ (O : U₀.Opens), (O : Set U₀).Nonempty →
        ∃ (u : U) (v : U₀), v ∈ O ∧
          ∃ (Ω : Type u) (_ : Field Ω)
            (f₁ : Spec (.of Ω) ⟶ Spec (U.residueField u))
            (f₂ : Spec (.of Ω) ⟶ Spec (U₀.residueField v)),
            F.map (f₁ ≫ U.fromSpecResidueField u).op (yonedaEquiv j) =
              F.map (f₂ ≫ U₀.fromSpecResidueField v).op (yonedaEquiv a₀)) := by
  classical
  let S : Scheme.{u} := ⊤_ Scheme.{u}
  let K_sch : Scheme.{u} := Spec (CommRingCat.of K)
  let hr₀ := ha₀_et.rep
  let R₀ : Scheme.{u} := hr₀.pullback a₀
  have : Small.{u} ({S, K_sch, U₀, R₀} : Set Scheme.{u}) :=
    let g : ULift.{u} (Fin 4) → ({S, K_sch, U₀, R₀} : Set Scheme.{u}) := fun k =>
      match k.down with
      | 0 => ⟨S, by simp⟩
      | 1 => ⟨K_sch, by simp⟩
      | 2 => ⟨U₀, by simp⟩
      | 3 => ⟨R₀, by simp⟩
    small_of_surjective (f := g) (by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨ULift.up 0, rfl⟩
      · exact ⟨ULift.up 1, rfl⟩
      · exact ⟨ULift.up 2, rfl⟩
      · exact ⟨ULift.up 3, rfl⟩)
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({S, K_sch, U₀, R₀} : Set Scheme.{u})
  have hS : B.Contains S := hB S (by simp)
  have hK : B.Contains K_sch := hB K_sch (by simp)
  have hU₀ : B.Contains U₀ := hB U₀ (by simp)
  have hR₀ : B.Contains R₀ := hB R₀ (by simp)
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u := Q.op ⋙ F
  let K_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hK (terminal.from K_sch)
  let U₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hU₀ (terminal.from U₀)
  let R₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hR₀ (terminal.from R₀)
  let s_B : R₀_B ⟶ U₀_B := mkOverHom (hr₀.fst' a₀)
  let t_B : R₀_B ⟶ U₀_B := mkOverHom (hr₀.snd a₀)
  let a₀_B : yoneda.obj U₀_B ⟶ X := (yonedaEquiv (F := X)).symm (yonedaEquiv (F := F) a₀)
  obtain ⟨hX_alg, ha₀_B_et_sp, ha₀_B_surj_sp, ha₀_B_et_pre, hpb_R₀⟩ :=
    isAlgebraicSpace_restrict F hF_sheaf U₀ a₀ ha₀_et ha₀_surj B hS hU₀ hR₀
  have ha₀_B_surj_pre :
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q).presheaf a₀_B := by
    refine MorphismProperty.relative_of_snd ha₀_B_et_pre.rep fun T g => ?_
    let g_sch : yoneda.obj (Q.obj T) ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) g)
    have : Etale (hr₀.snd g_sch) := ha₀_et.property_snd g_sch
    have : Surjective (hr₀.snd g_sch) := ha₀_surj.property_snd g_sch
    obtain ⟨e, _, he2⟩ := pullback_iso_bigFppfOver F B hS a₀_B g
      (hr₀.fst' g_sch) (hr₀.snd g_sch) (by simpa [a₀_B, g_sch] using hr₀.isPullback' g_sch)
      (ha₀_B_et_pre.rep.fst' g) (ha₀_B_et_pre.rep.snd g) (ha₀_B_et_pre.rep.isPullback' g)
    change Surjective (Q.map (ha₀_B_et_pre.rep.snd g))
    have : Surjective (e.hom ≫ Q.map (ha₀_B_et_pre.rep.snd g)) := by rw [he2]; infer_instance
    exact (MorphismProperty.cancel_left_of_respectsIso @Surjective e.hom _).1 this
  -- Restrict `f_K : F ⟶ yoneda.obj K_sch` to `f : X ⟶ yoneda.obj K_B`.
  let f : X ⟶ yoneda.obj K_B :=
    { app := fun T => TypeCat.ofHom fun x => mkOverHom (C := K_B) (f_K.app (op (Q.obj T.unop)) x)
      naturality := fun {T₂ T₁} k => by
        ext x
        apply Q.map_injective
        exact f_K.naturality_apply (Q.map k.unop).op x }
  let u₀_K : U₀ ⟶ K_sch := yoneda.preimage (a₀ ≫ f_K)
  have hu₀_K_map : yoneda.map u₀_K = a₀ ≫ f_K := yoneda.map_preimage _
  let τ : U₀_B ⟶ K_B := mkOverHom u₀_K
  have ha₀_f : a₀_B ≫ f = yoneda.map τ := by
    apply yonedaEquiv.injective
    apply Q.map_injective
    have h1 : f_K.app (op U₀) (yonedaEquiv (F := F) a₀) = u₀_K := by
      have := congrArg (fun ν : yoneda.obj U₀ ⟶ yoneda.obj K_sch => ν.app (op U₀) (𝟙 U₀)) hu₀_K_map
      simpa [yonedaEquiv, Category.id_comp] using this.symm
    change Q.map (f.app (op U₀_B) (a₀_B.app (op U₀_B) (𝟙 U₀_B))) = Q.map (𝟙 U₀_B ≫ τ)
    rw [Category.id_comp]
    have ha0_id : a₀_B.app (op U₀_B) (𝟙 U₀_B) = yonedaEquiv (F := F) a₀ := by
      simp [a₀_B, yonedaEquiv]; rfl
    rw [ha0_id]
    exact h1
  -- Verify `hYsep`, `hYnoeth`, `hf_sep`, `hf_ft`.
  have hY_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS (yoneda.obj K_B) := Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS K_B
  have hYsep : Stacks.AlgebraicGeometry.Space.IsAbsolutelySeparated B S hS hS (yoneda.obj K_B) :=
    isAbsolutelySeparated_yoneda_of_isAffine B hS K_B (inferInstanceAs (IsAffine K_sch))
  have hYnoeth : Stacks.AlgebraicGeometry.Space.IsNoetherian B S hS hS (yoneda.obj K_B) := by
    have : IsAffine (Q.obj K_B) := inferInstanceAs (IsAffine K_sch)
    have : IsNoetherianRing Γ(Q.obj K_B, ⊤) := inferInstanceAs (IsNoetherianRing Γ(K_sch, ⊤))
    exact Stacks.AlgebraicGeometry.Space.isNoetherian_yoneda_of_isAffine B S hS (T := K_B) hS
  have hf_sep : Stacks.AlgebraicGeometry.Space.IsSeparated B S hS f := by
    have hc : s_B ≫ τ = t_B ≫ τ := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_comp, ← ha₀_f, ← Category.assoc, ← Category.assoc, hpb_R₀.w]
    rw [Stacks.AlgebraicGeometry.Space.isSeparated_iff_isClosedImmersion_kernelPairLift B S hS (f := f) (φ := a₀_B)
      (p := s_B) (q := t_B) (τ := τ) ha₀_f hX_alg ha₀_B_surj_pre ha₀_B_et_pre hpb_R₀ hc]
    -- The map `Q.map (pullback.lift s_B t_B hc)` is the base change of `pullback.diagonal f_K`.
    let g_pair : yoneda.obj (pullback u₀_K u₀_K) ⟶ pullback f_K f_K :=
      pullback.lift (yoneda.map (pullback.fst u₀_K u₀_K) ≫ a₀)
        (yoneda.map (pullback.snd u₀_K u₀_K) ≫ a₀) (by
          rw [Category.assoc, Category.assoc, ← hu₀_K_map, ← yoneda.map_comp, ← yoneda.map_comp,
            pullback.condition])
    have hc_sch : hr₀.fst' a₀ ≫ u₀_K = hr₀.snd a₀ ≫ u₀_K := by
      have := congrArg Q.map hc
      rw [Q.map_comp, Q.map_comp] at this
      exact this
    let l_sch : R₀ ⟶ pullback u₀_K u₀_K := pullback.lift (hr₀.fst' a₀) (hr₀.snd a₀) hc_sch
    have hpb_diag : IsPullback (yoneda.map (hr₀.fst' a₀) ≫ a₀) (yoneda.map l_sch)
        (pullback.diagonal f_K) g_pair := by
      have hw : (yoneda.map (hr₀.fst' a₀) ≫ a₀) ≫ pullback.diagonal f_K =
          yoneda.map l_sch ≫ g_pair := by
        apply pullback.hom_ext
        · simp [g_pair, l_sch, ← yoneda.map_comp_assoc]
        · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, g_pair,
            pullback.lift_snd, ← yoneda.map_comp_assoc, l_sch]
          exact (hr₀.isPullback' a₀).w
      have hpb₀ := hr₀.isPullback' a₀
      refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_⟩⟩
      · intro c
        refine hpb₀.lift (c.snd ≫ yoneda.map (pullback.fst u₀_K u₀_K))
          (c.snd ≫ yoneda.map (pullback.snd u₀_K u₀_K)) ?_
        have h1 := congrArg (· ≫ pullback.fst f_K f_K) c.condition
        have h2 := congrArg (· ≫ pullback.snd f_K f_K) c.condition
        simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
          Category.comp_id, g_pair, pullback.lift_fst, pullback.lift_snd] at h1 h2
        exact h1.symm.trans h2
      · intro c
        have h1 := congrArg (· ≫ pullback.fst f_K f_K) c.condition
        simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, g_pair,
          pullback.lift_fst] at h1
        rw [← Category.assoc, hpb₀.lift_fst]; exact h1.symm
      · intro c
        let m : c.pt ⟶ yoneda.obj R₀ :=
          hpb₀.lift (c.snd ≫ yoneda.map (pullback.fst u₀_K u₀_K))
            (c.snd ≫ yoneda.map (pullback.snd u₀_K u₀_K)) (by
              have h1 := congrArg (· ≫ pullback.fst f_K f_K) c.condition
              have h2 := congrArg (· ≫ pullback.snd f_K f_K) c.condition
              simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
                Category.comp_id, g_pair, pullback.lift_fst, pullback.lift_snd] at h1 h2
              exact h1.symm.trans h2)
        have h1 : m ≫ yoneda.map l_sch ≫ yoneda.map (pullback.fst u₀_K u₀_K) =
            c.snd ≫ yoneda.map (pullback.fst u₀_K u₀_K) := by
          rw [← yoneda.map_comp, pullback.lift_fst, hpb₀.lift_fst]
        have h2 : m ≫ yoneda.map l_sch ≫ yoneda.map (pullback.snd u₀_K u₀_K) =
            c.snd ≫ yoneda.map (pullback.snd u₀_K u₀_K) := by
          rw [← yoneda.map_comp, pullback.lift_snd, hpb₀.lift_snd]
        ext T z
        apply pullback.hom_ext
        · exact congrArg (fun ν : c.pt ⟶ yoneda.obj U₀ => ν.app T z) h1
        · exact congrArg (fun ν : c.pt ⟶ yoneda.obj U₀ => ν.app T z) h2
      · intro c m hm1 hm2
        apply hpb₀.hom_ext
        · rw [hpb₀.lift_fst]
          have := congrArg (· ≫ yoneda.map (pullback.fst u₀_K u₀_K)) hm2
          simpa [Category.assoc, ← yoneda.map_comp, l_sch] using this
        · rw [hpb₀.lift_snd]
          have := congrArg (· ≫ yoneda.map (pullback.snd u₀_K u₀_K)) hm2
          simpa [Category.assoc, ← yoneda.map_comp, l_sch] using this
    have hl_closed : IsClosedImmersion l_sch := hF_sep.property g_pair _ l_sch hpb_diag
    -- Identify `Q.map (pullback.lift s_B t_B hc)` with `l_sch` via the pullback-preservation iso of `Q`.
    have hQ_pb : IsPullback (Q.map (pullback.fst τ τ)) (Q.map (pullback.snd τ τ)) u₀_K u₀_K :=
      (IsPullback.of_hasPullback τ τ).map Q
    let e_pb : Q.obj (pullback τ τ) ≅ pullback u₀_K u₀_K := hQ_pb.isoPullback
    have he_comm : Q.map (pullback.lift s_B t_B hc) ≫ e_pb.hom = l_sch := by
      apply pullback.hom_ext
      · rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← Q.map_comp, pullback.lift_fst,
          pullback.lift_fst]; rfl
      · rw [Category.assoc, IsPullback.isoPullback_hom_snd, ← Q.map_comp, pullback.lift_snd,
          pullback.lift_snd]; rfl
    have : IsClosedImmersion (Q.map (pullback.lift s_B t_B hc) ≫ e_pb.hom) := by
      rw [he_comm]; exact hl_closed
    exact (MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _ e_pb.hom).1 this
  have hf_lft : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType B S hS f := by
    refine Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_comp_of_isEtale_of_isSurjective B S hS
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U₀_B) hX_alg hY_alg ha₀_B_et_sp ha₀_B_surj_sp ?_
    rw [ha₀_f]
    exact (Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_yoneda_map_iff B S hS τ).2 hU₀_lft
  have hf_qc : Stacks.AlgebraicGeometry.Space.IsQuasiCompact B S hS f := by
    have hX_qc : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS X :=
      ⟨U₀_B, a₀_B, hU₀_qc, ha₀_B_surj_pre, ha₀_B_et_sp⟩
    exact Stacks.AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B S hS hS hY_alg hYnoeth.2.1 hX_qc f
  have hf_ft : Stacks.AlgebraicGeometry.Space.IsFiniteType B S hS f := ⟨hf_lft, hf_qc⟩
  -- Invoke Stacks 088U!
  obtain ⟨U_sp, hU_dense, n, X', π, iP, hadm, himm, hcomp⟩ :=
    Stacks.AlgebraicGeometry.Space.C1573.exists_isAdmissibleBlowup_isImmersion_projectiveSpace hS
      (X := ⟨X, hX_alg⟩) (Y := ⟨yoneda.obj K_B, hY_alg⟩) (ObjectProperty.homMk f)
      hf_sep hf_ft hYsep hYnoeth
  exact chow088U_from_blowup F f_K hF_sheaf hF_diag U₀ a₀ ha₀_et ha₀_surj hU₀_qc
    B hS hK hU₀ hX_alg ha₀_B_surj_pre ha₀_B_et_pre f (fun _ _ => rfl) hY_alg
    hf_sep hf_lft U_sp hU_dense n X' π iP hadm himm

/-- The étale atlas of a restricted algebraic space stays surjective after every represented base
change. -/
private theorem restrict_atlas_surjective
    (F : Scheme.{u}ᵒᵖ ⥤ Type u) (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (⊤_ Scheme.{u}))
    (hU₀ : B.Contains U₀) :
    let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hS
    let X : (Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS)ᵒᵖ ⥤ Type u := Q.op ⋙ F
    let U₀_B : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hS :=
      Stacks.AlgebraicGeometry.siteObject B (⊤_ Scheme.{u}) hS hU₀ (terminal.from U₀)
    let a₀_B : yoneda.obj U₀_B ⟶ X := (yonedaEquiv (F := X)).symm (yonedaEquiv (F := F) a₀)
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf a₀_B →
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q).presheaf
        a₀_B := by
  intro Q X U₀_B a₀_B het
  let hr₀ := ha₀_et.rep
  refine MorphismProperty.relative_of_snd het.rep fun T g => ?_
  let g_sch : yoneda.obj (Q.obj T) ⟶ F :=
    (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) g)
  have : Etale (hr₀.snd g_sch) := ha₀_et.property_snd g_sch
  have : Surjective (hr₀.snd g_sch) := ha₀_surj.property_snd g_sch
  obtain ⟨e, _, he2⟩ := pullback_iso_bigFppfOver F B hS a₀_B g
    (hr₀.fst' g_sch) (hr₀.snd g_sch) (by simpa [a₀_B, g_sch] using hr₀.isPullback' g_sch)
    (het.rep.fst' g) (het.rep.snd g) (het.rep.isPullback' g)
  change Surjective (Q.map (het.rep.snd g))
  have : Surjective (e.hom ≫ Q.map (het.rep.snd g)) := by rw [he2]; infer_instance
  exact (MorphismProperty.cancel_left_of_respectsIso @Surjective e.hom _).1 this

/-- **Finite scheme covers of algebraic spaces** (Stacks 09YC (1)), stated without the Stacks
library: a quasi-compact quasi-separated algebraic space, given as an fppf sheaf with representable
diagonal and an étale surjective atlas, receives a finite surjective morphism from a scheme. -/
public theorem exists_finite_surjective_scheme_cover
    (F : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hF_sheaf : Presheaf.IsSheaf Scheme.fppfTopology F)
    (hF_diag : yoneda.relativelyRepresentable (Limits.diag F))
    (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ F)
    (ha₀_et : MorphismProperty.presheaf @Etale a₀)
    (ha₀_surj : MorphismProperty.presheaf @Surjective a₀)
    [CompactSpace U₀] [QuasiSeparatedSpace U₀]
    (hR₀_qc : QuasiCompact (ha₀_et.rep.fst' a₀)) :
    ∃ (X₀ : Scheme.{u}) (p : yoneda.obj X₀ ⟶ F),
      MorphismProperty.presheaf @IsFinite p ∧ MorphismProperty.presheaf @Surjective p := by
  classical
  let S : Scheme.{u} := ⊤_ Scheme.{u}
  let hr₀ := ha₀_et.rep
  let R₀ : Scheme.{u} := hr₀.pullback a₀
  have : Small.{u} ({S, U₀, R₀} : Set Scheme.{u}) :=
    let g : ULift.{u} (Fin 3) → ({S, U₀, R₀} : Set Scheme.{u}) := fun k =>
      match k.down with
      | 0 => ⟨S, by simp⟩
      | 1 => ⟨U₀, by simp⟩
      | 2 => ⟨R₀, by simp⟩
    small_of_surjective (f := g) (by
      rintro ⟨x, hx⟩
      rcases hx with rfl | rfl | rfl
      · exact ⟨ULift.up 0, rfl⟩
      · exact ⟨ULift.up 1, rfl⟩
      · exact ⟨ULift.up 2, rfl⟩)
  obtain ⟨B, hB⟩ :=
    Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({S, U₀, R₀} : Set Scheme.{u})
  have hS : B.Contains S := hB S (by simp)
  have hU₀ : B.Contains U₀ := hB U₀ (by simp)
  have hR₀ : B.Contains R₀ := hB R₀ (by simp)
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let X : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u := Q.op ⋙ F
  let U₀_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS hU₀ (terminal.from U₀)
  let a₀_B : yoneda.obj U₀_B ⟶ X := (yonedaEquiv (F := X)).symm (yonedaEquiv (F := F) a₀)
  obtain ⟨hX_alg, ha₀_B_et_sp, _, ha₀_B_et_pre, hpb_R₀⟩ :=
    isAlgebraicSpace_restrict F hF_sheaf U₀ a₀ ha₀_et ha₀_surj B hS hU₀ hR₀
  have ha₀_B_surj_pre :
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q).presheaf
        a₀_B :=
    restrict_atlas_surjective F U₀ a₀ ha₀_et ha₀_surj B hS hU₀ ha₀_B_et_pre
  have hXqc : Stacks.AlgebraicGeometry.Space.IsQuasiCompactSpace B S hS X :=
    ⟨U₀_B, a₀_B, ‹CompactSpace U₀›, ha₀_B_surj_pre, ha₀_B_et_sp⟩
  have : QuasiSeparatedSpace (Q.obj U₀_B) := ‹QuasiSeparatedSpace U₀›
  have hXqs : Stacks.AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated B S hS hS X :=
    Stacks.AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_atlas hX_alg a₀_B
      ha₀_B_surj_pre ha₀_B_et_pre hpb_R₀ hR₀_qc
  obtain ⟨W, g, hg_surj, hg_fin⟩ :=
    Stacks.AlgebraicGeometry.Space.existsFiniteSurjectiveSchemeCover_of_isQuasiCompactSpace
      B S hS hS X hX_alg hXqc hXqs
  have hg_rep : yoneda.relativelyRepresentable g :=
    (Functor.relativelyRepresentable.diag_iff.1 hX_alg.diagonal_representable) g
  have hg_fin' := Stacks.AlgebraicGeometry.Space.presheaf_isFinite_of_isFinite g hg_rep hg_fin
  have hg_surj' :=
    Stacks.AlgebraicGeometry.Space.presheafSurjective_of_isSurjective B S hS g hg_rep hg_surj
  let p : yoneda.obj (Q.obj W) ⟶ F := (yonedaEquiv (F := F)).symm (yonedaEquiv (F := X) g)
  have : Etale (hr₀.snd p) := ha₀_et.property_snd p
  obtain ⟨e, he1, _⟩ := pullback_iso_bigFppfOver F B hS a₀_B g
    (hr₀.fst' p) (hr₀.snd p) (by simpa [a₀_B, p] using hr₀.isPullback' p)
    (hg_rep.snd a₀_B) (hg_rep.fst' a₀_B) (hg_rep.isPullback' a₀_B).flip
  have hfin : IsFinite (hr₀.fst' p) := by
    rw [← he1]
    have : IsFinite (Q.map (hg_rep.snd a₀_B)) := hg_fin'.property_snd a₀_B
    infer_instance
  have hsurj : Surjective (hr₀.fst' p) := by
    rw [← he1]
    have : Surjective (Q.map (hg_rep.snd a₀_B)) := hg_surj'.property_snd a₀_B
    infer_instance
  have hdesc : MorphismProperty.DescendsAlong (@Surjective : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := by
    refine ⟨fun {A X Y Z fst snd f g} h hf hfst => ?_⟩
    have : Surjective f := hf.1.1
    have : Surjective fst := hfst
    have : Surjective (snd ≫ g) := by rw [← h.w]; infer_instance
    exact Surjective.of_comp snd g
  exact ⟨Q.obj W, p,
    presheaf_of_etaleAtlas_pullback @IsFinite
      IsFinite.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation
      F hF_diag U₀ a₀ ha₀_et ha₀_surj _ p hfin,
    presheaf_of_etaleAtlas_pullback @Surjective hdesc
      F hF_diag U₀ a₀ ha₀_et ha₀_surj _ p hsurj⟩

end HodgeAtoms.Stack
