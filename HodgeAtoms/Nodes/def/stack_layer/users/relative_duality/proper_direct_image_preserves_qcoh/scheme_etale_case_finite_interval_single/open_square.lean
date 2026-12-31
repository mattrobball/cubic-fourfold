module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_local_vanishing_mv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.CategoryTheory.Square
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite

namespace HodgeAtoms.Stack

universe u

variable {Y P : Scheme.{u}} (π : P ⟶ Y) [Etale π]

/-- The inclusion square of two opens commutes. -/
theorem openEtaleIncl_comp_comm {V₁ V₂ : P.Opens} :
    openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
        openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂) =
      openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
        openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂) := by
  have hsub : ∀ {U : Scheme.{u}} {C : Scheme.{u}ᵒᵖ}
      (M N : (schemeStack U).toSchPseudofunctor.obj ⟨C⟩), Subsingleton (M ⟶ N) := by
    intro U C M N
    exact inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hφcomm : (openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
        openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ =
      (openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
        openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ := by
    apply (ObjectProperty.fullyFaithfulι _).map_injective
    show (openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).φ.hom ≫
        (openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ.hom =
      (openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).φ.hom ≫
        (openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ.hom
    rw [openEtaleIncl_φ, openEtaleIncl_φ, openEtaleIncl_φ, openEtaleIncl_φ,
      Spaces.AlgSpace.ofScheme_map_hom, Spaces.AlgSpace.ofScheme_map_hom,
      Spaces.AlgSpace.ofScheme_map_hom, Spaces.AlgSpace.ofScheme_map_hom]
    have hsch : P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
          P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂) =
        P.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
          P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂) := by
      rw [← cancel_mono (V₁ ⊔ V₂).ι]
      simp only [Category.assoc, Scheme.homOfLE_ι]
    calc yoneda.map (P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) ≫
          yoneda.map (P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂))
        = yoneda.map (P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
            P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂)) :=
          (CategoryTheory.Functor.map_comp yoneda _ _).symm
      _ = yoneda.map (P.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
            P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)) := by rw [hsch]
      _ = yoneda.map (P.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)) ≫
            yoneda.map (P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)) :=
          CategoryTheory.Functor.map_comp yoneda _ _
  refine EtaleSiteHom.ext_α hφcomm (fun T x => ?_)
  have happ : ((openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
          openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ).hom.app T x =
        ((openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
          openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ).hom.app T x :=
      congrArg (fun φ => φ.hom.app T x) hφcomm
  have hobj : ((openEtaleObj π (V₁ ⊔ V₂)).v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk
          (((openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
            openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ).hom.app T x))) =
      ((openEtaleObj π (V₁ ⊔ V₂)).v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk
          (((openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
            openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ).hom.app T x))) := by
    rw [happ]
  have h38 : ((openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫
          openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).α T x).hom ≫ eqToHom hobj =
        ((openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) ≫
          openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).α T x).hom :=
      (hsub _ _).elim _ _
  exact (CategoryTheory.comp_eqToHom_heq _ hobj).symm.trans (heq_of_eq h38)

/-- The Mayer--Vietoris square of two opens of `P` in the small étale site of `h_Y`. -/
abbrev openEtaleSquare (V₁ V₂ : P.Opens) :
    Square (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) where
  X₁ := openEtaleObj π (V₁ ⊓ V₂)
  X₂ := openEtaleObj π V₁
  X₃ := openEtaleObj π V₂
  X₄ := openEtaleObj π (V₁ ⊔ V₂)
  f₁₂ := openEtaleIncl π inf_le_left
  f₁₃ := openEtaleIncl π inf_le_right
  f₂₄ := openEtaleIncl π le_sup_left
  f₃₄ := openEtaleIncl π le_sup_right
  fac := openEtaleIncl_comp_comm π

theorem openEtaleSquare_mono_f₂₄ {V₁ V₂ : P.Opens} :
    Mono (openEtaleSquare π V₁ V₂).f₂₄ := openEtaleIncl_mono π le_sup_left

theorem openEtaleSquare_mono_f₃₄ {V₁ V₂ : P.Opens} :
    Mono (openEtaleSquare π V₁ V₂).f₃₄ := openEtaleIncl_mono π le_sup_right

/-- The square of two opens is a pullback square in the small etale site. -/
theorem openEtaleSquare_isPullback {V₁ V₂ : P.Opens} :
    (openEtaleSquare π V₁ V₂).IsPullback := by
  let sq : Square (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
    openEtaleSquare π V₁ V₂
  show sq.IsPullback
  have hsub : ∀ {U : Scheme.{u}} {C : Scheme.{u}ᵒᵖ}
      (M N : (schemeStack U).toSchPseudofunctor.obj ⟨C⟩), Subsingleton (M ⟶ N) := by
    intro U C M N
    exact inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  have hsq12 : sq.f₁₂ = openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) := rfl
  have hsq13 : sq.f₁₃ = openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) := rfl
  have hsq24 : sq.f₂₄ = openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂) := rfl
  have hsq34 : sq.f₃₄ = openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂) := rfl
  have hpbSch := AlgebraicGeometry.isPullback_opens_inf_le
    (X := P) (U := V₁) (V := V₂) (W := V₁ ⊔ V₂) le_sup_left le_sup_right
  have hpbPre := hpbSch.map yoneda
  -- compatibility of a cone
  have hcompat : ∀ s : PullbackCone sq.f₂₄ sq.f₃₄,
      s.fst.φ.hom ≫ yoneda.map (P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂)) =
        s.snd.φ.hom ≫ yoneda.map (P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)) := by
    intro s
    have h := congrArg EtaleSiteHom.φ s.condition
    change (s.fst.φ ≫ (openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ) =
      (s.snd.φ ≫ (openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ) at h
    simp only [EtaleSiteHom.comp_φ, openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom] at h
    have h2 := congrArg (fun φ => φ.hom) h
    exact h2
  -- the lift
  let liftHom : ∀ s : PullbackCone sq.f₂₄ sq.f₃₄, s.pt ⟶ sq.X₁ := fun s =>
    EtaleSiteHom.ofComponents
      (⟨hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)⟩ :
        s.pt.V ⟶ (openEtaleObj π (V₁ ⊓ V₂)).V)
      (fun T x =>
        s.fst.α T x ≪≫ eqToIso (by
          have h := congrFun (congrArg (fun η => η.app T)
            (hpbPre.lift_fst s.fst.φ.hom s.snd.φ.hom (hcompat s))) x
          show ULift.up (Discrete.mk ((s.fst.φ).hom.app T x ≫ (V₁.ι ≫ π))) =
            ULift.up (Discrete.mk ((hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
              ((V₁ ⊓ V₂).ι ≫ π)))
          have h1 : (s.fst.φ).hom.app T x ≫ V₁.ι =
              (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫ (V₁ ⊓ V₂).ι := by
            change (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) = (s.fst.φ).hom.app T x at h
            calc (s.fst.φ).hom.app T x ≫ V₁.ι
                = ((hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) ≫ V₁.ι :=
                  congrArg (· ≫ V₁.ι) h.symm
              _ = (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    (P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁) ≫ V₁.ι) :=
                  Category.assoc _ _ _
              _ = (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    (V₁ ⊓ V₂).ι := by
                    rw [Scheme.homOfLE_ι]
          exact congrArg (fun y => ULift.up (Discrete.mk y)) (by
            calc (s.fst.φ).hom.app T x ≫ (V₁.ι ≫ π)
                = ((s.fst.φ).hom.app T x ≫ V₁.ι) ≫ π := (Category.assoc _ _ _).symm
              _ = ((hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    (V₁ ⊓ V₂).ι) ≫ π := congrArg (· ≫ π) h1
              _ = (hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)).app T x ≫
                    ((V₁ ⊓ V₂).ι ≫ π) := Category.assoc _ _ _)))
      (fun _ _ => (hsub _ _).elim _ _)
  have hφlift : ∀ s : PullbackCone sq.f₂₄ sq.f₃₄, (liftHom s).φ =
      ⟨hpbPre.lift s.fst.φ.hom s.snd.φ.hom (hcompat s)⟩ := fun s => rfl
  have hpb : sq.IsPullback := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (openEtaleIncl_comp_comm π) (fun s => liftHom s) ?_ ?_ ?_)
    · -- fac_left
      intro s
      have hφ1 : (liftHom s ≫ sq.f₁₂).φ = s.fst.φ := by
        rw [hsq12, EtaleSiteHom.comp_φ, hφlift s]
        apply (ObjectProperty.fullyFaithfulι _).map_injective
        simp only [CategoryTheory.Functor.map_comp, ObjectProperty.ι_map, openEtaleIncl_φ,
          Spaces.AlgSpace.ofScheme_map_hom]
        exact hpbPre.lift_fst s.fst.φ.hom s.snd.φ.hom (hcompat s)
      refine EtaleSiteHom.ext_α hφ1 (fun T x => ?_)
      · -- α equality by subsingleton + transport
        have happ : ((liftHom s ≫ sq.f₁₂).φ).hom.app T x = (s.fst.φ).hom.app T x :=
          congrArg (fun φ => φ.hom.app T x) hφ1
        have hobj : ((openEtaleObj π V₁).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (((liftHom s ≫ sq.f₁₂).φ).hom.app T x))) =
            ((openEtaleObj π V₁).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((s.fst.φ).hom.app T x))) := by
          rw [happ]
        have h38 : ((liftHom s ≫ sq.f₁₂).α T x).hom ≫ eqToHom hobj = (s.fst.α T x).hom :=
          (hsub _ _).elim _ _
        exact (CategoryTheory.comp_eqToHom_heq _ hobj).symm.trans (heq_of_eq h38)
    · -- fac_right, symmetric
      intro s
      have hφ1 : (liftHom s ≫ sq.f₁₃).φ = s.snd.φ := by
        rw [hsq13, EtaleSiteHom.comp_φ, hφlift s]
        apply (ObjectProperty.fullyFaithfulι _).map_injective
        simp only [CategoryTheory.Functor.map_comp, ObjectProperty.ι_map, openEtaleIncl_φ,
          Spaces.AlgSpace.ofScheme_map_hom]
        exact hpbPre.lift_snd s.fst.φ.hom s.snd.φ.hom (hcompat s)
      refine EtaleSiteHom.ext_α hφ1 (fun T x => ?_)
      · have happ : ((liftHom s ≫ sq.f₁₃).φ).hom.app T x = (s.snd.φ).hom.app T x :=
          congrArg (fun φ => φ.hom.app T x) hφ1
        have hobj : ((openEtaleObj π V₂).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk (((liftHom s ≫ sq.f₁₃).φ).hom.app T x))) =
            ((openEtaleObj π V₂).v.app ⟨T⟩).toFunctor.obj
              (ULift.up (Discrete.mk ((s.snd.φ).hom.app T x))) := by
          rw [happ]
        have h38 : ((liftHom s ≫ sq.f₁₃).α T x).hom ≫ eqToHom hobj = (s.snd.α T x).hom :=
          (hsub _ _).elim _ _
        exact (CategoryTheory.comp_eqToHom_heq _ hobj).symm.trans (heq_of_eq h38)
    · -- uniq
      intro s g hg1 hg2
      have hgφ1 : g.φ.hom ≫ yoneda.map (P.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) =
          s.fst.φ.hom := by
        have h := congrArg EtaleSiteHom.φ hg1
        change (g.φ ≫ (openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).φ) = s.fst.φ at h
        simp only [EtaleSiteHom.comp_φ, openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom] at h
        exact congrArg (fun φ => φ.hom) h
      have hgφ2 : g.φ.hom ≫ yoneda.map (P.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)) =
          s.snd.φ.hom := by
        have h := congrArg EtaleSiteHom.φ hg2
        change (g.φ ≫ (openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).φ) = s.snd.φ at h
        simp only [EtaleSiteHom.comp_φ, openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom] at h
        exact congrArg (fun φ => φ.hom) h
      have hφg : g.φ = (liftHom s).φ := by
        rw [hφlift s]
        apply (ObjectProperty.fullyFaithfulι _).map_injective
        simp only [ObjectProperty.ι_map]
        exact hpbPre.hom_ext
          (hgφ1.trans (hpbPre.lift_fst s.fst.φ.hom s.snd.φ.hom (hcompat s)).symm)
          (hgφ2.trans (hpbPre.lift_snd s.fst.φ.hom s.snd.φ.hom (hcompat s)).symm)
      refine EtaleSiteHom.ext_α hφg (fun T x => ?_)
      have happ : (g.φ).hom.app T x = ((liftHom s).φ).hom.app T x :=
        congrArg (fun φ => φ.hom.app T x) hφg
      have hobj : ((openEtaleObj π (V₁ ⊓ V₂)).v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((g.φ).hom.app T x))) =
          ((openEtaleObj π (V₁ ⊓ V₂)).v.app ⟨T⟩).toFunctor.obj
            (ULift.up (Discrete.mk (((liftHom s).φ).hom.app T x))) := by
        rw [happ]
      have h38 : (g.α T x).hom ≫ eqToHom hobj = ((liftHom s).α T x).hom := (hsub _ _).elim _ _
      exact (CategoryTheory.comp_eqToHom_heq _ hobj).symm.trans (heq_of_eq h38)
  exact hpb

/-- The two opens cover their union in the small etale site. -/
theorem openEtaleSquare_cover {V₁ V₂ : P.Opens} :
    Sieve.ofTwoArrows (openEtaleSquare π V₁ V₂).f₂₄ (openEtaleSquare π V₁ V₂).f₃₄ ∈
      etaleTopology (schemeStack Y).toSchPseudofunctor (openEtaleSquare π V₁ V₂).X₄ := by
  let sq : Square (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
    openEtaleSquare π V₁ V₂
  show Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈
      etaleTopology (schemeStack Y).toSchPseudofunctor sq.X₄
  have hsq12 : sq.f₁₂ = openEtaleIncl π (inf_le_left : V₁ ⊓ V₂ ≤ V₁) := rfl
  have hsq13 : sq.f₁₃ = openEtaleIncl π (inf_le_right : V₁ ⊓ V₂ ≤ V₂) := rfl
  have hsq24 : sq.f₂₄ = openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂) := rfl
  have hsq34 : sq.f₃₄ = openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂) := rfl
  have hcov : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈
      etaleTopology (schemeStack Y).toSchPseudofunctor sq.X₄ := by
    refine Precoverage.generate_mem_toGrothendieck (J := etalePrecoverage _) (R :=
      Presieve.ofArrows (Y := pairFunction sq.X₂ sq.X₃)
        (fun k : WalkingPair => WalkingPair.casesOn k sq.f₂₄ sq.f₃₄)) ?_
    constructor
    · intro W f hf
      obtain ⟨k, hkobj, hk⟩ := Presieve.ofArrows_surj _ _ hf
      cases k with
      | left =>
        subst hkobj
        simp only [eqToHom_refl, Category.id_comp] at hk
        subst hk
        show IsEtaleSpaceHom (openEtaleIncl π (le_sup_left : V₁ ≤ V₁ ⊔ V₂)).φ
        rw [openEtaleIncl_φ]
        refine isEtaleSpaceHom_of_presheafEtale _ ?_
        rw [Spaces.AlgSpace.ofScheme_map_hom]
        exact MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
      | right =>
        subst hkobj
        simp only [eqToHom_refl, Category.id_comp] at hk
        subst hk
        show IsEtaleSpaceHom (openEtaleIncl π (le_sup_right : V₂ ≤ V₁ ⊔ V₂)).φ
        rw [openEtaleIncl_φ]
        refine isEtaleSpaceHom_of_presheafEtale _ ?_
        rw [Spaces.AlgSpace.ofScheme_map_hom]
        exact MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance
    · intro x
      obtain ⟨a, rfl⟩ := Points.exists_rep x
      obtain ⟨S₀, hS₀, x₀⟩ := a
      have hSp := hS₀
      obtain ⟨K, hK, ⟨e⟩⟩ := hS₀
      obtain ⟨xk, yk, hxyk⟩ := hK.exists_pair_ne
      haveI : Nontrivial K := ⟨⟨xk, yk, hxyk⟩⟩
      let x₀' : S₀ ⟶ (V₁ ⊔ V₂).toScheme := x₀
      have hsubS : ∀ s t : S₀, s = t := by
        intro s t
        have hb : ∀ p : PrimeSpectrum K, p.asIdeal = ⊥ := by
          intro p
          haveI : IsSimpleOrder (Ideal K) :=
            Ring.isField_iff_isSimpleOrder_ideal.mp hK
          rcases IsSimpleOrder.eq_bot_or_eq_top p.asIdeal with h | h
          · exact h
          · exact absurd h p.isPrime.ne_top
        have h1 : e.hom s = e.hom t :=
          PrimeSpectrum.ext ((hb (e.hom s)).trans (hb (e.hom t)).symm)
        have h2 := congrArg (⇑e.inv) h1
        simpa using h2
      obtain ⟨ptK⟩ : Nonempty ↥(Spec K) := inferInstance
      obtain ⟨s0⟩ : Nonempty S₀ := ⟨e.inv ptK⟩
      have hmem : (x₀' s0).1 ∈ V₁ ∨
          (x₀' s0).1 ∈ V₂ :=
        (x₀' s0).2
      cases hmem with
      | inl hV1 =>
        have hrange : Set.range ⇑(x₀' ≫ (V₁ ⊔ V₂).ι) ⊆ Set.range ⇑V₁.ι := by
          rintro _ ⟨s, rfl⟩
          rw [hsubS s s0]
          exact ⟨⟨(x₀' s0).1, hV1⟩, rfl⟩
        have hfac : IsOpenImmersion.lift V₁.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange ≫
            P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂) = x₀' := by
          rw [← cancel_mono (V₁ ⊔ V₂).ι, Category.assoc, Scheme.homOfLE_ι,
            IsOpenImmersion.lift_fac]
        refine ⟨openEtaleObj π V₁, sq.f₂₄, Presieve.ofArrows.mk WalkingPair.left,
          Points.mk (@FieldPoint.mk ((openEtaleObj π V₁).V.obj) S₀ hSp
            (AlgebraicGeometry.IsOpenImmersion.lift V₁.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange :
              S₀ ⟶ V₁.toScheme)), ?_⟩
        rw [hsq24]
        simp only [openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom]
        change Points.map (yoneda.map (P.homOfLE (le_sup_left : V₁ ≤ V₁ ⊔ V₂)))
            (Points.mk (⟨S₀, hSp,
              (AlgebraicGeometry.IsOpenImmersion.lift V₁.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange :
                S₀ ⟶ V₁.toScheme)⟩ : FieldPoint (yoneda.obj V₁.toScheme))) =
          Points.mk (⟨S₀, hSp, x₀⟩ : FieldPoint (yoneda.obj (V₁ ⊔ V₂).toScheme))
        rw [Points.map_mk]
        simp only [yoneda_map_app]
        congr
      | inr hV2 =>
        have hrange : Set.range ⇑(x₀' ≫ (V₁ ⊔ V₂).ι) ⊆ Set.range ⇑V₂.ι := by
          rintro _ ⟨s, rfl⟩
          rw [hsubS s s0]
          exact ⟨⟨(x₀' s0).1, hV2⟩, rfl⟩
        have hfac : IsOpenImmersion.lift V₂.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange ≫
            P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂) = x₀' := by
          rw [← cancel_mono (V₁ ⊔ V₂).ι, Category.assoc, Scheme.homOfLE_ι,
            IsOpenImmersion.lift_fac]
        refine ⟨openEtaleObj π V₂, sq.f₃₄, Presieve.ofArrows.mk WalkingPair.right,
          Points.mk (@FieldPoint.mk ((openEtaleObj π V₂).V.obj) S₀ hSp
            (AlgebraicGeometry.IsOpenImmersion.lift V₂.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange :
              S₀ ⟶ V₂.toScheme)), ?_⟩
        rw [hsq34]
        simp only [openEtaleIncl_φ, Spaces.AlgSpace.ofScheme_map_hom]
        change Points.map (yoneda.map (P.homOfLE (le_sup_right : V₂ ≤ V₁ ⊔ V₂)))
            (Points.mk (⟨S₀, hSp,
              (AlgebraicGeometry.IsOpenImmersion.lift V₂.ι (x₀' ≫ (V₁ ⊔ V₂).ι) hrange :
                S₀ ⟶ V₂.toScheme)⟩ : FieldPoint (yoneda.obj V₂.toScheme))) =
          Points.mk (⟨S₀, hSp, x₀⟩ : FieldPoint (yoneda.obj (V₁ ⊔ V₂).toScheme))
        rw [Points.map_mk]
        simp only [yoneda_map_app]
        congr
  exact hcov

end HodgeAtoms.Stack
