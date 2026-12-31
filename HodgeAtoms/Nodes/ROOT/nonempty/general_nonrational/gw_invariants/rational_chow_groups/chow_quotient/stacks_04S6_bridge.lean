module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.EquivalenceRelation
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.fppf_single_cover_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.exists_common_field_of_eq_pt
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FinitePresentationLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FlatLocalAtSource
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothLocalAtSource
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import StacksFrontier.AlgebraicGeometry.Size.FiniteType
import StacksFrontier.AlgebraicGeometry.Size.Monomorphism
import StacksFrontier.AlgebraicGeometry.Size.OpenCover
import StacksFrontier.AlgebraicGeometry.Spaces.AbsoluteNoetherianApproximation.TerminalSite
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartLocality
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeProperties
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.RepresentableByAlgebraicSpaces
import StacksFrontier.AlgebraicGeometry.Spaces.Representable
import StacksFrontier.AlgebraicGeometry.Spaces.Representable.Bootstrap.Unconditional
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothFlat
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Subcanonical

/-!
# Isolated bridge for Stacks Tag 04S6 (algebraic space from a flat, locally of finite
presentation, surjective space-representable chart; the smooth case is a corollary)

Imports `StacksFrontier` privately and exposes pure-Mathlib theorems on all of
`Scheme.{u}` so consumers importing `TauCeti` incur zero cross-library name collisions.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Cardinal

namespace HodgeAtoms.Stack.Stacks04S6Bridge

universe u

local instance (priority := high) hasPullbacks_presheaf_04S6
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} :
    HasPullbacks ((Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

private noncomputable def siteObj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : Scheme.{u}} (hX : B.Contains X) : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ :=
  Over.mk (B.inclusion.preimage (X := B.obj hX) (Y := B.obj hZ) (terminal.from X))

private noncomputable def mkOverHom {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hZ : B.Contains (⊤_ Scheme.{u})}
    {A C : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ}
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).obj A ⟶
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).obj C) : A ⟶ C :=
  Over.homMk (B.inclusion.preimage f) (B.inclusion.map_injective (terminal.hom_ext _ _))

private lemma toScheme_mkOverHom {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hZ : B.Contains (⊤_ Scheme.{u})}
    {A C : Stacks.AlgebraicGeometry.BigFppfOver B (⊤_ Scheme.{u}) hZ}
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).obj A ⟶
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).obj C) :
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).map (mkOverHom f) = f :=
  B.inclusion.map_preimage f

private lemma yonedaRestrictIso_naturality {C : Type*} [Category.{v} C]
    {D : Type*} [Category.{v} D] (F : C ⥤ D) [F.Full] [F.Faithful]
    {U V : C} (f : U ⟶ V) :
    yoneda.map f ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso F V).hom =
      (Stacks.CategoryTheory.Functor.yonedaMapIso F U).hom ≫
        Functor.whiskerLeft F.op (yoneda.map (F.map f)) := by
  ext X g
  exact F.map_comp g f

private lemma isPullback_whiskerLeft {C D : Type*} [Category C] [Category D] (L : C ⥤ D)
    {P₁ P₂ P₃ P₄ : Dᵒᵖ ⥤ Type u} {f : P₁ ⟶ P₂} {g : P₁ ⟶ P₃} {h : P₂ ⟶ P₄} {k : P₃ ⟶ P₄}
    (sq : IsPullback f g h k) :
    IsPullback (Functor.whiskerLeft L.op f) (Functor.whiskerLeft L.op g)
      (Functor.whiskerLeft L.op h) (Functor.whiskerLeft L.op k) := by
  have hcomm : Functor.whiskerLeft L.op f ≫ Functor.whiskerLeft L.op h =
      Functor.whiskerLeft L.op g ≫ Functor.whiskerLeft L.op k := by
    rw [← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, sq.w]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hcomm)
    (evaluationJointlyReflectsLimits _ fun X => ?_)
  let lim := (sq.map ((evaluation Dᵒᵖ (Type u)).obj (L.op.obj X))).isLimit
  refine IsLimit.mk (fun s => lim.lift (PullbackCone.mk (s.π.app WalkingCospan.left)
    (s.π.app WalkingCospan.right) (by
      have h1 := s.w WalkingCospan.Hom.inl
      have h2 := s.w WalkingCospan.Hom.inr
      exact h1.trans h2.symm))) ?_ ?_
  · intro s j
    let s' : PullbackCone (h.app (L.op.obj X)) (k.app (L.op.obj X)) :=
      PullbackCone.mk (s.π.app WalkingCospan.left) (s.π.app WalkingCospan.right)
        ((s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm)
    cases j with
    | none =>
      have h1 : lim.lift s' ≫
          ((sq.map ((evaluation Dᵒᵖ (Type u)).obj (L.op.obj X))).cone.π.app WalkingCospan.one) =
          s'.π.app WalkingCospan.one := lim.fac s' WalkingCospan.one
      have h2 : s'.π.app WalkingCospan.one = s.π.app WalkingCospan.one := by
        simpa [s'] using s.w WalkingCospan.Hom.inl
      exact h1.trans h2
    | some j =>
      cases j with
      | left => exact lim.fac s' WalkingCospan.left
      | right => exact lim.fac s' WalkingCospan.right
  · intro s m hm
    let s' : PullbackCone (h.app (L.op.obj X)) (k.app (L.op.obj X)) :=
      PullbackCone.mk (s.π.app WalkingCospan.left) (s.π.app WalkingCospan.right)
        ((s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm)
    refine lim.uniq s' m fun j => ?_
    cases j with
    | none =>
      have h2 : s.π.app WalkingCospan.one = s'.π.app WalkingCospan.one := by
        simpa [s'] using (s.w WalkingCospan.Hom.inl).symm
      exact (hm WalkingCospan.one).trans h2
    | some j =>
      cases j with
      | left => exact hm WalkingCospan.left
      | right => exact hm WalkingCospan.right

private lemma presheaf_map_of_mem {C : Type*} [Category C] [HasPullbacks C]
    (P : MorphismProperty C) [P.IsStableUnderBaseChange] [P.RespectsIso]
    {X Y : C} (f : X ⟶ Y) (hf : P f) : P.presheaf (yoneda.map f) := by
  refine MorphismProperty.relative.of_exists fun T g => ?_
  let g' : T ⟶ Y := Yoneda.fullyFaithful.preimage g
  have hg' : yoneda.map g' = g := Yoneda.fullyFaithful.map_preimage g
  refine ⟨pullback f g', yoneda.map (pullback.fst f g'), pullback.snd f g', ?_,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback f g') hf⟩
  rw [← hg']
  exact (IsPullback.of_hasPullback f g').map yoneda

private lemma presheaf_postcomp_iso {C : Type*} [Category.{v} C]
    (P : MorphismProperty C) [P.RespectsIso]
    {F G H : Cᵒᵖ ⥤ Type v} (f : F ⟶ G) (e : G ≅ H) (hf : P.presheaf f) :
    P.presheaf (f ≫ e.hom) := by
  refine MorphismProperty.relative.of_exists fun T g => ?_
  let X := hf.rep.pullback (g ≫ e.inv)
  let p₁ : yoneda.obj X ⟶ F := hf.rep.fst (g ≫ e.inv)
  let p₂ : X ⟶ T := hf.rep.snd (g ≫ e.inv)
  have hpb : IsPullback p₁ (yoneda.map p₂) f (g ≫ e.inv) := hf.rep.isPullback (g ≫ e.inv)
  refine ⟨X, p₁, p₂, ?_, hf.property_snd (g ≫ e.inv)⟩
  have hcomm : p₁ ≫ f ≫ e.hom = yoneda.map p₂ ≫ g := by
    rw [← Category.assoc, hpb.w, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine IsPullback.of_isLimit (c := PullbackCone.mk p₁ (yoneda.map p₂) hcomm)
    (PullbackCone.isLimitAux' _ fun s => ?_)
  have hs : s.fst ≫ f = s.snd ≫ g ≫ e.inv := by
    rw [← Category.assoc]
    exact (Iso.eq_comp_inv e).2 (by rw [Category.assoc]; exact s.condition)
  refine ⟨hpb.lift s.fst s.snd hs, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _,
    fun hl₁ hl₂ => hpb.hom_ext (hl₁.trans (hpb.lift_fst _ _ _).symm)
      (hl₂.trans (hpb.lift_snd _ _ _).symm)⟩

private lemma isSheaf_restrict (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains (⊤_ Scheme.{u}))
    (F : Scheme.{u}ᵒᵖ ⥤ Type u) (hF : Presieve.IsSheaf Scheme.fppfTopology F) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B (⊤_ Scheme.{u}) hZ)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).op ⋙ F) := by
  have hF' : Presheaf.IsSheaf Scheme.fppfTopology F :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F).2 hF
  have h1 : Presheaf.IsSheaf B.topology (B.inclusion.op ⋙ F) :=
    B.inclusion.op_comp_isSheaf_of_isSheaf B.topology Scheme.fppfTopology F hF'
  exact (Over.forget (B.obj hZ)).op_comp_isSheaf_of_isSheaf
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B (⊤_ Scheme.{u}) hZ) B.topology (B.inclusion.op ⋙ F) h1

/-- Shrink an étale surjective atlas `aE : yoneda.obj E ⟶ A` of a presheaf `A` admitting a
monomorphism `m : A ⟶ yoneda.obj M` into a coproduct `E'` of affine opens of `E` lying inside
`B` (assuming `B` contains `M` and `T` and `E ⟶ T` is locally of finite type). -/
private lemma shrink_etale_atlas_to_site
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {M T : Scheme.{u}} (hM : B.Contains M) (hT : B.Contains T)
    {A : Scheme.{u}ᵒᵖ ⥤ Type u} (m : A ⟶ yoneda.obj M) [Mono m]
    (E : Scheme.{u}) (aE : yoneda.obj E ⟶ A)
    (haE_et : MorphismProperty.presheaf @Etale.{u} aE)
    (haE_surj : MorphismProperty.presheaf @Surjective.{u} aE)
    (eT : E ⟶ T) [LocallyOfFiniteType eT] :
    ∃ (E' : Scheme.{u}) (ιE : E' ⟶ E),
      B.Contains E' ∧
      Etale ιE ∧
      MorphismProperty.presheaf @Etale.{u} (yoneda.map ιE ≫ aE) ∧
      MorphismProperty.presheaf @Surjective.{u} (yoneda.map ιE ≫ aE) := by
  classical
  let eM : E ⟶ M := yoneda.preimage (aE ≫ m)
  have heM : yoneda.map eM = aE ≫ m := yoneda.map_preimage _
  let I : Type u := { x : M // x ∈ Set.range eM }
  have hex : ∀ x : I, ∃ (e : E) (U : E.affineOpens), eM e = x.val ∧ e ∈ U.val := by
    rintro ⟨x, e, he⟩
    obtain ⟨U, hUaff, heU, -⟩ :=
      exists_isAffineOpen_mem_and_subset (X := E) (x := e) (U := (⊤ : E.Opens)) trivial
    exact ⟨e, ⟨U, hUaff⟩, he, heU⟩
  choose ept Uaff hept hmem using hex
  let Y : I → Scheme.{u} := fun x => (Uaff x).val.toScheme
  let E' : Scheme.{u} := ∐ Y
  let ιE : E' ⟶ E := Limits.Sigma.desc fun x => (Uaff x).val.ι
  have hE'_size : B.Contains E' := by
    let c : Cardinal.{u} := max (2 ^ (Stacks.AlgebraicGeometry.Scheme.size M)) (Stacks.AlgebraicGeometry.Scheme.size T)
    have hc_lt : c < B.cutoff :=
      max_lt (B.cutoff_isStrongPrelimit hM) hT
    have hℵ : ℵ₀ ≤ c := (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size T).trans (le_max_right _ _)
    have hI_le : Cardinal.mk I ≤ c :=
      ((Cardinal.mk_subtype_le _).trans (Stacks.AlgebraicGeometry.Scheme.mk_le_two_pow_size M)).trans (le_max_left _ _)
    have hY_le : ∀ x : I, (Stacks.AlgebraicGeometry.Scheme.size (Y x)) ≤ c := by
      intro x
      have : IsAffine (Y x) := (Uaff x).property
      have : CompactSpace (Y x) := inferInstance
      have : LocallyOfFiniteType ((Uaff x).val.ι ≫ eT) := inferInstance
      exact (Stacks.AlgebraicGeometry.Scheme.size_le_of_locallyOfFiniteType ((Uaff x).val.ι ≫ eT)).trans (le_max_right _ _)
    exact (Stacks.AlgebraicGeometry.schemeSize_coproduct_le Y c hℵ hI_le hY_le).trans_lt hc_lt
  have hιE_et : Etale ιE := by
    have : IsZariskiLocalAtSource (@Etale.{u}) :=
      AlgebraicGeometry.HasRingHomProperty.instIsZariskiLocalAtSource
    exact IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  have hrep_comp : yoneda.relativelyRepresentable (yoneda.map ιE ≫ aE) :=
    MorphismProperty.comp_mem _ _ _ (Functor.relativelyRepresentable.map yoneda ιE) haE_et.rep
  have hEt_comp : MorphismProperty.presheaf @Etale.{u} (yoneda.map ιE ≫ aE) := by
    have : MorphismProperty.IsStableUnderComposition (@Etale.{u}) :=
      (inferInstance : MorphismProperty.IsMultiplicative (@Etale.{u})).toIsStableUnderComposition
    exact (MorphismProperty.relative_isStableUnderComposition _).comp_mem _ _
      (presheaf_map_of_mem @Etale.{u} ιE hιE_et) haE_et
  have hSurj_comp : MorphismProperty.presheaf @Surjective.{u} (yoneda.map ιE ≫ aE) := by
    refine MorphismProperty.relative.of_exists fun T' g => ?_
    obtain ⟨K, p₂, p₁, hpb⟩ := hrep_comp g
    refine ⟨K, p₁, p₂, hpb, ?_⟩
    constructor
    intro y
    let K₀ := haE_surj.rep.pullback g
    let p₁₀ : K₀ ⟶ E := haE_surj.rep.fst' g
    let p₂₀ : K₀ ⟶ T' := haE_surj.rep.snd g
    have hp₂₀_surj : Surjective p₂₀ := haE_surj.property_snd g
    obtain ⟨z, hz⟩ := hp₂₀_surj.surj y
    let xM : I := ⟨eM (p₁₀ z), p₁₀ z, rfl⟩
    have hpt_eq : ((Uaff xM).val.ι ≫ eM) ⟨ept xM, hmem xM⟩ = (p₁₀ ≫ eM) z := hept xM
    obtain ⟨Ω, _, i₁, i₂, hi⟩ :=
      exists_common_field_of_eq_pt ((Uaff xM).val.ι ≫ eM) (p₁₀ ≫ eM) ⟨ept xM, hmem xM⟩ z hpt_eq
    let qE' : Spec (.of Ω) ⟶ E' :=
      i₁ ≫ (Y xM).fromSpecResidueField ⟨ept xM, hmem xM⟩ ≫ Sigma.ι Y xM
    have hqE'_ι : qE' ≫ ιE = i₁ ≫ (Y xM).fromSpecResidueField ⟨ept xM, hmem xM⟩ ≫ (Uaff xM).val.ι := by
      dsimp only [qE', ιE]
      rw [Category.assoc, Category.assoc, colimit.ι_desc]
      rfl
    let qT' : Spec (.of Ω) ⟶ T' := i₂ ≫ K₀.fromSpecResidueField z ≫ p₂₀
    have hq_compat : yoneda.map qE' ≫ (yoneda.map ιE ≫ aE) = yoneda.map qT' ≫ g := by
      rw [← cancel_mono m, Category.assoc, Category.assoc, Category.assoc, ← heM]
      have hL : yoneda.map qE' ≫ yoneda.map ιE ≫ yoneda.map eM = yoneda.map (qE' ≫ ιE ≫ eM) := by
        rw [← yoneda.map_comp, ← yoneda.map_comp]
      rw [hL, ← Category.assoc qE' ιE eM, hqE'_ι, Category.assoc, Category.assoc, hi]
      have hcond₀ : yoneda.map p₁₀ ≫ aE = yoneda.map p₂₀ ≫ g := (haE_surj.rep.isPullback' g).w
      calc yoneda.map (i₂ ≫ K₀.fromSpecResidueField z ≫ p₁₀ ≫ eM)
          = yoneda.map (i₂ ≫ K₀.fromSpecResidueField z) ≫ (yoneda.map p₁₀ ≫ yoneda.map eM) := by
            simp only [Functor.map_comp, Category.assoc]
        _ = yoneda.map (i₂ ≫ K₀.fromSpecResidueField z) ≫ (yoneda.map p₂₀ ≫ g) ≫ m := by
            rw [heM, ← Category.assoc (yoneda.map p₁₀) aE m, hcond₀]
        _ = yoneda.map qT' ≫ g ≫ m := by
            simp only [qT', Functor.map_comp, Category.assoc]
    let liftK : Spec (.of Ω) ⟶ K :=
      yoneda.preimage (hpb.lift (yoneda.map qE') (yoneda.map qT') hq_compat)
    have hlift_snd : liftK ≫ p₂ = qT' := yoneda.map_injective (by
      rw [yoneda.map_comp, yoneda.map_preimage, hpb.lift_snd])
    refine ⟨liftK (Classical.arbitrary (Spec (.of Ω))), ?_⟩
    have h1 := congrArg (fun f : Spec (.of Ω) ⟶ T' => f (Classical.arbitrary _)) hlift_snd
    rw [← Scheme.Hom.comp_apply, h1]
    dsimp only [qT']
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    have h2 : (K₀.fromSpecResidueField z) (i₂ (Classical.arbitrary _)) = z :=
      Scheme.fromSpecResidueField_apply z _
    rw [h2, hz]
  exact ⟨E', ιE, hE'_size, hιE_et, hEt_comp, hSurj_comp⟩

/-- If `m : F ⟶ G` is a monomorphism in a category with binary products, then `diag F` is the
pullback of `diag G` along `prod.map m m`. -/
private lemma isPullback_diag_of_mono {C : Type*} [Category C] [HasBinaryProducts C]
    {F G : C} (m : F ⟶ G) [Mono m] :
    IsPullback m (diag F) (diag G) (prod.map m m) := by
  have hcomm : m ≫ diag G = diag F ≫ prod.map m m := by
    apply prod.hom_ext <;> simp
  refine IsPullback.of_isLimit (c := PullbackCone.mk m (diag F) hcomm)
    (PullbackCone.isLimitAux' _ fun s => ?_)
  have hfst : s.snd ≫ prod.fst ≫ m = s.fst := by
    have := congrArg (· ≫ prod.fst) s.condition
    simpa [Category.assoc] using this.symm
  have hsnd : s.snd ≫ prod.snd ≫ m = s.fst := by
    have := congrArg (· ≫ prod.snd) s.condition
    simpa [Category.assoc] using this.symm
  have heq : s.snd ≫ prod.fst = s.snd ≫ prod.snd := by
    rw [← cancel_mono m, Category.assoc, Category.assoc, hfst, hsnd]
  refine ⟨s.snd ≫ prod.fst, by dsimp only [PullbackCone.mk_fst]; rw [Category.assoc, hfst], ?_, ?_⟩
  · apply prod.hom_ext <;> simp [heq]
  · intro l hl₁ _
    dsimp only [PullbackCone.mk_fst] at hl₁
    rw [← cancel_mono m, hl₁, Category.assoc, hfst]

public section

/-- Pure-Mathlib Stacks 04S6 bootstrap on all of `Scheme.{u}`: an fppf sheaf `P` admitting a
morphism `q : yoneda.obj V ⟶ P` from a scheme `V` whose base change along every `g : yoneda.obj T ⟶ P`
is an algebraic space with a flat, locally of finite presentation, surjective scheme atlas over
`T` is itself an algebraic space on all of `Scheme.{u}` (has representable diagonal and a
surjective étale scheme atlas). -/
public theorem isAlgebraicSpace_of_flat_surjective_spaceRep_chart
    (P : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hP_sheaf : Presieve.IsSheaf Scheme.fppfTopology P)
    (V : Scheme.{u}) (q : yoneda.obj V ⟶ P)
    (hRep : ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ P),
      ∃ (A : Scheme.{u}ᵒᵖ ⥤ Type u) (p₁ : A ⟶ yoneda.obj V) (p₂ : A ⟶ yoneda.obj T),
        IsPullback p₁ p₂ q g ∧
        Presieve.IsSheaf Scheme.fppfTopology A ∧
        (∃ (E : Scheme.{u}) (aE : yoneda.obj E ⟶ A),
          MorphismProperty.presheaf @Etale.{u} aE ∧
          MorphismProperty.presheaf @Surjective.{u} aE ∧
          Flat (yoneda.preimage (aE ≫ p₂)) ∧
          LocallyOfFinitePresentation (yoneda.preimage (aE ≫ p₂)) ∧
          Surjective (yoneda.preimage (aE ≫ p₂)))) :
    yoneda.relativelyRepresentable (diag P) ∧
    (∃ (U : Scheme.{u}) (aU : yoneda.obj U ⟶ P),
      MorphismProperty.presheaf @Etale.{u} aU ∧
      MorphismProperty.presheaf @Surjective.{u} aU) := by
  classical
  let Z : Scheme.{u} := ⊤_ Scheme.{u}
  let S₀ : Set Scheme.{u} := {Z, V}
  have : Small.{u} S₀ := inferInstance
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing S₀
  have hZ : B.Contains Z := hB Z (by simp [S₀])
  have hV : B.Contains V := hB V (by simp [S₀])
  let Q := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Z hZ
  have : Q.Full := Stacks.AlgebraicGeometry.BigFppfOver.instFullTerminalSchemeToScheme B hZ
  have : Q.Faithful := Stacks.AlgebraicGeometry.BigFppfOver.instFaithfulTerminalSchemeToScheme B hZ
  let P_B : (Stacks.AlgebraicGeometry.BigFppfOver B Z hZ)ᵒᵖ ⥤ Type u := Q.op ⋙ P
  let V_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ := siteObj B hZ hV
  let q_B : yoneda.obj V_B ⟶ P_B :=
    (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom ≫ Functor.whiskerLeft Q.op q
  have hP_B_sheaf : Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B Z hZ) P_B :=
    isSheaf_restrict B hZ P hP_sheaf
  -- Step 1: For any `T_B ∈ B` and `g_B : yoneda.obj T_B ⟶ P_B`, build the shrunken algebraic
  -- space `A_B ≅ pullback g_B q_B` in `B` together with its shrunken smooth surjective chart `E'_B`.
  have hFiber : ∀ (T_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) (g_B : yoneda.obj T_B ⟶ P_B),
      ∃ (A : Scheme.{u}ᵒᵖ ⥤ Type u) (p₁ : A ⟶ yoneda.obj V) (p₂ : A ⟶ yoneda.obj (Q.obj T_B))
        (E' : Scheme.{u}) (hE' : B.Contains E') (aE' : yoneda.obj E' ⟶ A),
        IsPullback p₁ p₂ q ((yonedaEquiv (F := P)).symm (yonedaEquiv (F := P_B) g_B)) ∧
        Stacks.AlgebraicGeometry.IsAlgebraicSpace B Z hZ (Q.op ⋙ A) ∧
        (∃ e : Q.op ⋙ A ≅ pullback g_B q_B,
          e.hom ≫ pullback.fst g_B q_B =
            Functor.whiskerLeft Q.op p₂ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B).inv ∧
          e.hom ≫ pullback.snd g_B q_B =
            Functor.whiskerLeft Q.op p₁ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv) ∧
        MorphismProperty.presheaf @Etale.{u} aE' ∧
        MorphismProperty.presheaf @Surjective.{u} aE' ∧
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf
          ((Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) (siteObj B hZ hE')).hom ≫ Functor.whiskerLeft Q.op aE') ∧
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q).presheaf
          ((Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) (siteObj B hZ hE')).hom ≫ Functor.whiskerLeft Q.op aE') ∧
        Flat (yoneda.preimage (aE' ≫ p₂)) ∧
        LocallyOfFinitePresentation (yoneda.preimage (aE' ≫ p₂)) ∧
        Surjective (yoneda.preimage (aE' ≫ p₂)) := by
    intro T_B g_B
    let T : Scheme.{u} := Q.obj T_B
    have hT : B.Contains T := T_B.left.property
    let g : yoneda.obj T ⟶ P := (yonedaEquiv (F := P)).symm (yonedaEquiv (F := P_B) g_B)
    have hg_B_eq : g_B = (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B).hom ≫ Functor.whiskerLeft Q.op g := by
      apply (yonedaEquiv (F := P_B)).injective
      change yonedaEquiv (F := P_B) g_B = P.map (𝟙 (op T)) (yonedaEquiv (F := P_B) g_B)
      rw [P.map_id]; rfl
    obtain ⟨A, p₁, p₂, hpb, hA_sheaf, E, aE, haE_et, haE_surj, hFlat, hLfp, hSurj⟩ := hRep T g
    let M : Scheme.{u} := pullback (terminal.from V) (terminal.from T)
    have hM : B.Contains M := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt (terminal.from V) (terminal.from T) hV hT
    let limM : IsLimit (PullbackCone.mk (yoneda.map (pullback.fst (terminal.from V) (terminal.from T)))
        (yoneda.map (pullback.snd (terminal.from V) (terminal.from T)))
        (by rw [← Functor.map_comp, ← Functor.map_comp, pullback.condition]) :
        PullbackCone (yoneda.map (terminal.from V)) (yoneda.map (terminal.from T))) :=
      isLimitPullbackConeMapOfIsLimit yoneda _ (pullbackIsPullback (terminal.from V) (terminal.from T))
    let m : A ⟶ yoneda.obj M :=
      limM.lift (PullbackCone.mk p₁ p₂ (by
        ext X a
        exact terminal.hom_ext _ _))
    have hm_fst : m ≫ yoneda.map (pullback.fst (terminal.from V) (terminal.from T)) = p₁ :=
      limM.fac _ WalkingCospan.left
    have hm_snd : m ≫ yoneda.map (pullback.snd (terminal.from V) (terminal.from T)) = p₂ :=
      limM.fac _ WalkingCospan.right
    have hm_mono : Mono m := by
      refine ⟨fun {W} f₁ f₂ hf => hpb.hom_ext ?_ ?_⟩
      · rw [← hm_fst, ← Category.assoc, ← Category.assoc, hf]
      · rw [← hm_snd, ← Category.assoc, ← Category.assoc, hf]
    have : Flat (yoneda.preimage (aE ≫ p₂)) := hFlat
    have : LocallyOfFinitePresentation (yoneda.preimage (aE ≫ p₂)) := hLfp
    have : LocallyOfFiniteType (yoneda.preimage (aE ≫ p₂)) := inferInstance
    obtain ⟨E', ιE, hE'_in_B, hιE_et, haE'_et, haE'_surj⟩ :=
      shrink_etale_atlas_to_site B hM hT m E aE haE_et haE_surj (yoneda.preimage (aE ≫ p₂))
    let aE' : yoneda.obj E' ⟶ A := yoneda.map ιE ≫ aE
    have hFlat' : Flat (yoneda.preimage (aE' ≫ p₂)) := by
      have heq : yoneda.preimage (aE' ≫ p₂) = ιE ≫ yoneda.preimage (aE ≫ p₂) :=
        yoneda.map_injective (by simp [aE', Functor.map_comp, Category.assoc])
      rw [heq]; infer_instance
    have hLfp' : LocallyOfFinitePresentation (yoneda.preimage (aE' ≫ p₂)) := by
      have heq : yoneda.preimage (aE' ≫ p₂) = ιE ≫ yoneda.preimage (aE ≫ p₂) :=
        yoneda.map_injective (by simp [aE', Functor.map_comp, Category.assoc])
      rw [heq]; infer_instance
    have hSurj' : Surjective (yoneda.preimage (aE' ≫ p₂)) := by
      have heq : yoneda.preimage (aE' ≫ p₂) = ιE ≫ yoneda.preimage (aE ≫ p₂) :=
        yoneda.map_injective (by simp [aE', Functor.map_comp, Category.assoc])
      constructor
      intro t
      obtain ⟨e, he⟩ := hSurj.surj t
      let g_e : yoneda.obj (Spec (E.residueField e)) ⟶ A :=
        yoneda.map (E.fromSpecResidueField e) ≫ aE
      let K := haE'_surj.rep.pullback g_e
      let k₁ : K ⟶ E' := haE'_surj.rep.fst' g_e
      let k₂ : K ⟶ Spec (E.residueField e) := haE'_surj.rep.snd g_e
      have hk₂_surj : Surjective k₂ := haE'_surj.property_snd g_e
      obtain ⟨z, -⟩ := hk₂_surj.surj (Classical.arbitrary _)
      refine ⟨k₁ z, ?_⟩
      have hcomm : k₁ ≫ yoneda.preimage (aE' ≫ p₂) = k₂ ≫ E.fromSpecResidueField e ≫
          yoneda.preimage (aE ≫ p₂) := by
        apply yoneda.map_injective
        simp only [Functor.map_comp, yoneda.map_preimage]
        have hpbK : yoneda.map k₁ ≫ aE' = yoneda.map k₂ ≫ g_e := (haE'_surj.rep.isPullback' g_e).w
        calc yoneda.map k₁ ≫ aE' ≫ p₂
            = (yoneda.map k₁ ≫ aE') ≫ p₂ := (Category.assoc _ _ _).symm
          _ = (yoneda.map k₂ ≫ g_e) ≫ p₂ := by rw [hpbK]
          _ = yoneda.map k₂ ≫ yoneda.map (E.fromSpecResidueField e) ≫ aE ≫ p₂ := by
              simp only [g_e, Category.assoc]
      have h1 := congrArg (fun f : K ⟶ T => f z) hcomm
      rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        Scheme.fromSpecResidueField_apply, he]
    let A_B : (Stacks.AlgebraicGeometry.BigFppfOver B Z hZ)ᵒᵖ ⥤ Type u := Q.op ⋙ A
    let E'_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ := siteObj B hZ hE'_in_B
    let aE'_B : yoneda.obj E'_B ⟶ A_B :=
      (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom ≫ Functor.whiskerLeft Q.op aE'
    let M_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ := siteObj B hZ hM
    let m_B : A_B ⟶ yoneda.obj M_B :=
      Functor.whiskerLeft Q.op m ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) M_B).inv
    have hm_B_mono : Mono m_B := by
      have hm_wh : Mono (Functor.whiskerLeft Q.op m) := by
        refine ⟨fun {W} f₁ f₂ hf => ?_⟩
        ext X x
        have h := congrArg (fun φ : W ⟶ Q.op ⋙ yoneda.obj M => φ.app X x) hf
        have h_inj : Function.Injective (m.app (Q.op.obj X)) := by
          intro a b hab
          have hmab : yonedaEquiv.symm a ≫ m = yonedaEquiv.symm b ≫ m := by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
            exact hab
          exact yonedaEquiv.symm.injective ((cancel_mono m).1 hmab)
        exact h_inj h
      exact ⟨fun f₁ f₂ hf => hm_wh.right_cancellation _ _
        ((IsIso.mono_of_iso (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) M_B).inv).right_cancellation _ _
          (by erw [Category.assoc, Category.assoc]; exact hf))⟩
    have hA_B_diag : yoneda.relativelyRepresentable (diag A_B) := by
      have hM_diag : yoneda.relativelyRepresentable (diag (yoneda.obj M_B)) :=
        Stacks.AlgebraicGeometry.relativelyRepresentable_diag_yoneda_obj B Z hZ M_B
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (isPullback_diag_of_mono m_B) hM_diag
    have hA_B_atlas : ∀ (P_sch : MorphismProperty Scheme.{u}) [P_sch.RespectsIso],
        MorphismProperty.presheaf P_sch aE' →
        (MorphismProperty.inverseImage P_sch Q).presheaf aE'_B := by
      intro P_sch _ hP_aE'
      refine MorphismProperty.relative.of_exists fun W_B γ_B => ?_
      let W : Scheme.{u} := Q.obj W_B
      have hW : B.Contains W := W_B.left.property
      let γ : yoneda.obj W ⟶ A := (yonedaEquiv (F := A)).symm (yonedaEquiv (F := A_B) γ_B)
      have hγ_B_eq : γ_B = (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) W_B).hom ≫ Functor.whiskerLeft Q.op γ := by
        apply (yonedaEquiv (F := A_B)).injective
        change yonedaEquiv (F := A_B) γ_B = A.map (𝟙 (op W)) (yonedaEquiv (F := A_B) γ_B)
        rw [A.map_id]; rfl
      let K : Scheme.{u} := hP_aE'.rep.pullback γ
      let k₁ : K ⟶ E' := hP_aE'.rep.fst' γ
      let k₂ : K ⟶ W := hP_aE'.rep.snd γ
      have hk₂_P : P_sch k₂ := hP_aE'.property_snd γ
      have hpbK : IsPullback (yoneda.map k₁) (yoneda.map k₂) aE' γ := hP_aE'.rep.isPullback' γ
      let e'M : E' ⟶ M := yoneda.preimage (aE' ≫ m)
      let wM : W ⟶ M := yoneda.preimage (γ ≫ m)
      have he'M : yoneda.map e'M = aE' ≫ m := yoneda.map_preimage _
      have hwM : yoneda.map wM = γ ≫ m := yoneda.map_preimage _
      have hpbKM : IsPullback k₁ k₂ e'M wM := by
        have h1 : IsPullback (yoneda.map k₁) (yoneda.map k₂) (yoneda.map e'M) (yoneda.map wM) := by
          have hcomm : yoneda.map k₁ ≫ yoneda.map e'M = yoneda.map k₂ ≫ yoneda.map wM := by
            calc yoneda.map k₁ ≫ yoneda.map e'M
                = (yoneda.map k₁ ≫ aE') ≫ m := by rw [he'M, ← Category.assoc]
              _ = (yoneda.map k₂ ≫ γ) ≫ m := by rw [hpbK.w]
              _ = yoneda.map k₂ ≫ yoneda.map wM := by rw [hwM, Category.assoc]
          refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hcomm)
            (PullbackCone.isLimitAux' _ fun s => ?_)
          have hs : s.fst ≫ aE' = s.snd ≫ γ := by
            rw [← cancel_mono m]
            calc (s.fst ≫ aE') ≫ m = s.fst ≫ yoneda.map e'M :=
                  (Category.assoc _ _ _).trans (congrArg (s.fst ≫ ·) he'M.symm)
              _ = s.snd ≫ yoneda.map wM := s.condition
              _ = (s.snd ≫ γ) ≫ m :=
                  (congrArg (s.snd ≫ ·) hwM).trans (Category.assoc _ _ _).symm
          refine ⟨hpbK.lift s.fst s.snd hs, hpbK.lift_fst _ _ _, hpbK.lift_snd _ _ _,
            fun hl₁ hl₂ => hpbK.hom_ext (hl₁.trans (hpbK.lift_fst _ _ _).symm)
              (hl₂.trans (hpbK.lift_snd _ _ _).symm)⟩
        have hcomm_sch : k₁ ≫ e'M = k₂ ≫ wM := yoneda.map_injective (by
          rw [yoneda.map_comp, yoneda.map_comp]; exact h1.w)
        refine IsPullback.of_isLimit (c := PullbackCone.mk k₁ k₂ hcomm_sch)
          (PullbackCone.isLimitAux' _ fun s => ?_)
        have hs : yoneda.map s.fst ≫ yoneda.map e'M = yoneda.map s.snd ≫ yoneda.map wM := by
          rw [← yoneda.map_comp, ← yoneda.map_comp, s.condition]
        refine ⟨yoneda.preimage (h1.lift (yoneda.map s.fst) (yoneda.map s.snd) hs),
          yoneda.map_injective (by
            dsimp only [PullbackCone.mk_fst]; rw [yoneda.map_comp, yoneda.map_preimage, h1.lift_fst]),
          yoneda.map_injective (by
            dsimp only [PullbackCone.mk_snd]; rw [yoneda.map_comp, yoneda.map_preimage, h1.lift_snd]),
          fun hl₁ hl₂ => yoneda.map_injective (by
            rw [yoneda.map_preimage]
            refine h1.hom_ext ?_ ?_
            · rw [h1.lift_fst, ← yoneda.map_comp]; exact congrArg yoneda.map hl₁
            · rw [h1.lift_snd, ← yoneda.map_comp]; exact congrArg yoneda.map hl₂)⟩
      have hK_in_B : B.Contains K := by
        change (Stacks.AlgebraicGeometry.Scheme.size K) < B.cutoff
        rw [Stacks.AlgebraicGeometry.Scheme.size_congr hpbKM.isoPullback]
        exact Stacks.AlgebraicGeometry.Scheme.size_pullback_lt e'M wM hE'_in_B hW
      let K_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ := siteObj B hZ hK_in_B
      let k₁_B : K_B ⟶ E'_B := mkOverHom (A := K_B) (C := E'_B) k₁
      let k₂_B : K_B ⟶ W_B := mkOverHom (A := K_B) (C := W_B) k₂
      have hk₁_B_map : Q.map k₁_B = k₁ := toScheme_mkOverHom (A := K_B) (C := E'_B) k₁
      have hk₂_B_map : Q.map k₂_B = k₂ := toScheme_mkOverHom (A := K_B) (C := W_B) k₂
      have hpbK_B : IsPullback (yoneda.map k₁_B) (yoneda.map k₂_B) aE'_B γ_B := by
        have hwh := isPullback_whiskerLeft Q hpbK
        have hnat_k₁ : yoneda.map k₁_B ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom =
            (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) K_B).hom ≫ Q.op.whiskerLeft (yoneda.map k₁) := by
          rw [← hk₁_B_map]; exact yonedaRestrictIso_naturality Q k₁_B
        have hnat_k₂ : yoneda.map k₂_B ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) W_B).hom =
            (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) K_B).hom ≫ Q.op.whiskerLeft (yoneda.map k₂) := by
          rw [← hk₂_B_map]; exact yonedaRestrictIso_naturality Q k₂_B
        have hcomm : yoneda.map k₁_B ≫ aE'_B = yoneda.map k₂_B ≫ γ_B := by
          calc yoneda.map k₁_B ≫ aE'_B
              = (yoneda.map k₁_B ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom) ≫ Q.op.whiskerLeft aE' := by
                dsimp only [aE'_B]; rw [Category.assoc]
            _ = (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) K_B).hom ≫ Q.op.whiskerLeft (yoneda.map k₁) ≫ Q.op.whiskerLeft aE' := by
                rw [hnat_k₁]; erw [Category.assoc]
            _ = (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) K_B).hom ≫ Q.op.whiskerLeft (yoneda.map k₂) ≫ Q.op.whiskerLeft γ :=
                congrArg ((Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) K_B).hom ≫ ·) hwh.w
            _ = (yoneda.map k₂_B ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) W_B).hom) ≫ Q.op.whiskerLeft γ := by
                erw [← Category.assoc, ← hnat_k₂]
            _ = yoneda.map k₂_B ≫ γ_B := by rw [Category.assoc, ← hγ_B_eq]
        refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hcomm)
          (PullbackCone.isLimitAux' _ fun s => ?_)
        have hsc : (s.fst ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom) ≫ Q.op.whiskerLeft aE' =
            (s.snd ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) W_B).hom) ≫ Q.op.whiskerLeft γ := by
          calc (s.fst ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom) ≫ Q.op.whiskerLeft aE'
              = s.fst ≫ aE'_B := by dsimp only [aE'_B]; rw [Category.assoc]
            _ = s.snd ≫ γ_B := s.condition
            _ = (s.snd ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) W_B).hom) ≫ Q.op.whiskerLeft γ := by
                exact (congrArg (s.snd ≫ ·) hγ_B_eq).trans (Category.assoc _ _ _).symm
        let l_wh : s.pt ⟶ Q.op ⋙ yoneda.obj K :=
          hwh.lift (s.fst ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom)
            (s.snd ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) W_B).hom) hsc
        refine ⟨l_wh ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) K_B).inv, ?_, ?_, ?_⟩
        · dsimp only [PullbackCone.mk_fst]
          rw [← Iso.cancel_iso_hom_right _ _ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B)]
          erw [Category.assoc, Category.assoc, hnat_k₁, Iso.inv_hom_id_assoc]
          exact hwh.lift_fst _ _ _
        · dsimp only [PullbackCone.mk_snd]
          rw [← Iso.cancel_iso_hom_right _ _ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) W_B)]
          erw [Category.assoc, Category.assoc, hnat_k₂, Iso.inv_hom_id_assoc]
          exact hwh.lift_snd _ _ _
        · intro m hl₁ hl₂
          dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hl₁ hl₂
          erw [Iso.eq_comp_inv]
          refine hwh.hom_ext ?_ ?_
          · erw [Category.assoc, ← hnat_k₁, ← Category.assoc, hl₁, hwh.lift_fst]
          · erw [Category.assoc, ← hnat_k₂, ← Category.assoc, hl₂, hwh.lift_snd]
      refine ⟨K_B, yoneda.map k₁_B, k₂_B, hpbK_B, ?_⟩
      change P_sch (Q.map k₂_B)
      rw [hk₂_B_map]
      exact hk₂_P
    have hA_B_et : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf
        aE'_B := hA_B_atlas @Etale.{u} haE'_et
    have hA_B_surj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q).presheaf
        aE'_B := hA_B_atlas @Surjective.{u} haE'_surj
    have hA_B_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Z hZ A_B :=
      ⟨isSheaf_restrict B hZ A hA_sheaf, hA_B_diag, ⟨E'_B, aE'_B, hA_B_surj, hA_B_et⟩⟩
    have hpb_B : IsPullback (Functor.whiskerLeft Q.op p₂ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B).inv)
        (Functor.whiskerLeft Q.op p₁ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv) g_B q_B := by
      have hwh := (isPullback_whiskerLeft Q hpb).flip
      have hcomm : (Functor.whiskerLeft Q.op p₂ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B).inv) ≫ g_B =
          (Functor.whiskerLeft Q.op p₁ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv) ≫ q_B := by
        calc (Q.op.whiskerLeft p₂ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B).inv) ≫ g_B
            = Q.op.whiskerLeft p₂ ≫ Q.op.whiskerLeft g := by
              rw [hg_B_eq, Category.assoc, Iso.inv_hom_id_assoc]
          _ = Q.op.whiskerLeft p₁ ≫ Q.op.whiskerLeft q := hwh.w
          _ = (Q.op.whiskerLeft p₁ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv) ≫ q_B := by
              dsimp only [q_B]
              erw [Category.assoc, Iso.inv_hom_id_assoc]
              rfl
      refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ hcomm)
        (PullbackCone.isLimitAux' _ fun s => ?_)
      have hsc : (s.fst ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B).hom) ≫ Q.op.whiskerLeft g =
          (s.snd ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom) ≫ Q.op.whiskerLeft q := by
        calc (s.fst ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B).hom) ≫ Q.op.whiskerLeft g
            = s.fst ≫ g_B := (Category.assoc _ _ _).trans (congrArg (s.fst ≫ ·) hg_B_eq.symm)
          _ = s.snd ≫ q_B := s.condition
          _ = (s.snd ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom) ≫ Q.op.whiskerLeft q := by
              dsimp only [q_B]; rw [Category.assoc]
      refine ⟨hwh.lift (s.fst ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B).hom)
          (s.snd ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom) hsc, ?_, ?_, ?_⟩
      · dsimp only [PullbackCone.mk_fst]
        rw [← Category.assoc, hwh.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · dsimp only [PullbackCone.mk_snd]
        calc hwh.lift _ _ hsc ≫ (Q.op.whiskerLeft p₁ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv)
            = (hwh.lift _ _ hsc ≫ Q.op.whiskerLeft p₁) ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv :=
              (Category.assoc _ _ _).symm
          _ = (s.snd ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom) ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv := by
              exact congrArg (· ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv) (hwh.lift_snd _ _ _)
          _ = s.snd := by rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      · intro m hl₁ hl₂
        dsimp only [PullbackCone.mk_fst, PullbackCone.mk_snd] at hl₁ hl₂
        refine hwh.hom_ext ?_ ?_
        · rw [hwh.lift_fst, ← hl₁, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        · have h1 : m ≫ Q.op.whiskerLeft p₁ =
              (m ≫ Q.op.whiskerLeft p₁ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv) ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom := by
            erw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
          have h2 : (m ≫ Q.op.whiskerLeft p₁ ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv) ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom =
              s.snd ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom := congrArg (· ≫ _) hl₂
          exact h1.trans (h2.trans (hwh.lift_snd _ _ _).symm)
    let e_pb : A_B ≅ pullback g_B q_B := hpb_B.isoPullback
    exact ⟨A, p₁, p₂, E', hE'_in_B, aE', hpb, hA_B_alg,
      ⟨e_pb, hpb_B.isoPullback_hom_fst, hpb_B.isoPullback_hom_snd⟩,
      haE'_et, haE'_surj, hA_B_et, hA_B_surj, hFlat', hLfp', hSurj'⟩
  -- Step 2: Check `IsRepresentableByAlgebraicSpaces`, `surjective`, `flat`, `lfp` for `q_B`.
  have hq_rep : Stacks.AlgebraicGeometry.Space.IsRepresentableByAlgebraicSpaces B Z hZ q_B := by
    intro T_B g_B
    obtain ⟨_, _, _, _, _, _, _, hA_B_alg, ⟨e_pb, _, _⟩, -⟩ := hFiber T_B g_B
    exact Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_of_iso B Z hZ e_pb hA_B_alg
  have hq_flat : Stacks.AlgebraicGeometry.Space.HasProperty B Z hZ (Stacks.AlgebraicGeometry.Space.flatProperty B Z hZ) q_B hq_rep := by
    intro T_B g_B
    obtain ⟨A, p₁, p₂, E', hE', aE', _, hA_B_alg, ⟨e, he_fst, _⟩,
      _, _, hA_et, hA_surj, hFlat', _, _⟩ := hFiber T_B g_B
    change Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B Z hZ (@Flat.{u} : MorphismProperty Scheme.{u})
      (pullback.fst g_B q_B)
    rw [Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B Z hZ
      (@Flat.{u} : MorphismProperty Scheme.{u}) Stacks.AlgebraicGeometry.Flat.isEtaleLocalOnSourceAndTarget
      (hq_rep T_B g_B) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Z hZ T_B)]
    let E'_B := siteObj B hZ hE'
    let aE'_B : yoneda.obj E'_B ⟶ Q.op ⋙ A :=
      (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom ≫ Functor.whiskerLeft Q.op aE'
    let h_map : E'_B ⟶ T_B := mkOverHom (yoneda.preimage (aE' ≫ p₂))
    have hcomm : yoneda.map h_map ≫ 𝟙 (yoneda.obj T_B) =
        (aE'_B ≫ e.hom) ≫ pullback.fst g_B q_B := by
      rw [Category.comp_id, Category.assoc, he_fst]
      dsimp only [aE'_B]
      rw [← Iso.cancel_iso_hom_right _ _ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B),
        yonedaRestrictIso_naturality, toScheme_mkOverHom, yoneda.map_preimage,
        Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg ((Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom ≫ ·) (Functor.whiskerLeft_comp Q.op aE' p₂)
    have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).ContainsIdentities :=
      ⟨fun X => by change Etale (Q.map (𝟙 X)); rw [Q.map_id]; infer_instance⟩
    have hEt_id : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf
        (𝟙 (yoneda.obj T_B)) :=
      Stacks.CategoryTheory.MorphismProperty.presheaf_id _ _
    refine ⟨E'_B, T_B, aE'_B ≫ e.hom, 𝟙 (yoneda.obj T_B), h_map,
      MorphismProperty.RespectsIso.postcomp _ e.hom aE'_B hA_et,
      hEt_id,
      MorphismProperty.RespectsIso.postcomp _ e.hom aE'_B hA_surj,
      hcomm, ?_⟩
    change Flat (Q.map h_map)
    rw [toScheme_mkOverHom]
    exact hFlat'
  have hq_lfp : Stacks.AlgebraicGeometry.Space.HasProperty B Z hZ
      (Stacks.AlgebraicGeometry.Space.locallyOfFinitePresentationProperty B Z hZ) q_B hq_rep := by
    intro T_B g_B
    obtain ⟨A, p₁, p₂, E', hE', aE', _, hA_B_alg, ⟨e, he_fst, _⟩,
      _, _, hA_et, hA_surj, _, hLfp', _⟩ := hFiber T_B g_B
    change Stacks.AlgebraicGeometry.Space.HoldsOnEveryEtaleChart B Z hZ
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      (pullback.fst g_B q_B)
    rw [Stacks.AlgebraicGeometry.Space.holdsOnEveryEtaleChart_iff_surjectiveChart B Z hZ
      (@LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
      Stacks.AlgebraicGeometry.LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget
      (hq_rep T_B g_B) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B Z hZ T_B)]
    let E'_B := siteObj B hZ hE'
    let aE'_B : yoneda.obj E'_B ⟶ Q.op ⋙ A :=
      (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom ≫ Functor.whiskerLeft Q.op aE'
    let h_map : E'_B ⟶ T_B := mkOverHom (yoneda.preimage (aE' ≫ p₂))
    have hcomm : yoneda.map h_map ≫ 𝟙 (yoneda.obj T_B) =
        (aE'_B ≫ e.hom) ≫ pullback.fst g_B q_B := by
      rw [Category.comp_id, Category.assoc, he_fst]
      dsimp only [aE'_B]
      rw [← Iso.cancel_iso_hom_right _ _ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B),
        yonedaRestrictIso_naturality, toScheme_mkOverHom, yoneda.map_preimage,
        Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg ((Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom ≫ ·) (Functor.whiskerLeft_comp Q.op aE' p₂)
    have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).ContainsIdentities :=
      ⟨fun X => by change Etale (Q.map (𝟙 X)); rw [Q.map_id]; infer_instance⟩
    have hEt_id : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf
        (𝟙 (yoneda.obj T_B)) :=
      Stacks.CategoryTheory.MorphismProperty.presheaf_id _ _
    refine ⟨E'_B, T_B, aE'_B ≫ e.hom, 𝟙 (yoneda.obj T_B), h_map,
      MorphismProperty.RespectsIso.postcomp _ e.hom aE'_B hA_et,
      hEt_id,
      MorphismProperty.RespectsIso.postcomp _ e.hom aE'_B hA_surj,
      hcomm, ?_⟩
    change LocallyOfFinitePresentation (Q.map h_map)
    rw [toScheme_mkOverHom]
    exact hLfp'
  have hq_surj : Stacks.AlgebraicGeometry.Space.HasProperty B Z hZ (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B Z hZ) q_B hq_rep := by
    intro T_B g_B
    obtain ⟨A, p₁, p₂, E', hE', aE', _, _, ⟨e, he_fst, _⟩,
      _, _, _, _, _, _, hSurj'⟩ := hFiber T_B g_B
    let E'_B := siteObj B hZ hE'
    let aE'_B : yoneda.obj E'_B ⟶ Q.op ⋙ A :=
      (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom ≫ Functor.whiskerLeft Q.op aE'
    let h_map : E'_B ⟶ T_B := mkOverHom (yoneda.preimage (aE' ≫ p₂))
    have hcomm : yoneda.map h_map = (aE'_B ≫ e.hom) ≫ pullback.fst g_B q_B := by
      rw [Category.assoc, he_fst]
      dsimp only [aE'_B]
      rw [← Iso.cancel_iso_hom_right _ _ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) T_B),
        yonedaRestrictIso_naturality, toScheme_mkOverHom, yoneda.map_preimage,
        Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact congrArg ((Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) E'_B).hom ≫ ·) (Functor.whiskerLeft_comp Q.op aE' p₂)
    have h_pts_surj : Function.Surjective (Stacks.AlgebraicGeometry.Space.pointsMap B Z hZ (yoneda.obj E'_B) (yoneda.map h_map)) := by
      rw [← Stacks.AlgebraicGeometry.Space.surjective_yonedaMap_iff_surjective_pointsMap]
      exact presheaf_map_of_mem
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q)
        h_map (by change Surjective (Q.map h_map); rw [toScheme_mkOverHom]; exact hSurj')
    intro y
    obtain ⟨x, hx⟩ := h_pts_surj y
    refine ⟨Stacks.AlgebraicGeometry.Space.pointsMap B Z hZ (yoneda.obj E'_B) (aE'_B ≫ e.hom) x, ?_⟩
    have hcomp := congrFun (Stacks.AlgebraicGeometry.Space.pointsMap_comp B Z hZ (yoneda.obj E'_B)
      (aE'_B ≫ e.hom) (pullback.fst g_B q_B)) x
    dsimp only [Function.comp_apply] at hcomp
    exact hcomp.symm.trans (by rw [← hcomm]; exact hx)
  -- Step 3: Apply Stacks 04S6 (`isAlgebraicSpace_of_flat_scheme_chart`)!
  have hP_B_alg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B Z hZ P_B :=
    Stacks.AlgebraicGeometry.Space.isAlgebraicSpace_of_flat_scheme_chart B Z hZ hP_B_sheaf V_B q_B
      hq_rep hq_surj hq_flat hq_lfp
  -- Step 4: Unpack the étale atlas `U_B ⟶ P_B` and its kernel pair `R_B ⇉ U_B`.
  obtain ⟨U_B, a_B, ha_B_surj, ha_B_et⟩ := hP_B_alg.exists_atlas
  let U : Scheme.{u} := Q.obj U_B
  have hU : B.Contains U := U_B.left.property
  let a_glob : yoneda.obj U ⟶ P := (yonedaEquiv (F := P)).symm (yonedaEquiv (F := P_B) a_B)
  have ha_B_eq : a_B = (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) U_B).hom ≫ Functor.whiskerLeft Q.op a_glob := by
    apply (yonedaEquiv (F := P_B)).injective
    change yonedaEquiv (F := P_B) a_B = P.map (𝟙 (op U)) (yonedaEquiv (F := P_B) a_B)
    rw [P.map_id]; rfl
  let R_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ := ha_B_et.rep.pullback a_B
  let t_B : R_B ⟶ U_B := ha_B_et.rep.fst' a_B
  let s_B : R_B ⟶ U_B := ha_B_et.rep.snd a_B
  have hpb_R : IsPullback (yoneda.map t_B) (yoneda.map s_B) a_B a_B := ha_B_et.rep.isPullback' a_B
  let R : Scheme.{u} := Q.obj R_B
  let t : R ⟶ U := Q.map t_B
  let s : R ⟶ U := Q.map s_B
  have hEtS : Etale s := ha_B_et.property_snd a_B
  have hEtT : Etale t := ha_B_et.property a_B (yoneda.map s_B) t_B hpb_R.flip
  have hts_glob : yoneda.map t ≫ a_glob = yoneda.map s ≫ a_glob := by
    apply (yonedaEquiv (F := P)).injective
    have h1 : a_B.app (op R_B) t_B = a_B.app (op R_B) s_B := by
      have := congrArg (fun φ => (yonedaEquiv (F := P_B)) φ) hpb_R.w
      simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using this
    rw [ha_B_eq] at h1
    change a_glob.app (op R) t = a_glob.app (op R) s at h1
    simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using h1
  -- Kernel pair universal property on all objects in `B`.
  have hR_univ_B : ∀ (W_B : Stacks.AlgebraicGeometry.BigFppfOver B Z hZ) (u₁ u₂ : Q.obj W_B ⟶ U),
      yoneda.map u₁ ≫ a_glob = yoneda.map u₂ ≫ a_glob →
      ∃! r : Q.obj W_B ⟶ R, r ≫ t = u₁ ∧ r ≫ s = u₂ := by
    intro W_B u₁ u₂ hu
    have hcomm : yoneda.map (mkOverHom (A := W_B) (C := U_B) u₁) ≫ a_B =
        yoneda.map (mkOverHom (A := W_B) (C := U_B) u₂) ≫ a_B := by
      rw [ha_B_eq, ← Category.assoc, yonedaRestrictIso_naturality, toScheme_mkOverHom,
        ← Category.assoc, yonedaRestrictIso_naturality, toScheme_mkOverHom,
        Category.assoc, Category.assoc, ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, hu]
    let r_B : W_B ⟶ R_B := Yoneda.fullyFaithful.preimage (hpb_R.lift _ _ hcomm)
    have hr₁ : r_B ≫ t_B = mkOverHom u₁ := Yoneda.fullyFaithful.map_injective (by
      rw [Functor.map_comp, Yoneda.fullyFaithful.map_preimage, hpb_R.lift_fst])
    have hr₂ : r_B ≫ s_B = mkOverHom u₂ := Yoneda.fullyFaithful.map_injective (by
      rw [Functor.map_comp, Yoneda.fullyFaithful.map_preimage, hpb_R.lift_snd])
    refine ⟨Q.map r_B, ⟨by rw [← Q.map_comp, hr₁, toScheme_mkOverHom],
      by rw [← Q.map_comp, hr₂, toScheme_mkOverHom]⟩, ?_⟩
    rintro r' ⟨hr'₁, hr'₂⟩
    have hr'_B : mkOverHom (A := W_B) (C := R_B) r' = r_B := by
      apply Yoneda.fullyFaithful.map_injective
      refine hpb_R.hom_ext ?_ ?_
      · rw [← Functor.map_comp, Yoneda.fullyFaithful.map_preimage, hpb_R.lift_fst]
        congr 1; exact Q.map_injective (by rw [Q.map_comp, toScheme_mkOverHom, hr'₁, toScheme_mkOverHom])
      · rw [← Functor.map_comp, Yoneda.fullyFaithful.map_preimage, hpb_R.lift_snd]
        congr 1; exact Q.map_injective (by rw [Q.map_comp, toScheme_mkOverHom, hr'₂, toScheme_mkOverHom])
    calc r' = Q.map (mkOverHom (A := W_B) (C := R_B) r') := (toScheme_mkOverHom r').symm
      _ = Q.map r_B := congrArg Q.map hr'_B
  -- Step 5: `t, s : R ⟶ U` is an étale equivalence relation in `Scheme.{u}`!
  have hMono_ts : Mono (pullback.lift t s (terminal.hom_ext _ _) : R ⟶ pullback (terminal.from U) (terminal.from U)) := by
    refine ⟨fun {W} f₁ f₂ hf => ?_⟩
    have hf₁ : f₁ ≫ t = f₂ ≫ t := by
      have := congrArg (· ≫ pullback.fst (terminal.from U) (terminal.from U)) hf
      simpa [Category.assoc] using this
    have hf₂ : f₁ ≫ s = f₂ ≫ s := by
      have := congrArg (· ≫ pullback.snd (terminal.from U) (terminal.from U)) hf
      simpa [Category.assoc] using this
    let m_ts : R ⟶ pullback (terminal.from U) (terminal.from U) :=
      pullback.lift t s (terminal.hom_ext _ _)
    let P_ts := pullback m_ts m_ts
    have hP_ts_B : B.Contains P_ts := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt m_ts m_ts R_B.left.property R_B.left.property
    let P_ts_B := siteObj B hZ hP_ts_B
    have hp12 : pullback.fst m_ts m_ts = pullback.snd m_ts m_ts := by
      have h1 : pullback.fst m_ts m_ts ≫ t = pullback.snd m_ts m_ts ≫ t := by
        have := congrArg (· ≫ pullback.fst (terminal.from U) (terminal.from U)) (pullback.condition (f := m_ts) (g := m_ts))
        simpa [m_ts, Category.assoc] using this
      have h2 : pullback.fst m_ts m_ts ≫ s = pullback.snd m_ts m_ts ≫ s := by
        have := congrArg (· ≫ pullback.snd (terminal.from U) (terminal.from U)) (pullback.condition (f := m_ts) (g := m_ts))
        simpa [m_ts, Category.assoc] using this
      obtain ⟨r0, -, huniq⟩ := hR_univ_B P_ts_B (pullback.fst m_ts m_ts ≫ t) (pullback.fst m_ts m_ts ≫ s) (by
        change yoneda.map (pullback.fst m_ts m_ts ≫ t) ≫ a_glob =
          yoneda.map (pullback.fst m_ts m_ts ≫ s) ≫ a_glob
        rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hts_glob])
      exact (huniq _ ⟨rfl, rfl⟩).trans (huniq _ ⟨h1.symm, h2.symm⟩).symm
    let l : W ⟶ P_ts := pullback.lift f₁ f₂ hf
    calc f₁ = l ≫ pullback.fst m_ts m_ts := (pullback.lift_fst f₁ f₂ hf).symm
      _ = l ≫ pullback.snd m_ts m_ts := by rw [hp12]
      _ = f₂ := pullback.lift_snd f₁ f₂ hf
  have hEq : IsEquivalenceRelation t s := by
    obtain ⟨refl_r, ⟨hrefl₁, hrefl₂⟩, _⟩ := hR_univ_B U_B (𝟙 U) (𝟙 U) rfl
    obtain ⟨symm_r, ⟨hsymm₁, hsymm₂⟩, _⟩ := hR_univ_B R_B s t hts_glob.symm
    let RR := pullback s t
    have hRR_B : B.Contains RR := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt s t R_B.left.property R_B.left.property
    let RR_B := siteObj B hZ hRR_B
    obtain ⟨trans_r, ⟨htrans₁, htrans₂⟩, _⟩ := hR_univ_B RR_B (pullback.fst s t ≫ t) (pullback.snd s t ≫ s) (by
      change yoneda.map (pullback.fst s t ≫ t) ≫ a_glob =
        yoneda.map (pullback.snd s t ≫ s) ≫ a_glob
      rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hts_glob,
        ← Category.assoc, ← yoneda.map_comp, pullback.condition, yoneda.map_comp,
        Category.assoc, hts_glob])
    have hrc : ∀ {W : Scheme.{u}} (g₁ g₂ : W ⟶ R),
        g₁ ≫ t = g₂ ≫ t → g₁ ≫ s = g₂ ≫ s → g₁ = g₂ := by
      intro W g₁ g₂ h₁ h₂
      let m_ts : R ⟶ pullback (terminal.from U) (terminal.from U) :=
        pullback.lift t s (terminal.hom_ext _ _)
      have hcomp : g₁ ≫ m_ts = g₂ ≫ m_ts := by
        apply pullback.hom_ext
        · simp only [m_ts, Category.assoc, pullback.lift_fst, h₁]
        · simp only [m_ts, Category.assoc, pullback.lift_snd, h₂]
      exact hMono_ts.right_cancellation g₁ g₂ hcomp
    refine ⟨⟨{
      right_cancellation := fun {W} g₁ g₂ h₁ h₂ => hrc g₁ g₂ h₁ h₂
      r := refl_r
      reflexivity₁ := hrefl₁
      reflexivity₂ := hrefl₂
      s := symm_r
      symmetry₁ := hsymm₁
      symmetry₂ := hsymm₂
      c := PullbackCone.mk (pullback.fst s t) (pullback.snd s t) pullback.condition
      isLimit := pullbackIsPullback s t
      t := trans_r
      transitivity₁ := htrans₁
      transitivity₂ := htrans₂ }⟩⟩
  -- Step 6: Build the global algebraic space `Q_glob` on all of `Scheme.{u}` via Stacks 02WW!
  obtain ⟨Q_glob, q_glob, hQ_sheaf_pr, hQ_diag, hQ_et, hQ_surj, hQ_kp⟩ :=
    Stacks02WWBridge.etaleEquivRel_quotientGeneral_mathlib s t hEq hEtS hEtT
  have hQ_sheaf : Presieve.IsSheaf Scheme.fppfTopology Q_glob :=
    (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology Q_glob).1 hQ_sheaf_pr
  -- Step 7: Build `φ : Q_glob ⟶ P` with `q_glob ≫ φ = a_glob`.
  have hφ_ex : ∀ (T : Scheme.{u}) (x : Q_glob.obj (op T)),
      ∃! y : P.obj (op T),
        ∀ (W : Scheme.{u}) (k : W ⟶ T) (u : W ⟶ U),
          q_glob.app (op W) u = Q_glob.map k.op x →
          P.map k.op y = a_glob.app (op W) u := by
    intro T x
    let g_x : yoneda.obj T ⟶ Q_glob := yonedaEquiv.symm x
    let T' : Scheme.{u} := hQ_surj.rep.pullback g_x
    let u₀ : T' ⟶ U := hQ_surj.rep.fst' g_x
    let p₀ : T' ⟶ T := hQ_surj.rep.snd g_x
    have hp₀_et : Etale p₀ := hQ_et.property_snd g_x
    have hp₀_surj : Surjective p₀ := hQ_surj.property_snd g_x
    have hpb₀ : yoneda.map u₀ ≫ q_glob = yoneda.map p₀ ≫ g_x := (hQ_surj.rep.isPullback' g_x).w
    have h_u₀ : q_glob.app (op T') u₀ = Q_glob.map p₀.op x := by
      have h := congrArg yonedaEquiv hpb₀
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← yonedaEquiv_naturality,
        Equiv.apply_symm_apply] at h
      exact h
    have hcompat : ∀ ⦃W : Scheme.{u}⦄ (k₁ k₂ : W ⟶ T'), k₁ ≫ p₀ = k₂ ≫ p₀ →
        P.map k₁.op (a_glob.app (op T') u₀) = P.map k₂.op (a_glob.app (op T') u₀) := by
      intro W k₁ k₂ hk
      have hqeq : yoneda.map (k₁ ≫ u₀) ≫ q_glob = yoneda.map (k₂ ≫ u₀) ≫ q_glob := by
        rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
          Category.assoc, hpb₀, ← Category.assoc, ← Category.assoc,
          ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hk]
      let rW : W ⟶ R := yoneda.preimage (hQ_kp.lift (yoneda.map (k₁ ≫ u₀)) (yoneda.map (k₂ ≫ u₀)) hqeq)
      have hr₁ : rW ≫ t = k₁ ≫ u₀ := yoneda.map_injective (by
        rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, hQ_kp.lift_fst])
      have hr₂ : rW ≫ s = k₂ ≫ u₀ := yoneda.map_injective (by
        rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, hQ_kp.lift_snd])
      have h1 : P.map k₁.op (a_glob.app (op T') u₀) = a_glob.app (op W) (k₁ ≫ u₀) :=
        (a_glob.naturality_apply k₁.op u₀).symm
      have h2 : P.map k₂.op (a_glob.app (op T') u₀) = a_glob.app (op W) (k₂ ≫ u₀) :=
        (a_glob.naturality_apply k₂.op u₀).symm
      rw [h1, h2, ← hr₁, ← hr₂]
      have hts := congrArg yonedaEquiv
        (show yoneda.map (rW ≫ t) ≫ a_glob = yoneda.map (rW ≫ s) ≫ a_glob by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            Category.assoc, Category.assoc, hts_glob])
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hts
      exact hts
    obtain ⟨y, hy, _⟩ := (Presieve.isSheafFor_singleton.mp
      (hP_sheaf.isSheafFor _ (Precoverage.generate_mem_toGrothendieck p₀.singleton_mem_fppfPrecoverage)))
      (a_glob.app (op T') u₀) (fun {W} k₁ k₂ hk => hcompat k₁ k₂ hk)
    have hy_all : ∀ (W : Scheme.{u}) (k : W ⟶ T) (u : W ⟶ U),
        q_glob.app (op W) u = Q_glob.map k.op x → P.map k.op y = a_glob.app (op W) u := by
      intro W k u hku
      let W' := pullback k p₀
      have : Etale (pullback.fst k p₀) := inferInstance
      have : Surjective (pullback.fst k p₀) := inferInstance
      apply HodgeAtoms.Stack.fppf_single_cover_separated (p := pullback.fst k p₀)
        inferInstance inferInstance inferInstance hP_sheaf
      change P.map (pullback.fst k p₀).op _ = P.map (pullback.fst k p₀).op _
      rw [← P.map_comp_apply, ← op_comp, pullback.condition, op_comp, P.map_comp_apply, hy]
      have hqeq : yoneda.map (pullback.snd k p₀ ≫ u₀) ≫ q_glob =
          yoneda.map (pullback.fst k p₀ ≫ u) ≫ q_glob := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
        have ha : q_glob.app (op W') (pullback.snd k p₀ ≫ u₀) =
            Q_glob.map (pullback.snd k p₀).op (q_glob.app (op T') u₀) :=
          q_glob.naturality_apply (pullback.snd k p₀).op u₀
        have hb : q_glob.app (op W') (pullback.fst k p₀ ≫ u) =
            Q_glob.map (pullback.fst k p₀).op (q_glob.app (op W) u) :=
          q_glob.naturality_apply (pullback.fst k p₀).op u
        rw [ha, hb, h_u₀, hku, ← Q_glob.map_comp_apply, ← Q_glob.map_comp_apply,
          ← op_comp, ← op_comp, pullback.condition]
      let rW' : W' ⟶ R := yoneda.preimage (hQ_kp.lift _ _ hqeq)
      have hr₁ : rW' ≫ t = pullback.snd k p₀ ≫ u₀ := yoneda.map_injective (by
        rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, hQ_kp.lift_fst])
      have hr₂ : rW' ≫ s = pullback.fst k p₀ ≫ u := yoneda.map_injective (by
        rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage, hQ_kp.lift_snd])
      rw [← a_glob.naturality_apply (pullback.snd k p₀).op u₀,
        ← a_glob.naturality_apply (pullback.fst k p₀).op u]
      change a_glob.app (op W') (pullback.snd k p₀ ≫ u₀) = a_glob.app (op W') (pullback.fst k p₀ ≫ u)
      rw [← hr₁, ← hr₂]
      have hts := congrArg yonedaEquiv
        (show yoneda.map (rW' ≫ t) ≫ a_glob = yoneda.map (rW' ≫ s) ≫ a_glob by
          rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
            Category.assoc, Category.assoc, hts_glob])
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_comp, yonedaEquiv_yoneda_map] at hts
      exact hts
    refine ⟨y, hy_all, fun y' hy' => ?_⟩
    apply HodgeAtoms.Stack.fppf_single_cover_separated (p := p₀)
      inferInstance inferInstance inferInstance hP_sheaf
    change P.map p₀.op _ = P.map p₀.op _
    rw [hy' T' p₀ u₀ h_u₀, hy]
  let φ : Q_glob ⟶ P :=
    { app := fun T => TypeCat.ofHom fun x => (hφ_ex T.unop x).choose
      naturality := fun T₁ T₂ f => by
        ext x
        change (hφ_ex T₂.unop (Q_glob.map f x)).choose = P.map f (hφ_ex T₁.unop x).choose
        refine ((hφ_ex T₂.unop (Q_glob.map f x)).choose_spec.2 (P.map f (hφ_ex T₁.unop x).choose) ?_).symm
        intro W k u hku
        rw [← P.map_comp_apply, show f ≫ k.op = (k ≫ f.unop).op from rfl]
        exact (hφ_ex T₁.unop x).choose_spec.1 W (k ≫ f.unop) u
          (by simpa [op_comp, Q_glob.map_comp_apply] using hku) }
  have hqφ : q_glob ≫ φ = a_glob := by
    ext T u
    have hspec := (hφ_ex T.unop (q_glob.app T u)).choose_spec.1 T.unop (𝟙 T.unop) u (by simp)
    simpa [φ] using hspec
  -- Step 8: Build the fixed scheme `Z₀ ∈ B` with `zV : Z₀ ⟶ V` étale surjective and `zU : Z₀ ⟶ U`,
  -- plus `M_Z := pullback zV zV ∈ B` with `μ : M_Z ⟶ R`, to prove `φ` is an isomorphism on ALL schemes!
  obtain ⟨A_U, p₁_U, p₂_U, Z₀, hZ₀_in_B, aZ₀, hpb_U, hA_U_alg, ⟨e_U, he_U_fst, he_U_snd⟩,
    haZ₀_et, haZ₀_surj, hA_U_et, hA_U_surj, _, _⟩ := hFiber U_B a_B
  let zV : Z₀ ⟶ V := yoneda.preimage (aZ₀ ≫ p₁_U)
  let zU : Z₀ ⟶ U := yoneda.preimage (aZ₀ ≫ p₂_U)
  have hzV_eq : yoneda.map zV = aZ₀ ≫ p₁_U := yoneda.map_preimage _
  have hzU_eq : yoneda.map zU = aZ₀ ≫ p₂_U := yoneda.map_preimage _
  have hz_compat : yoneda.map zV ≫ q = yoneda.map zU ≫ a_glob := by
    rw [hzV_eq, hzU_eq, Category.assoc, Category.assoc]
    exact congrArg (aZ₀ ≫ ·) hpb_U.w
  have hzV_et_surj : Etale zV ∧ Surjective zV := by
    have hpb_snd_et : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q).presheaf
        (pullback.snd a_B q_B) :=
      (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
        (IsPullback.of_hasPullback a_B q_B) ha_B_et
    have hpb_snd_surj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q).presheaf
        (pullback.snd a_B q_B) :=
      (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
        (IsPullback.of_hasPullback a_B q_B) ha_B_surj
    let Z₀_B := siteObj B hZ hZ₀_in_B
    let aZ₀_B : yoneda.obj Z₀_B ⟶ Q.op ⋙ A_U :=
      (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) Z₀_B).hom ≫ Functor.whiskerLeft Q.op aZ₀
    have hzV_B_map : Q.map (mkOverHom (A := Z₀_B) (C := V_B) zV) = zV :=
      toScheme_mkOverHom (A := Z₀_B) (C := V_B) zV
    have hcomp_eq : (aZ₀_B ≫ e_U.hom) ≫ pullback.snd a_B q_B = yoneda.map (mkOverHom (A := Z₀_B) (C := V_B) zV) := by
      rw [Category.assoc, he_U_snd]
      dsimp only [aZ₀_B]
      have hnat_zV : yoneda.map (mkOverHom (A := Z₀_B) (C := V_B) zV) ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom =
          (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) Z₀_B).hom ≫ Q.op.whiskerLeft (yoneda.map zV) := by
        have h := yonedaRestrictIso_naturality Q (mkOverHom (A := Z₀_B) (C := V_B) zV)
        rw [hzV_B_map] at h
        exact h
      rw [← Iso.cancel_iso_hom_right _ _ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B), hnat_zV]
      have h1 : (((Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) Z₀_B).hom ≫ Q.op.whiskerLeft aZ₀) ≫
            Q.op.whiskerLeft p₁_U ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).inv) ≫ (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) V_B).hom =
          (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) Z₀_B).hom ≫ Q.op.whiskerLeft (aZ₀ ≫ p₁_U) := by
        erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
          ← Functor.whiskerLeft_comp]
        rfl
      exact h1.trans (congrArg (fun f => (Stacks.CategoryTheory.Functor.yonedaMapIso (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) Z₀_B).hom ≫ Q.op.whiskerLeft f) hzV_eq.symm)
    have : MorphismProperty.IsStableUnderComposition
        (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u}) Q) :=
      { comp_mem := fun _ _ hf hg => by
          change Etale (Q.map (_ ≫ _))
          rw [Q.map_comp]
          have : Etale (Q.map _) := hf
          have : Etale (Q.map _) := hg
          infer_instance }
    have : MorphismProperty.IsStableUnderComposition
        (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u}) Q) :=
      { comp_mem := fun _ _ hf hg => by
          change Surjective (Q.map (_ ≫ _))
          rw [Q.map_comp]
          have : Surjective (Q.map _) := hf
          have : Surjective (Q.map _) := hg
          infer_instance }
    have h1 := (MorphismProperty.relative_isStableUnderComposition _).comp_mem _ _
      (MorphismProperty.RespectsIso.postcomp _ e_U.hom aZ₀_B hA_U_et) hpb_snd_et
    have h2 := (MorphismProperty.relative_isStableUnderComposition _).comp_mem _ _
      (MorphismProperty.RespectsIso.postcomp _ e_U.hom aZ₀_B hA_U_surj) hpb_snd_surj
    rw [hcomp_eq] at h1 h2
    have h1' := h1.property (𝟙 (yoneda.obj V_B)) (𝟙 (yoneda.obj Z₀_B))
      (mkOverHom (A := Z₀_B) (C := V_B) zV) (IsPullback.of_id_fst)
    have h2' := h2.property (𝟙 (yoneda.obj V_B)) (𝟙 (yoneda.obj Z₀_B))
      (mkOverHom (A := Z₀_B) (C := V_B) zV) (IsPullback.of_id_fst)
    change Etale (Q.map (mkOverHom (A := Z₀_B) (C := V_B) zV)) at h1'
    change Surjective (Q.map (mkOverHom (A := Z₀_B) (C := V_B) zV)) at h2'
    rw [hzV_B_map] at h1' h2'
    exact ⟨h1', h2'⟩
  have : Etale zV := hzV_et_surj.1
  have : Surjective zV := hzV_et_surj.2
  -- Scheme pullback `M_Z := pullback zV zV ∈ B`, giving `μ : M_Z ⟶ R`!
  let M_Z : Scheme.{u} := pullback zV zV
  have hM_Z_in_B : B.Contains M_Z := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt zV zV hZ₀_in_B hZ₀_in_B
  let M_Z_B := siteObj B hZ hM_Z_in_B
  obtain ⟨μ_raw, ⟨hμt_raw, hμs_raw⟩, _⟩ := hR_univ_B M_Z_B (pullback.fst zV zV ≫ zU) (pullback.snd zV zV ≫ zU) (by
    change yoneda.map (pullback.fst zV zV ≫ zU) ≫ a_glob =
      yoneda.map (pullback.snd zV zV ≫ zU) ≫ a_glob
    rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, ← hz_compat,
      ← Category.assoc, ← yoneda.map_comp, pullback.condition, yoneda.map_comp,
      Category.assoc, hz_compat])
  let μ : M_Z ⟶ R := μ_raw
  have hμt : μ ≫ t = pullback.fst zV zV ≫ zU := hμt_raw
  have hμs : μ ≫ s = pullback.snd zV zV ≫ zU := hμs_raw
  -- Step 9: Show `φ` is injective on every `T : Scheme.{u}`!
  have hφ_inj : ∀ (T : Scheme.{u}), Function.Injective (φ.app (op T)) := by
    intro T x₁ x₂ hx
    let T₁ := hQ_surj.rep.pullback (yonedaEquiv.symm x₁)
    let u₁₀ : T₁ ⟶ U := hQ_surj.rep.fst' (yonedaEquiv.symm x₁)
    let p₁₀ : T₁ ⟶ T := hQ_surj.rep.snd (yonedaEquiv.symm x₁)
    have : Etale p₁₀ := hQ_et.property_snd _
    have : Surjective p₁₀ := hQ_surj.property_snd _
    let T₂ := hQ_surj.rep.pullback (yonedaEquiv.symm x₂)
    let u₂₀ : T₂ ⟶ U := hQ_surj.rep.fst' (yonedaEquiv.symm x₂)
    let p₂₀ : T₂ ⟶ T := hQ_surj.rep.snd (yonedaEquiv.symm x₂)
    have : Etale p₂₀ := hQ_et.property_snd _
    have : Surjective p₂₀ := hQ_surj.property_snd _
    let T' := pullback p₁₀ p₂₀
    let p' : T' ⟶ T := pullback.fst p₁₀ p₂₀ ≫ p₁₀
    have : Etale p' := inferInstance
    have : Surjective p' := inferInstance
    apply HodgeAtoms.Stack.fppf_single_cover_separated (p := p')
      inferInstance inferInstance inferInstance hQ_sheaf
    change Q_glob.map p'.op _ = Q_glob.map p'.op _
    let u₁ : T' ⟶ U := pullback.fst p₁₀ p₂₀ ≫ u₁₀
    let u₂ : T' ⟶ U := pullback.snd p₁₀ p₂₀ ≫ u₂₀
    have hu₁_q : yoneda.map u₁ ≫ q_glob = yoneda.map p' ≫ yonedaEquiv.symm x₁ := by
      dsimp only [u₁, p']
      rw [CategoryTheory.Functor.map_comp, Category.assoc,
        (hQ_surj.rep.isPullback' (yonedaEquiv.symm x₁)).w,
        CategoryTheory.Functor.map_comp, Category.assoc]
    have hu₂_q : yoneda.map u₂ ≫ q_glob = yoneda.map p' ≫ yonedaEquiv.symm x₂ := by
      dsimp only [u₂, p']
      rw [CategoryTheory.Functor.map_comp, Category.assoc,
        (hQ_surj.rep.isPullback' (yonedaEquiv.symm x₂)).w,
        pullback.condition, CategoryTheory.Functor.map_comp, Category.assoc]
    have hu₁₂_a : yoneda.map u₁ ≫ a_glob = yoneda.map u₂ ≫ a_glob := by
      rw [← hqφ, ← Category.assoc, hu₁_q, ← Category.assoc, hu₂_q, Category.assoc, Category.assoc]
      congr 1
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hx
    obtain ⟨A', p₁', p₂', hpb', _, E', aE', _, _, hFlat', hLfp', hSurj'⟩ := hRep T' (yoneda.map u₁ ≫ a_glob)
    let wT : E' ⟶ T' := yoneda.preimage (aE' ≫ p₂')
    let vT : E' ⟶ V := yoneda.preimage (aE' ≫ p₁')
    have : Flat wT := hFlat'
    have : LocallyOfFinitePresentation wT := hLfp'
    have : Surjective wT := hSurj'
    have hv_eq : yoneda.map vT ≫ q = yoneda.map (wT ≫ u₁) ≫ a_glob := by
      calc yoneda.map vT ≫ q = (aE' ≫ p₁') ≫ q := by rw [yoneda.map_preimage]
        _ = aE' ≫ p₂' ≫ (yoneda.map u₁ ≫ a_glob) := by rw [Category.assoc, hpb'.w]
        _ = (aE' ≫ p₂') ≫ yoneda.map u₁ ≫ a_glob := (Category.assoc _ _ _).symm
        _ = yoneda.map wT ≫ yoneda.map u₁ ≫ a_glob := by rw [yoneda.map_preimage]
        _ = yoneda.map (wT ≫ u₁) ≫ a_glob := by rw [← Category.assoc, ← yoneda.map_comp]
    have hv_eq₂ : yoneda.map vT ≫ q = yoneda.map (wT ≫ u₂) ≫ a_glob := by
      calc yoneda.map vT ≫ q = yoneda.map (wT ≫ u₁) ≫ a_glob := hv_eq
        _ = yoneda.map wT ≫ (yoneda.map u₁ ≫ a_glob) := by rw [yoneda.map_comp, Category.assoc]
        _ = yoneda.map wT ≫ (yoneda.map u₂ ≫ a_glob) := by rw [hu₁₂_a]
        _ = yoneda.map (wT ≫ u₂) ≫ a_glob := by rw [← Category.assoc, ← yoneda.map_comp]
    let f₁ : yoneda.obj E' ⟶ A_U := hpb_U.lift (yoneda.map vT) (yoneda.map (wT ≫ u₁)) hv_eq
    let f₂ : yoneda.obj E' ⟶ A_U := hpb_U.lift (yoneda.map vT) (yoneda.map (wT ≫ u₂)) hv_eq₂
    let W₁ := haZ₀_surj.rep.pullback f₁
    let l₁₀ : W₁ ⟶ Z₀ := haZ₀_surj.rep.fst' f₁
    let k₁ : W₁ ⟶ E' := haZ₀_surj.rep.snd f₁
    have : Etale k₁ := haZ₀_et.property_snd f₁
    have : Surjective k₁ := haZ₀_surj.property_snd f₁
    let W₂ := haZ₀_surj.rep.pullback (yoneda.map k₁ ≫ f₂)
    let l₂ : W₂ ⟶ Z₀ := haZ₀_surj.rep.fst' (yoneda.map k₁ ≫ f₂)
    let k₂ : W₂ ⟶ W₁ := haZ₀_surj.rep.snd (yoneda.map k₁ ≫ f₂)
    have : Etale k₂ := haZ₀_et.property_snd _
    have : Surjective k₂ := haZ₀_surj.property_snd _
    let p_cov : W₂ ⟶ T' := k₂ ≫ k₁ ≫ wT
    have : Flat p_cov := inferInstance
    have : LocallyOfFinitePresentation p_cov := inferInstance
    have : Surjective p_cov := inferInstance
    have hl₁_zV : (k₂ ≫ l₁₀) ≫ zV = (k₂ ≫ k₁) ≫ vT := yoneda.map_injective (by
      calc yoneda.map ((k₂ ≫ l₁₀) ≫ zV)
          = yoneda.map k₂ ≫ (yoneda.map l₁₀ ≫ aZ₀) ≫ p₁_U := by
            simp only [CategoryTheory.Functor.map_comp, hzV_eq, Category.assoc]
        _ = yoneda.map k₂ ≫ (yoneda.map k₁ ≫ f₁) ≫ p₁_U := by
            rw [(haZ₀_surj.rep.isPullback' f₁).w]
        _ = yoneda.map ((k₂ ≫ k₁) ≫ vT) := by
            simp only [CategoryTheory.Functor.map_comp, Category.assoc, f₁, hpb_U.lift_fst])
    have hl₂_zV : l₂ ≫ zV = (k₂ ≫ k₁) ≫ vT := yoneda.map_injective (by
      calc yoneda.map (l₂ ≫ zV)
          = (yoneda.map l₂ ≫ aZ₀) ≫ p₁_U := by
            simp only [CategoryTheory.Functor.map_comp, hzV_eq, Category.assoc]
        _ = (yoneda.map k₂ ≫ yoneda.map k₁ ≫ f₂) ≫ p₁_U := by
            rw [(haZ₀_surj.rep.isPullback' (yoneda.map k₁ ≫ f₂)).w]
        _ = yoneda.map ((k₂ ≫ k₁) ≫ vT) := by
            simp only [CategoryTheory.Functor.map_comp, Category.assoc, f₂, hpb_U.lift_fst])
    have hl₁_zU : (k₂ ≫ l₁₀) ≫ zU = p_cov ≫ u₁ := yoneda.map_injective (by
      calc yoneda.map ((k₂ ≫ l₁₀) ≫ zU)
          = yoneda.map k₂ ≫ (yoneda.map l₁₀ ≫ aZ₀) ≫ p₂_U := by
            simp only [CategoryTheory.Functor.map_comp, hzU_eq, Category.assoc]
        _ = yoneda.map k₂ ≫ (yoneda.map k₁ ≫ f₁) ≫ p₂_U := by
            rw [(haZ₀_surj.rep.isPullback' f₁).w]
        _ = yoneda.map (p_cov ≫ u₁) := by
            simp only [p_cov, CategoryTheory.Functor.map_comp, Category.assoc, f₁, hpb_U.lift_snd])
    have hl₂_zU : l₂ ≫ zU = p_cov ≫ u₂ := yoneda.map_injective (by
      calc yoneda.map (l₂ ≫ zU)
          = (yoneda.map l₂ ≫ aZ₀) ≫ p₂_U := by
            simp only [CategoryTheory.Functor.map_comp, hzU_eq, Category.assoc]
        _ = (yoneda.map k₂ ≫ yoneda.map k₁ ≫ f₂) ≫ p₂_U := by
            rw [(haZ₀_surj.rep.isPullback' (yoneda.map k₁ ≫ f₂)).w]
        _ = yoneda.map (p_cov ≫ u₂) := by
            simp only [p_cov, CategoryTheory.Functor.map_comp, Category.assoc, f₂, hpb_U.lift_snd])
    let r₂ : W₂ ⟶ R := pullback.lift (k₂ ≫ l₁₀) l₂ (hl₁_zV.trans hl₂_zV.symm) ≫ μ
    have hr₂t : r₂ ≫ t = p_cov ≫ u₁ := by
      dsimp only [r₂]
      rw [Category.assoc, hμt, ← Category.assoc, pullback.lift_fst, hl₁_zU]
    have hr₂s : r₂ ≫ s = p_cov ≫ u₂ := by
      dsimp only [r₂]
      rw [Category.assoc, hμs, ← Category.assoc, pullback.lift_snd, hl₂_zU]
    apply HodgeAtoms.Stack.fppf_single_cover_separated (p := p_cov)
      inferInstance inferInstance inferInstance hQ_sheaf
    change Q_glob.map p_cov.op _ = Q_glob.map p_cov.op _
    have hq_eq : yoneda.map (p_cov ≫ u₁) ≫ q_glob = yoneda.map (p_cov ≫ u₂) ≫ q_glob := by
      calc yoneda.map (p_cov ≫ u₁) ≫ q_glob
          = yoneda.map r₂ ≫ yoneda.map t ≫ q_glob := by
            rw [← hr₂t, yoneda.map_comp, Category.assoc]
        _ = yoneda.map r₂ ≫ yoneda.map s ≫ q_glob := by rw [hQ_kp.w]
        _ = yoneda.map (p_cov ≫ u₂) ≫ q_glob := by
            rw [← Category.assoc, ← yoneda.map_comp, hr₂s]
    have h1 : Q_glob.map p_cov.op (Q_glob.map p'.op x₁) =
        yonedaEquiv (yoneda.map (p_cov ≫ u₁) ≫ q_glob) := by
      rw [yoneda.map_comp, Category.assoc, hu₁_q, ← Category.assoc,
        ← yoneda.map_comp, ← yonedaEquiv_naturality, Equiv.apply_symm_apply,
        ← Q_glob.map_comp_apply, ← op_comp]
    have h2 : Q_glob.map p_cov.op (Q_glob.map p'.op x₂) =
        yonedaEquiv (yoneda.map (p_cov ≫ u₂) ≫ q_glob) := by
      rw [yoneda.map_comp, Category.assoc, hu₂_q, ← Category.assoc,
        ← yoneda.map_comp, ← yonedaEquiv_naturality, Equiv.apply_symm_apply,
        ← Q_glob.map_comp_apply, ← op_comp]
    rw [h1, h2, hq_eq]
  -- Step 10: Show `φ` is surjective on every `T : Scheme.{u}`!
  have hφ_surj : ∀ (T : Scheme.{u}), Function.Surjective (φ.app (op T)) := by
    intro T y
    obtain ⟨A', p₁', p₂', hpb', _, E', aE', _, _, hFlat', hLfp', hSurj'⟩ := hRep T (yonedaEquiv.symm y)
    let wT : E' ⟶ T := yoneda.preimage (aE' ≫ p₂')
    let vT : E' ⟶ V := yoneda.preimage (aE' ≫ p₁')
    have : Flat wT := hFlat'
    have : LocallyOfFinitePresentation wT := hLfp'
    have : Surjective wT := hSurj'
    let W' := pullback vT zV
    let p_cov : W' ⟶ T := pullback.fst vT zV ≫ wT
    have : Etale (pullback.fst vT zV) := inferInstance
    have : Surjective (pullback.fst vT zV) := inferInstance
    have : Flat p_cov := inferInstance
    have : LocallyOfFinitePresentation p_cov := inferInstance
    have : Surjective p_cov := inferInstance
    let uW : W' ⟶ U := pullback.snd vT zV ≫ zU
    have huW_a : a_glob.app (op W') uW = P.map p_cov.op y := by
      have h1 : yoneda.map uW ≫ a_glob = yoneda.map p_cov ≫ yonedaEquiv.symm y := by
        calc yoneda.map uW ≫ a_glob
            = yoneda.map (pullback.snd vT zV) ≫ (yoneda.map zU ≫ a_glob) := by
              simp only [uW, CategoryTheory.Functor.map_comp, Category.assoc]
          _ = yoneda.map (pullback.snd vT zV ≫ zV) ≫ q := by
              rw [← hz_compat, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
          _ = yoneda.map (pullback.fst vT zV) ≫ (aE' ≫ p₁') ≫ q := by
              rw [← pullback.condition, CategoryTheory.Functor.map_comp, Category.assoc,
                yoneda.map_preimage]
          _ = yoneda.map (pullback.fst vT zV) ≫ (aE' ≫ p₂') ≫ yonedaEquiv.symm y := by
              rw [Category.assoc, Category.assoc, hpb'.w]
          _ = yoneda.map p_cov ≫ yonedaEquiv.symm y := by
              rw [← yoneda.map_preimage (aE' ≫ p₂')]
              simp only [p_cov, wT, CategoryTheory.Functor.map_comp, Category.assoc]
      have h2 := congrArg yonedaEquiv h1
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, ← yonedaEquiv_naturality,
        Equiv.apply_symm_apply] at h2
      exact h2
    have hcompat : ∀ ⦃W : Scheme.{u}⦄ (k₁ k₂ : W ⟶ W'), k₁ ≫ p_cov = k₂ ≫ p_cov →
        Q_glob.map k₁.op (q_glob.app (op W') uW) = Q_glob.map k₂.op (q_glob.app (op W') uW) := by
      intro W k₁ k₂ hk
      apply hφ_inj W
      rw [φ.naturality_apply, φ.naturality_apply]
      change P.map k₁.op ((q_glob ≫ φ).app (op W') uW) = P.map k₂.op ((q_glob ≫ φ).app (op W') uW)
      rw [hqφ, huW_a, ← P.map_comp_apply, ← P.map_comp_apply, ← op_comp, ← op_comp, hk]
    obtain ⟨x, hx, _⟩ := (Presieve.isSheafFor_singleton.mp
      (hQ_sheaf.isSheafFor _ (Precoverage.generate_mem_toGrothendieck p_cov.singleton_mem_fppfPrecoverage)))
      (q_glob.app (op W') uW) (fun {W} k₁ k₂ hk => hcompat k₁ k₂ hk)
    refine ⟨x, ?_⟩
    apply HodgeAtoms.Stack.fppf_single_cover_separated (p := p_cov)
      inferInstance inferInstance inferInstance hP_sheaf
    change P.map p_cov.op _ = P.map p_cov.op _
    rw [← φ.naturality_apply, hx]
    change (q_glob ≫ φ).app (op W') uW = P.map p_cov.op y
    rw [hqφ, huW_a]
  -- Step 11: `φ : Q_glob ⟶ P` is an isomorphism, transporting `hQ_diag`, `hQ_et`, `hQ_surj`!
  have : ∀ T : Scheme.{u}ᵒᵖ, IsIso (φ.app T) := fun T =>
    (isIso_iff_bijective (φ.app T)).2 ⟨hφ_inj T.unop, hφ_surj T.unop⟩
  have : IsIso φ := NatIso.isIso_of_isIso_app φ
  have : MorphismProperty.RespectsIso (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let e : Q_glob ≅ P := asIso φ
  refine ⟨?_, ⟨U, q_glob ≫ e.hom,
    presheaf_postcomp_iso @Etale.{u} q_glob e hQ_et,
    presheaf_postcomp_iso @Surjective.{u} q_glob e hQ_surj⟩⟩
  have hnat : diag Q_glob ≫ prod.map e.hom e.hom = e.hom ≫ diag P := by
    apply prod.hom_ext <;> simp
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := yoneda.relativelyRepresentable) e.hom (diag P),
    ← hnat]
  exact MorphismProperty.RespectsIso.postcomp _ (prod.map e.hom e.hom) (diag Q_glob) hQ_diag

/-- Pure-Mathlib Stacks 04S6 bootstrap on all of `Scheme.{u}`: an fppf sheaf `P` admitting a
morphism `q : yoneda.obj V ⟶ P` from a scheme `V` whose base change along every `g : yoneda.obj T ⟶ P`
is an algebraic space with a smooth surjective scheme atlas over `T` is itself an algebraic space
on all of `Scheme.{u}` (has representable diagonal and a surjective étale scheme atlas). -/
public theorem isAlgebraicSpace_of_smooth_surjective_spaceRep_chart
    (P : Scheme.{u}ᵒᵖ ⥤ Type u)
    (hP_sheaf : Presieve.IsSheaf Scheme.fppfTopology P)
    (V : Scheme.{u}) (q : yoneda.obj V ⟶ P)
    (hRep : ∀ (T : Scheme.{u}) (g : yoneda.obj T ⟶ P),
      ∃ (A : Scheme.{u}ᵒᵖ ⥤ Type u) (p₁ : A ⟶ yoneda.obj V) (p₂ : A ⟶ yoneda.obj T),
        IsPullback p₁ p₂ q g ∧
        Presieve.IsSheaf Scheme.fppfTopology A ∧
        (∃ (E : Scheme.{u}) (aE : yoneda.obj E ⟶ A),
          MorphismProperty.presheaf @Etale.{u} aE ∧
          MorphismProperty.presheaf @Surjective.{u} aE ∧
          Smooth (yoneda.preimage (aE ≫ p₂)) ∧
          Surjective (yoneda.preimage (aE ≫ p₂)))) :
    yoneda.relativelyRepresentable (diag P) ∧
    (∃ (U : Scheme.{u}) (aU : yoneda.obj U ⟶ P),
      MorphismProperty.presheaf @Etale.{u} aU ∧
      MorphismProperty.presheaf @Surjective.{u} aU) := by
  refine isAlgebraicSpace_of_flat_surjective_spaceRep_chart P hP_sheaf V q fun T g => ?_
  obtain ⟨A, p₁, p₂, hpb, hA, E, aE, hEt, hSurj, hSm, hSurj'⟩ := hRep T g
  have : Smooth (yoneda.preimage (aE ≫ p₂)) := hSm
  exact ⟨A, p₁, p₂, hpb, hA, E, aE, hEt, hSurj, inferInstance, inferInstance, hSurj'⟩

end

end HodgeAtoms.Stack.Stacks04S6Bridge
