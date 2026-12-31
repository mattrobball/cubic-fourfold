module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import StacksFrontier.AlgebraicGeometry.RelativeDifferentialStalk.PullbackMono
import StacksFrontier.AlgebraicGeometry.Spaces.AffineBaseChangeLocal
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- A quasi-separated map from an algebraic space on all schemes to a scheme remains
quasi-separated upon restriction to a big fppf site where the restriction is algebraic. -/
@[blueprint "def.stack_layer.stacks_bridge.quasi_separated_toYoneda_id"]
theorem isQuasiSeparated_toYonedaId_of_isQuasiSeparatedHom (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (U : Scheme.{u})
    (hU : B.Contains U) (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
    (q : F ⟶ yoneda.obj U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U hU (spaceRestriction B U hU F q).toFunctor)
    (hq : dmFiniteTypeProperStacks.IsQuasiSeparatedHom q) :
    Stacks.AlgebraicGeometry.Space.IsQuasiSeparated B U hU (Stacks.AlgebraicGeometry.Space.toYonedaId B U hU
      (spaceRestriction B U hU F q).toFunctor) := by
  let C := Stacks.AlgebraicGeometry.BigFppfOver B U hU
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U hU
  let G := (spaceRestriction B U hU F q).toFunctor
  let p := Stacks.AlgebraicGeometry.Space.toYonedaId B U hU G
  have hP := Stacks.AlgebraicGeometry.isAlgebraicSpace_pullback B U hU p p hG hG
    (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B U hU _)
  change Stacks.AlgebraicGeometry.Space.IsQuasiCompact B U hU (pullback.diagonal p)
  apply ((Stacks.AlgebraicGeometry.Space.isQuasiCompact_tfae B U hU hG hP (pullback.diagonal p)).out 1 3).2
  intro V g hV
  let x₁ := yonedaEquiv (g ≫ pullback.fst p p)
  let x₂ := yonedaEquiv (g ≫ pullback.snd p p)
  let s₁ : yoneda.obj (ι.obj V) ⟶ F := yonedaEquiv.symm x₁.1
  let s₂ : yoneda.obj (ι.obj V) ⟶ F := yonedaEquiv.symm x₂.1
  have hq₁ : s₁ ≫ q = yoneda.map (B.inclusion.map V.hom) := by
    apply yonedaEquiv.injective
    simpa [ι, s₁, yonedaEquiv] using
      (mem_spaceRestriction_iff B U hU F q (op V) x₁.1).1 x₁.2
  have hq₂ : s₂ ≫ q = yoneda.map (B.inclusion.map V.hom) := by
    apply yonedaEquiv.injective
    simpa [ι, s₂, yonedaEquiv] using
      (mem_spaceRestriction_iff B U hU F q (op V) x₂.1).1 x₂.2
  let gτ := pullback.lift s₁ s₂ (hq₁.trans hq₂.symm)
  have hg₁ : gτ ≫ pullback.fst q q = s₁ := pullback.lift_fst _ _ _
  have hg₂ : gτ ≫ pullback.snd q q = s₂ := pullback.lift_snd _ _ _
  -- The absolute diagonal represents this pullback since the two sections lie over U.
  obtain ⟨W, w, a, habs⟩ := Spaces.representableDiagonal_iff_diag.mp hF.representableDiagonal
    (prod.lift s₁ s₂)
  let j := prod.lift (pullback.fst q q) (pullback.snd q q)
  have : Mono j := ⟨fun k l h => pullback.hom_ext
    (by simpa [j] using h =≫ prod.fst) (by simpa [j] using h =≫ prod.snd)⟩
  have hdj : pullback.diagonal q ≫ j = diag F := by
    apply prod.hom_ext <;> simp [j]
  have hgj : gτ ≫ j = prod.lift s₁ s₂ := by
    apply prod.hom_ext <;> simp [j, gτ]
  have hτ : IsPullback a (yoneda.map w) (pullback.diagonal q) gτ :=
    Stacks.CategoryTheory.IsPullback.of_comp_mono' j (by rwa [hdj, hgj])
  have hmono : Mono (yoneda.map w) := habs.mono_snd_of_mono
  have : Mono w := yoneda.mono_of_mono_map hmono
  let W' : C := Stacks.AlgebraicGeometry.siteObject B U hU
    (Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B w V.left.property) (w ≫ B.inclusion.map V.hom)
  let w' : W' ⟶ V := Over.homMk (ObjectProperty.homMk w) (by
    apply B.inclusion.map_injective
    rw [Functor.map_comp]
    rfl)
  have hw' : ι.map w' = w := rfl
  have : Mono w' := ι.mono_of_mono_map (by rw [hw']; infer_instance)
  let a' : yoneda.obj W' ⟶ G := yoneda.map w' ≫ g ≫ pullback.fst p p
  have ha₁ : a = yoneda.map w ≫ s₁ := by
    simpa [gτ] using hτ.w =≫ pullback.fst q q
  have ha₂ : a = yoneda.map w ≫ s₂ := by
    simpa [gτ] using hτ.w =≫ pullback.snd q q
  have hsec (D : Cᵒᵖ) (k : D.unop ⟶ V) :
      ((g ≫ pullback.fst p p).app D k).1 = s₁.app (op (ι.obj D.unop)) (ι.map k) ∧
      ((g ≫ pullback.snd p p).app D k).1 = s₂.app (op (ι.obj D.unop)) (ι.map k) := by
    rw [← Equiv.symm_apply_apply yonedaEquiv (g ≫ pullback.fst p p),
      ← Equiv.symm_apply_apply yonedaEquiv (g ≫ pullback.snd p p)]
    exact ⟨rfl, rfl⟩
  have ha' (D : Cᵒᵖ) (k : D.unop ⟶ W') :
      (a'.app D k).1 = a.app (op (ι.obj D.unop)) (ι.map k) := by
    rw [ha₁, NatTrans.comp_app_apply]
    change ((g ≫ pullback.fst p p).app D (k ≫ w')).1 =
      s₁.app (op (ι.obj D.unop)) (ι.map k ≫ w)
    rw [(hsec D (k ≫ w')).1, Functor.map_comp, hw']
  have hsite : IsPullback a' (yoneda.map w') (pullback.diagonal p) g := by
    apply Stacks.CategoryTheory.isPullback_of_existsUnique_app
    · apply pullback.hom_ext
      · simp [a']
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
        ext D k
        apply Subtype.ext
        change (a'.app D k).1 = ((g ≫ pullback.snd p p).app D (k ≫ w')).1
        rw [ha', (hsec D (k ≫ w')).2, ha₂, NatTrans.comp_app_apply, Functor.map_comp, hw']
        rfl
    · intro D z k hzk
      have h₁ : z.1 = s₁.app (op (ι.obj D.unop)) (ι.map k) := by
        rw [← (hsec D k).1, NatTrans.comp_app_apply, ← hzk,
          ← NatTrans.comp_app_apply, pullback.diagonal_fst]
        rfl
      have h₂ : z.1 = s₂.app (op (ι.obj D.unop)) (ι.map k) := by
        rw [← (hsec D k).2, NatTrans.comp_app_apply, ← hzk,
          ← NatTrans.comp_app_apply, pullback.diagonal_snd]
        rfl
      have hτD := hτ.app (op (ι.obj D.unop))
      rw [Types.isPullback_iff] at hτD
      obtain ⟨l, hl₁, hl₂⟩ := hτD.2.2 z.1 (ι.map k) (by
        change (pullback.diagonal q).app _ z.1 = gτ.app _ (ι.map k)
        refine Types.ext_of_isPullback ((IsPullback.of_hasPullback q q).app _) ?_ ?_
        · change (pullback.fst q q).app (op (ι.obj D.unop))
              ((pullback.diagonal q).app (op (ι.obj D.unop)) z.1) =
            (pullback.fst q q).app (op (ι.obj D.unop)) (gτ.app (op (ι.obj D.unop)) (ι.map k))
          simpa only [← NatTrans.comp_app_apply, pullback.diagonal_fst, hg₁,
            NatTrans.id_app, types_id_apply] using h₁
        · change (pullback.snd q q).app (op (ι.obj D.unop))
              ((pullback.diagonal q).app (op (ι.obj D.unop)) z.1) =
            (pullback.snd q q).app (op (ι.obj D.unop)) (gτ.app (op (ι.obj D.unop)) (ι.map k))
          simpa only [← NatTrans.comp_app_apply, pullback.diagonal_snd, hg₂,
            NatTrans.id_app, types_id_apply] using h₂)
      let l' : D.unop ⟶ W' := Over.homMk (ObjectProperty.homMk l) (by
        apply B.inclusion.map_injective
        rw [Functor.map_comp]
        change l ≫ w ≫ B.inclusion.map V.hom = B.inclusion.map D.unop.hom
        rw [← Category.assoc, show l ≫ w = ι.map k from hl₂]
        exact (B.inclusion.map_comp _ _).symm.trans (congrArg B.inclusion.map (Over.w k)))
      have hl' : l' ≫ w' = k := by
        apply ι.map_injective
        rw [Functor.map_comp, hw']
        exact hl₂
      refine ⟨l', ⟨Subtype.ext ((ha' D l').trans hl₁), hl'⟩, ?_⟩
      intro m hm
      exact (cancel_mono w').1 (hm.2.trans hl'.symm)
  -- Transport the affine tests of the diagonal along the represented pullback.
  have hqc : IsQuasiCompactHom (yoneda.map w) := by
    rw [isQuasiCompactHom_iff]
    intro T hT t
    let r := pullback.snd (pullback.diagonal q) gτ
    have hr : IsPullback hτ.isoPullback.hom (yoneda.map w) r (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp [r]⟩
    have ht := (IsPullback.of_hasPullback (yoneda.map w) (yoneda.map t)).paste_horiz hr
    let e : pullback (yoneda.map w) (yoneda.map t) ≅ pullback r (yoneda.map t) :=
      (by simpa only [Category.comp_id] using ht :
        IsPullback _ _ r (yoneda.map t)).isoPullback
    have := (isQuasiCompactHom_iff r).1 (hq (ι.obj V) hV gτ) T hT t
    have he := pointsMap_isHomeomorph e.inv
    exact Function.Surjective.compactSpace he.continuous he.surjective
  have : QuasiCompact w := (scheme_agreement w).2.2.2.2.2.2.1.mp hqc
  have : IsAffine (ι.obj V) := hV
  have hcompact : CompactSpace (ι.obj W') := by
    refine ⟨?_⟩
    simpa using (QuasiCompact.isCompact_preimage (f := w) Set.univ
      isOpen_univ (isCompact_univ : IsCompact (Set.univ : Set (ι.obj V))))
  exact (Stacks.AlgebraicGeometry.Space.isQuasiCompact_yoneda_of_compact B U hU W' hcompact).of_iso B U hU
    (hsite.isoPullback.trans (pullbackSymmetry _ _))

end HodgeAtoms.Stack.StacksBridge
