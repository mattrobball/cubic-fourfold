module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# Finite inertia of a separated Deligne–Mumford stack over an arbitrary base

For a Deligne–Mumford stack `Y` separated over an arbitrary scheme `B` (with no separatedness
assumption on `B`), every self-isomorphism algebraic space `Isom_S(a, a) ⟶ h_S` is finite: since
`a` and `a` trivially have the same structure map to `B`, separatedness over `B` gives properness
of `Isom_S(a, a) ⟶ h_S`, and the Deligne–Mumford hypothesis gives an unramified locally finite-type
étale presentation.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A Deligne–Mumford stack `Y` separated over an arbitrary scheme `B` has finite inertia: for
every scheme `S`, every object `a : h_S ⟶ Y`, and every representation `R : SpaceRep a a`, the
morphism `Isom_S(a, a) ⟶ h_S` is representable by finite morphisms of schemes. -/
@[blueprint "dm_separated_finite_self_isom"]
theorem dmSeparated_finiteSelfIsom {B : Scheme.{u}} (Y : StackOver B)
    (hDM : IsDeligneMumford Y.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) Y.X)
    (R : SpaceRep a a) :
    MorphismProperty.presheaf @IsFinite R.isomToBase := by
  classical
  have hProp : IsProperHom R.isomToBase := hSep.2 S a a rfl R
  have hUnram : ∃ π : EtalePresentation R.isomSpace,
      FormallyUnramified (yoneda.preimage (π.a ≫ R.isomToBase)) ∧
        LocallyOfFiniteType (yoneda.preimage (π.a ≫ R.isomToBase)) :=
    (dm_etale_atlas_criterion Y.X hDM.isAlgebraicStack).mpr hDM S a a R
  have hAlgSpace : IsAlgebraicSpace R.isomSpace := by
    refine ⟨?_, ?_, ?_⟩
    · let F_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨R.space, R.isAlgebraicSpace.isSheaf⟩
      let S_sh : Sheaf Scheme.fppfTopology (Type u) :=
        ⟨yoneda.obj S, (IsAlgebraicSpace.yoneda_obj S).isSheaf⟩
      let D : WalkingParallelPair ⥤ Sheaf Scheme.fppfTopology (Type u) :=
        parallelPair (⟨R.toSource⟩ : F_sh ⟶ S_sh) (⟨R.toBase⟩ : F_sh ⟶ S_sh)
      let eD : parallelPair R.toSource R.toBase ≅
          D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
        parallelPairIsoMk (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
      exact Sheaf.isSheaf_of_isLimit D
        ((Cone.postcompose eD.hom).obj (limit.cone (parallelPair R.toSource R.toBase)))
        ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
    · rw [representableDiagonal_iff]
      intro U g
      let m : R.isomSpace ⟶ R.space := equalizer.ι R.toSource R.toBase
      have hm_mono : Mono m := inferInstanceAs (Mono (equalizer.ι R.toSource R.toBase))
      have hm_rep : yoneda.relativelyRepresentable (g ≫ m) :=
        R.isAlgebraicSpace.representableDiagonal.relativelyRepresentable (g ≫ m)
      intro W h
      obtain ⟨P, snd, fst, hpb⟩ := hm_rep (h ≫ m)
      have hfac : fst ≫ g = yoneda.map snd ≫ h :=
        (cancel_mono m).1 (by rw [Category.assoc, Category.assoc]; exact hpb.w)
      refine ⟨P, snd, fst, IsPullback.of_isLimit
        (PullbackCone.isLimitAux' (PullbackCone.mk fst (yoneda.map snd) hfac) fun s => ?_)⟩
      have hms : s.fst ≫ g ≫ m = s.snd ≫ h ≫ m := by
        rw [← Category.assoc, s.condition, Category.assoc]
      refine ⟨hpb.lift s.fst s.snd hms, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _, fun hl₁ hl₂ => ?_⟩
      exact hpb.hom_ext (hl₁.trans (hpb.lift_fst _ _ _).symm) (hl₂.trans (hpb.lift_snd _ _ _).symm)
    · obtain ⟨π, _, _⟩ := hUnram
      exact ⟨π.U, π.a, π.isEtaleAtlas⟩
  have hLocFinPres := FiniteInertiaOfSeparated.etale_local_finite_presentation
    hAlgSpace R.isomToBase hProp hUnram
  have hLocFinScheme : ∀ x : S, ∃ (V : Scheme.{u}) (v : V ⟶ S),
      IsAffine V ∧ Etale v ∧ x ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ pullback R.isomToBase (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map f := by
    intro x
    obtain ⟨V, v, hV, hv, hx, hFinV⟩ := hLocFinPres x
    have hAlgV : IsAlgebraicSpace (pullback R.isomToBase (yoneda.map v)) := by
      refine ⟨?_, ?_, ?_⟩
      · let F_sh : Sheaf Scheme.fppfTopology (Type u) := ⟨R.isomSpace, hAlgSpace.isSheaf⟩
        let V_sh : Sheaf Scheme.fppfTopology (Type u) :=
          ⟨yoneda.obj V, (IsAlgebraicSpace.yoneda_obj V).isSheaf⟩
        let S_sh : Sheaf Scheme.fppfTopology (Type u) :=
          ⟨yoneda.obj S, (IsAlgebraicSpace.yoneda_obj S).isSheaf⟩
        let D : WalkingCospan ⥤ Sheaf Scheme.fppfTopology (Type u) :=
          cospan (⟨R.isomToBase⟩ : F_sh ⟶ S_sh) (⟨yoneda.map v⟩ : V_sh ⟶ S_sh)
        let eD : cospan R.isomToBase (yoneda.map v) ≅
            D ⋙ sheafToPresheaf Scheme.fppfTopology (Type u) :=
          cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [D]) (by simp [D])
        exact Sheaf.isSheaf_of_isLimit D
          ((Cone.postcompose eD.hom).obj (limit.cone (cospan R.isomToBase (yoneda.map v))))
          ((IsLimit.postcomposeHomEquiv eD _).symm (limit.isLimit _))
      · rw [representableDiagonal_iff]
        intro U g W h
        let g₁ := g ≫ pullback.fst R.isomToBase (yoneda.map v)
        let h₁ := h ≫ pullback.fst R.isomToBase (yoneda.map v)
        let g₂ := yoneda.preimage (g ≫ pullback.snd R.isomToBase (yoneda.map v))
        let h₂ := yoneda.preimage (h ≫ pullback.snd R.isomToBase (yoneda.map v))
        obtain ⟨P₁, b₁, a₁_y, hpb₁⟩ :=
          hAlgSpace.representableDiagonal.relativelyRepresentable g₁ h₁
        let a₁ : P₁ ⟶ U := yoneda.preimage a₁_y
        have ha₁ : yoneda.map a₁ = a₁_y := yoneda.map_preimage a₁_y
        let P₂ := pullback g₂ h₂
        let φ₁ : P₁ ⟶ U ⨯ W := prod.lift a₁ b₁
        let φ₂ : P₂ ⟶ U ⨯ W := prod.lift (pullback.fst g₂ h₂) (pullback.snd g₂ h₂)
        let P := pullback φ₁ φ₂
        let pU : P ⟶ U := pullback.fst φ₁ φ₂ ≫ a₁
        let pW : P ⟶ W := pullback.fst φ₁ φ₂ ≫ b₁
        have hpU₂ : pU = pullback.snd φ₁ φ₂ ≫ pullback.fst g₂ h₂ := by
          have := congrArg (· ≫ prod.fst) (pullback.condition (f := φ₁) (g := φ₂))
          simpa [pU, φ₁, φ₂, Category.assoc] using this
        have hpW₂ : pW = pullback.snd φ₁ φ₂ ≫ pullback.snd g₂ h₂ := by
          have := congrArg (· ≫ prod.snd) (pullback.condition (f := φ₁) (g := φ₂))
          simpa [pW, φ₁, φ₂, Category.assoc] using this
        have hw : yoneda.map pU ≫ g = yoneda.map pW ≫ h := by
          apply pullback.hom_ext
          · simp only [pU, pW, Functor.map_comp, Category.assoc, ha₁]
            exact congrArg (yoneda.map (pullback.fst φ₁ φ₂) ≫ ·) hpb₁.w
          · rw [hpU₂, hpW₂]
            have hg₂ : g ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map g₂ :=
              (yoneda.map_preimage _).symm
            have hh₂ : h ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map h₂ :=
              (yoneda.map_preimage _).symm
            rw [Category.assoc, hg₂, Category.assoc, hh₂,
              ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
              pullback.condition]
        refine ⟨P, pW, yoneda.map pU, IsPullback.of_isLimit
          (PullbackCone.isLimitAux' (PullbackCone.mk (yoneda.map pU) (yoneda.map pW) hw) fun s => ?_)⟩
        have hs₁ : s.fst ≫ g₁ = s.snd ≫ h₁ := by
          simp only [g₁, h₁, ← Category.assoc, s.condition]
        have hs₂ : s.fst ≫ yoneda.map g₂ = s.snd ≫ yoneda.map h₂ := by
          have hg₂ : g ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map g₂ :=
            (yoneda.map_preimage _).symm
          have hh₂ : h ≫ pullback.snd R.isomToBase (yoneda.map v) = yoneda.map h₂ :=
            (yoneda.map_preimage _).symm
          rw [← hg₂, ← hh₂, ← Category.assoc, s.condition, Category.assoc]
        let l₁ : s.pt ⟶ yoneda.obj P₁ := hpb₁.lift s.fst s.snd hs₁
        let l₂ : s.pt ⟶ yoneda.obj P₂ :=
          pullback.lift s.fst s.snd hs₂ ≫ (Limits.PreservesPullback.iso yoneda g₂ h₂).inv
        have hl₁₂ : l₁ ≫ yoneda.map φ₁ = l₂ ≫ yoneda.map φ₂ := by
          apply (cancel_mono (Limits.PreservesLimitPair.iso yoneda U W).hom).1
          apply prod.hom_ext
          · simp only [Category.assoc, Limits.PreservesLimitPair.iso_hom, prodComparison_fst,
              ← CategoryTheory.Functor.map_comp, φ₁, φ₂, prod.lift_fst, l₁, l₂,
              Limits.PreservesPullback.iso_inv_fst, pullback.lift_fst, ha₁, hpb₁.lift_fst]
          · simp only [Category.assoc, Limits.PreservesLimitPair.iso_hom, prodComparison_snd,
              ← CategoryTheory.Functor.map_comp, φ₁, φ₂, prod.lift_snd, l₁, l₂,
              Limits.PreservesPullback.iso_inv_snd, pullback.lift_snd, hpb₁.lift_snd]
        let l : s.pt ⟶ yoneda.obj P :=
          pullback.lift l₁ l₂ hl₁₂ ≫ (Limits.PreservesPullback.iso yoneda φ₁ φ₂).inv
        refine ⟨l, ?_, ?_, ?_⟩
        · simp [l, pU, l₁, ha₁, hpb₁.lift_fst]
        · simp [l, pW, l₁, hpb₁.lift_snd]
        · intro m hm₁ hm₂
          apply (cancel_mono (Limits.PreservesPullback.iso yoneda φ₁ φ₂).hom).1
          apply pullback.hom_ext
          · apply hpb₁.hom_ext
            · simpa [l, pU, l₁, ha₁, Category.assoc] using hm₁
            · simpa [l, pW, l₁, Category.assoc] using hm₂
          · apply (cancel_mono (Limits.PreservesPullback.iso yoneda g₂ h₂).hom).1
            apply pullback.hom_ext
            · simpa [l, hpU₂, l₂, Category.assoc] using hm₁
            · simpa [l, hpW₂, l₂, Category.assoc] using hm₂
      · obtain ⟨πV, _⟩ := hFinV
        exact ⟨πV.U, πV.a, πV.isEtaleAtlas⟩
    have hSepV : IsSeparatedHom (pullback.snd R.isomToBase (yoneda.map v)) := by
      let q := R.isomToBase
      let s := yoneda.map v
      let p := pullback.snd q s
      let mapPP : pullback p p ⟶ pullback q q :=
        pullback.lift (pullback.fst p p ≫ pullback.fst q s)
          (pullback.snd p p ≫ pullback.fst q s) (by
            rw [Category.assoc, pullback.condition, Category.assoc, pullback.condition,
              ← Category.assoc, pullback.condition, Category.assoc])
      have hcomm_pb : pullback.fst q s ≫ pullback.diagonal q = pullback.diagonal p ≫ mapPP := by
        apply pullback.hom_ext
        · simp [mapPP, Category.assoc]
        · simp [mapPP, Category.assoc]
      have hpb : IsPullback (pullback.fst q s) (pullback.diagonal p) (pullback.diagonal q) mapPP := by
        refine IsPullback.of_isLimit
          (PullbackCone.isLimitAux' (PullbackCone.mk (pullback.fst q s) (pullback.diagonal p) hcomm_pb)
            fun c => ?_)
        have hc₁ : c.snd ≫ pullback.fst p p ≫ pullback.fst q s = c.fst := by
          have := congrArg (· ≫ pullback.fst q q) c.condition.symm
          simpa [mapPP, Category.assoc] using this
        have hc₂ : c.snd ≫ pullback.snd p p ≫ pullback.fst q s = c.fst := by
          have := congrArg (· ≫ pullback.snd q q) c.condition.symm
          simpa [mapPP, Category.assoc] using this
        refine ⟨c.snd ≫ pullback.fst p p, hc₁, ?_, ?_⟩
        · dsimp only [PullbackCone.mk_snd]
          apply pullback.hom_ext
          · simp [Category.assoc]
          · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id]
            apply pullback.hom_ext
            · simpa only [Category.assoc] using hc₁.trans hc₂.symm
            · simpa only [Category.assoc] using
                congrArg (c.snd ≫ ·) (pullback.condition (f := p) (g := p))
        · intro l _ hl₂
          dsimp only [PullbackCone.mk_snd] at hl₂
          have := congrArg (· ≫ pullback.fst p p) hl₂
          simpa [Category.assoc] using this
      have hq_sep : MorphismProperty.presheaf @IsClosedImmersion.{u} (pullback.diagonal q) := hProp.1
      refine ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb hq_sep.rep, ?_⟩
      intro W P' g fst' snd' hpb'
      exact hq_sep.property (g ≫ mapPP) (fst' ≫ pullback.fst q s) snd' (hpb'.paste_horiz hpb)
    obtain ⟨Z, f, iso, hf, hcomm⟩ :=
      FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
        hAlgV (pullback.snd R.isomToBase (yoneda.map v)) hSepV hFinV
    exact ⟨V, v, hV, hv, hx, Z, f, iso, hf, hcomm⟩
  obtain ⟨Z, f, iso, hf, hcomm⟩ :=
    FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      hAlgSpace R.isomToBase hLocFinScheme
  have hq : R.isomToBase = iso.inv ≫ yoneda.map f := by
    rw [← hcomm, Iso.inv_hom_id_assoc]
  rw [hq]
  have : (MorphismProperty.presheaf @IsFinite).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange _).respectsIso
  exact MorphismProperty.RespectsIso.precomp _ iso.inv _ (MorphismProperty.relative_map hf)

end HodgeAtoms.Stack
