module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# An étale map to the scheme of an étale atlas, followed by the atlas, is étale
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `S` and `C` be algebraic spaces, `T` a scheme, `q : S ⟶ h_T` a morphism that is étale on
some étale presentation of `S`, and `a : h_T ⟶ C` an étale atlas. Then the composite `S ⟶ C` is an
étale morphism of algebraic spaces. Proved from base-change stability of `Etale`,
`pullback_is_algebraic_space` and space representation. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.etale_comp_atlas"]
theorem isEtaleSpaceHom_comp_etaleAtlas {S C : AlgSpace.{u}} {T : Scheme.{u}}
    (q : S.obj ⟶ yoneda.obj T) (hq : HoldsViaSome @Etale q)
    (a : yoneda.obj T ⟶ C.obj) (ha : EtaleAtlas a) :
    IsEtaleSpaceHom (ObjectProperty.homMk (q ≫ a) : S ⟶ C) := by
  have hgpd : ∀ Z : AlgSpace.{u}, IsGroupoidValued (ofAlgSpace Z).toSchPseudofunctor :=
    fun Z T => isGroupoid Z.obj T
  rw [isEtaleSpaceHom_iff]
  refine ⟨hgpd S, hgpd C, fun T' t => ?_⟩
  let τ : yoneda.obj T' ⟶ C.obj := homOfStrongTrans (C := Scheme.{u}) t
  let φ : S.obj ⟶ C.obj := q ≫ a
  have hP : IsAlgebraicSpace (pullback φ τ) :=
    pullback_is_algebraic_space S.property C.property φ T' τ
  have hpull : IsPullback (pullback.fst φ τ) (pullback.snd φ τ) φ τ :=
    IsPullback.of_hasPullback _ _
  obtain ⟨R, e, hRe⟩ := exists_spaceRep_toBase_eq
    (m := HodgeAtoms.Stack.ofPresheafHom φ) (t := t) hP hpull
  refine ⟨R, ?_⟩
  obtain ⟨π, hπ⟩ := hq
  let e₀ : π.U ⟶ T := yoneda.preimage (π.a ≫ q)
  have he₀ : yoneda.map e₀ = π.a ≫ q := yoneda.map_preimage _
  have : Etale e₀ := hπ
  have hr := ha.relativelyRepresentable
  have hsZ : Etale (hr.snd τ) := ha.etale_snd τ
  have hZ : IsPullback (yoneda.map (hr.fst' τ)) (yoneda.map (hr.snd τ)) a τ := hr.isPullback' τ
  let r : pullback φ τ ⟶ yoneda.obj (hr.pullback τ) :=
    hZ.lift (pullback.fst φ τ ≫ q) (pullback.snd φ τ) (by simpa [φ] using pullback.condition)
  have hr₂ : r ≫ yoneda.map (hr.snd τ) = pullback.snd φ τ := hZ.lift_snd _ _ _
  have hr₁ : r ≫ yoneda.map (hr.fst' τ) = pullback.fst φ τ ≫ q := hZ.lift_fst _ _ _
  have hP₁ : IsPullback (pullback.fst φ τ) r q (yoneda.map (hr.fst' τ)) :=
    IsPullback.of_bot (by simpa only [hr₂] using hpull) hr₁.symm hZ
  have hU := (IsPullback.of_hasPullback e₀ (hr.fst' τ)).map yoneda
  let m₂ : yoneda.obj (pullback e₀ (hr.fst' τ)) ⟶ pullback φ τ :=
    hP₁.lift (yoneda.map (pullback.fst e₀ (hr.fst' τ)) ≫ π.a)
      (yoneda.map (pullback.snd e₀ (hr.fst' τ))) (by
        simpa [he₀] using hU.w)
  have hm₁ : m₂ ≫ pullback.fst φ τ = yoneda.map (pullback.fst e₀ (hr.fst' τ)) ≫ π.a :=
    hP₁.lift_fst _ _ _
  have hm₂ : m₂ ≫ r = yoneda.map (pullback.snd e₀ (hr.fst' τ)) := hP₁.lift_snd _ _ _
  have hm : IsPullback (yoneda.map (pullback.fst e₀ (hr.fst' τ))) m₂ π.a (pullback.fst φ τ) :=
    IsPullback.of_bot (by simpa only [hm₂, ← he₀] using hU) hm₁.symm hP₁
  have hatlas : EtaleAtlas m₂ :=
    ⟨(MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Etale).of_isPullback hm
        π.isEtaleAtlas.etale,
      (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) @Surjective).of_isPullback
        hm π.isEtaleAtlas.surjective⟩
  have hcomp : (m₂ ≫ eqToHom e.symm) ≫ R.toBase =
      yoneda.map (pullback.snd e₀ (hr.fst' τ) ≫ hr.snd τ) := by
    rw [hRe, Functor.map_comp, ← hm₂, Category.assoc m₂ r, hr₂]
    simp
  refine ⟨⟨_, m₂ ≫ eqToHom e.symm, hatlas.comp_iso (eqToIso e.symm)⟩, ?_⟩
  have hp₂ : Etale (pullback.snd e₀ (hr.fst' τ)) :=
    MorphismProperty.of_isPullback (P := @Etale) (IsPullback.of_hasPullback e₀ (hr.fst' τ)) this
  change Etale (yoneda.preimage ((m₂ ≫ eqToHom e.symm) ≫ R.toBase))
  rw [hcomp, Functor.preimage_map]
  infer_instance

end HodgeAtoms.Stack
