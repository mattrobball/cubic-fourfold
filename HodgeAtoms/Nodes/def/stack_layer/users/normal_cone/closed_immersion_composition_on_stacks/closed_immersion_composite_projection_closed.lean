module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_of_comp
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Any algebraic-space representation of the fibre of a composite of closed immersions has
a projection to the test scheme that is representable by closed immersions. -/
@[blueprint "closed_immersion_composite_projection_closed"]
theorem closedImmersionCompositeProjectionClosed {A B D : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom A B) (j : StackInGroupoids.Hom B D)
    (hi : IsClosedImmersion i) (hj : IsClosedImmersion j)
    (T : AlgebraicGeometry.Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D)
    (R : SpaceRep (Pseudofunctor.StrongTrans.vcomp i j) t) :
    MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase := by
  have hswap : ∀ {W : SchemePresheaf.{u}} {S : Scheme.{u}} (q : W ⟶ yoneda.obj S),
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q →
      HoldsViaSome @AlgebraicGeometry.IsClosedImmersion q := by
    intro W S q hq
    let hr := hq.rep
    refine ⟨⟨hr.pullback (𝟙 _), hr.fst (𝟙 _), ?_⟩, ?_⟩
    · have hfst : IsIso (hr.fst (𝟙 (yoneda.obj S))) :=
        (hr.isPullback (𝟙 _)).isIso_fst_of_isIso inferInstance
      exact TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _
    · have hw : hr.fst (𝟙 (yoneda.obj S)) ≫ q = yoneda.map (hr.snd (𝟙 _)) := by
        simpa using hr.w (𝟙 (yoneda.obj S))
      rw [hw, Functor.preimage_map]
      exact hq.property_snd (𝟙 _)
  have hf_i : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.IsClosedImmersion) i :=
    ⟨hi.1, hi.2.1, fun T t => let ⟨S, hS⟩ := hi.2.2 T t; ⟨S, hswap S.toBase hS⟩⟩
  obtain ⟨Rj, hRj⟩ := hj.2.2 T t
  have hP : ∀ {X Y Z : Scheme.{u}} (k : X ⟶ Y) (l : Y ⟶ Z),
      @AlgebraicGeometry.IsClosedImmersion X Y k →
      @AlgebraicGeometry.IsClosedImmersion Y Z l →
      @AlgebraicGeometry.IsClosedImmersion X Z (k ≫ l) := by
    intro X Y Z k l hk hl
    haveI := hk
    haveI := hl
    exact AlgebraicGeometry.IsClosedImmersion.comp k l
  have hHold := compositeProjection_of_comp hP i j hf_i T t Rj (hswap Rj.toBase hRj) R
  obtain ⟨π, hπ⟩ := hHold
  let u : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase)
  have hu : @AlgebraicGeometry.IsClosedImmersion π.U T u := hπ
  have hcomp : π.a ≫ R.toBase = yoneda.map u := (yoneda.map_preimage _).symm
  haveI hmono_u : Mono u := ((AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono u).1 hu).2
  have hmono_map : Mono (yoneda.map u) := Functor.map_mono yoneda u
  have hmono_a : Mono π.a := ⟨fun g₁ g₂ h => by
    haveI : Mono (yoneda.map u) := hmono_map
    apply (cancel_mono (yoneda.map u)).mp
    rw [← hcomp]
    simp only [← Category.assoc]
    rw [h]⟩
  have hatlas : IsIso π.a := by
    haveI : Mono π.a := hmono_a
    have hsurj : ∀ (b : Scheme.{u}ᵒᵖ) (x : R.space.obj b), ∃ y, π.a.app b y = x := by
      intro b x
      let gW : yoneda.obj b.unop ⟶ R.space := yonedaEquiv.symm x
      let hr := π.isEtaleAtlas.relativelyRepresentable
      haveI hetal : Etale (hr.snd gW) := π.isEtaleAtlas.etale_snd gW
      have hsurjV : Surjective (hr.snd gW) := π.isEtaleAtlas.surjective_snd gW
      haveI hmonoV : Mono (hr.snd gW) :=
        Functor.mono_of_mono_map yoneda (hr.isPullback gW).mono_snd_of_mono
      have hopen : IsOpenImmersion (hr.snd gW) :=
        AlgebraicGeometry.IsOpenImmersion.of_etale_of_universallyInjective _
      haveI : IsIso (hr.snd gW) :=
        (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective _).2 ⟨hopen, hsurjV⟩
      have hw0 : yoneda.map (hr.fst' gW) ≫ π.a = yoneda.map (hr.snd gW) ≫ gW := by
        rw [hr.map_fst' gW]
        exact hr.w gW
      have hw : yoneda.map (inv (hr.snd gW) ≫ hr.fst' gW) ≫ π.a = gW := by
        calc yoneda.map (inv (hr.snd gW) ≫ hr.fst' gW) ≫ π.a
            = yoneda.map (inv (hr.snd gW)) ≫ (yoneda.map (hr.snd gW) ≫ gW) := by
              rw [Functor.map_comp, Category.assoc, hw0]
          _ = gW := by
              rw [← Category.assoc, ← Functor.map_comp]
              simp
      refine ⟨yonedaEquiv (yoneda.map (inv (hr.snd gW) ≫ hr.fst' gW)), ?_⟩
      have hy : π.a.app b (yonedaEquiv (yoneda.map (inv (hr.snd gW) ≫ hr.fst' gW))) =
          yonedaEquiv (yoneda.map (inv (hr.snd gW) ≫ hr.fst' gW) ≫ π.a) := by
        simp [yonedaEquiv]
      rw [hy, hw]
      exact Equiv.apply_symm_apply _ _
    haveI : ∀ b, Epi (π.a.app b) := fun b => (epi_iff_surjective _).2 (fun x => hsurj b x)
    haveI : Epi π.a := NatTrans.epi_of_epi_app π.a
    exact (isIso_iff_epi_and_mono π.a).2 ⟨inferInstance, hmono_a⟩
  haveI : IsIso π.a := hatlas
  have hmapu : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map u) :=
    MorphismProperty.relative_map hu
  have hinv : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (inv π.a) := by
    apply MorphismProperty.relative.of_exists
    intro S g
    refine ⟨S, g ≫ π.a, 𝟙 S, ?_, inferInstance⟩
    rw [CategoryTheory.Functor.map_id]
    exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
  haveI : MorphismProperty.IsStableUnderComposition
      (@AlgebraicGeometry.IsClosedImmersion : MorphismProperty Scheme.{u}) := by
    constructor
    intro X Y Z f g hf hg
    haveI := hf
    haveI := hg
    exact AlgebraicGeometry.IsClosedImmersion.comp f g
  haveI : (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition _
  have hq_eq : R.toBase = inv π.a ≫ yoneda.map u := by
    rw [← hcomp, ← Category.assoc]
    simp
  rw [hq_eq]
  exact MorphismProperty.comp_mem _ _ _ hinv hmapu

end HodgeAtoms.Stack
