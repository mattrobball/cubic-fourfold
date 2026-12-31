module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import StacksFrontier.AlgebraicGeometry.Quot.CurveFamilies
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_full
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A map of algebraic spaces with bounded atlases is invertible if its bounded
restriction is invertible. Both inverse laws follow from uniqueness of extension. -/
private theorem isIso_of_spaceRestriction
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F F' : SchemePresheaf.{u}} (hF : Spaces.IsAlgebraicSpace F)
    (hF' : Spaces.IsAlgebraicSpace F') (q : F ⟶ yoneda.obj S) (q' : F' ⟶ yoneda.obj S)
    (p : EtalePresentation F) (hp : B.Contains p.U)
    (p' : EtalePresentation F') (hp' : B.Contains p'.U)
    (f : F ⟶ F') (hf : f ≫ q' = q)
    (g : (StacksBridge.spaceRestriction B S hS F q).toFunctor ⟶
      (StacksBridge.spaceRestriction B S hS F' q').toFunctor) [IsIso g]
    (hg : ∀ Y x, (g.app Y x).1 =
      f.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop)) x.1) : IsIso f := by
  obtain ⟨j, hj, -⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
    B S hS hF'.isSheaf hF.isSheaf q' q p' hp' (inv g)
  have hid (F : SchemePresheaf.{u}) (hF : Spaces.IsAlgebraicSpace F)
      (q : F ⟶ yoneda.obj S) (p : EtalePresentation F) (hp : B.Contains p.U)
      (k : F ⟶ F) (hk : k ≫ q = q)
      (he : ∀ Y (x : (StacksBridge.spaceRestriction B S hS F q).toFunctor.obj Y),
        k.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y.unop)) x.1 = x.1) :
      k = 𝟙 F := by
    obtain ⟨l, hl, hu⟩ := StacksBridge.existsUnique_hom_of_spaceRestriction
      B S hS hF.isSheaf hF.isSheaf q q p hp (𝟙 _)
    exact (hu k ⟨hk, fun Y x => (he Y x).symm⟩).trans
      (hu (𝟙 F) ⟨by simp, fun Y x => rfl⟩).symm
  have hfj : f ≫ j = 𝟙 F := by
    apply hid F hF q p hp (f ≫ j) (by rw [Category.assoc, hj.1, hf])
    intro Y x
    change j.app _ (f.app _ x.1) = x.1
    calc
      _ = j.app _ (g.app Y x).1 := congrArg (j.app _) (hg Y x).symm
      _ = ((inv g).app Y (g.app Y x)).1 := (hj.2 Y (g.app Y x)).symm
      _ = x.1 := by
        have key := NatTrans.congr_app (IsIso.hom_inv_id g) Y
        have key' := ConcreteCategory.congr_hom key x
        exact congrArg Subtype.val key'
  have hjf : j ≫ f = 𝟙 F' := by
    apply hid F' hF' q' p' hp' (j ≫ f) (by rw [Category.assoc, hf, hj.1])
    intro Y x
    change f.app _ (j.app _ x.1) = x.1
    calc
      _ = f.app _ ((inv g).app Y x).1 := congrArg (f.app _) (hj.2 Y x).symm
      _ = (g.app Y ((inv g).app Y x)).1 := (hg Y ((inv g).app Y x)).symm
      _ = x.1 := by
        have key := NatTrans.congr_app (IsIso.inv_hom_id g) Y
        have key' := ConcreteCategory.congr_hom key x
        exact congrArg Subtype.val key'
  exact ⟨⟨j, hfj, hjf⟩⟩

/-- The absolute bounded restriction detects invertibility for spaces with bounded
atlases. Over the terminal integer scheme every section belongs to the restriction. -/
private theorem isIso_of_bounded_components
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase)
    {F F' : SchemePresheaf.{u}} (hF : Spaces.IsAlgebraicSpace F)
    (hF' : Spaces.IsAlgebraicSpace F')
    (p : EtalePresentation F) (hp : B.Contains p.U)
    (p' : EtalePresentation F') (hp' : B.Contains p'.U)
    (f : F ⟶ F')
    (hf : ∀ Y : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ,
      Function.Bijective (f.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj Y)))) :
    IsIso f := by
  let q (F : SchemePresheaf.{u}) : F ⟶ yoneda.obj Stacks.AlgebraicGeometry.integerBase :=
    { app := fun Y => ↾fun _ => specULiftZIsTerminal.from Y.unop
      naturality := by intro Y Y' k; ext x; apply specULiftZIsTerminal.hom_ext }
  have hmem (F : SchemePresheaf.{u}) (Y : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ)ᵒᵖ)
      (x : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ F).obj Y) :
      x ∈ (StacksBridge.spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ F (q F)).obj Y := by
    rw [StacksBridge.mem_spaceRestriction_iff]
    exact specULiftZIsTerminal.hom_ext _ _
  let g : (StacksBridge.spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ F (q F)).toFunctor ⟶
      (StacksBridge.spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ F' (q F')).toFunctor :=
    { app := fun Y => ↾fun x => ⟨f.app _ x.1, hmem F' Y _⟩
      naturality := by
        intro Y Y' k
        ext x
        apply Subtype.ext
        exact f.naturality_apply _ x.1 }
  have : IsIso g := by
    apply (NatTrans.isIso_iff_isIso_app g).mpr
    intro Y
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    constructor
    · intro x y h
      apply Subtype.ext
      exact (hf Y.unop).1 (congrArg Subtype.val h)
    · intro y
      obtain ⟨x, hx⟩ := (hf Y.unop).2 y.1
      exact ⟨⟨x, hmem F Y x⟩, Subtype.ext hx⟩
  apply isIso_of_spaceRestriction B Stacks.AlgebraicGeometry.integerBase hZ hF hF' (q F) (q F')
    p hp p' hp' f (by ext Y x; apply specULiftZIsTerminal.hom_ext) g
  intro Y x
  rfl

/-- Reflection of a single represented cartesian square from a bounded big site.
This is a full-faithfulness comparison, with no curve, smoothness, ampleness or etale
base-change assumption. The bounded atlas of X lets one detect the cartesian square
on all schemes, not merely on bounded test objects. -/
@[blueprint "scheme_model_of_restricted_pullback"]
theorem scheme_model_of_restricted_pullback (B : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hZ : B.Contains Stacks.AlgebraicGeometry.integerBase) {T : Scheme.{u}} (T₀ : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ)ᵒᵖ ⥤ Type u) (r : G ⟶ yoneda.obj T₀)
    (X : SchemePresheaf.{u}) (hX : Spaces.IsAlgebraicSpace X) (π : X ⟶ yoneda.obj T)
    (eT : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj T₀ ≅ T)
    (eX : G ≅ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).op ⋙ X)
    (hcompat : ∀ (V : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (x : G.obj (op V)),
      π.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj V)) (eX.hom.app (op V) x) =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map (r.app (op V) x) ≫ eT.hom)
    (A : Scheme.{u}) (a₀ : yoneda.obj A ⟶ X) (ha₀ : Spaces.EtaleAtlas a₀)
    (hA : B.Contains A) {V Z : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ} (w : V ⟶ T₀) (z : Z ⟶ V)
    (b : yoneda.obj Z ⟶ G) (hb : IsPullback b (yoneda.map z) r (yoneda.map w)) :
    ∃ a : yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).obj Z) ⟶ X,
      IsPullback a (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map z)) π
        (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ).map w ≫ eT.hom)) := by
  let K := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B Stacks.AlgebraicGeometry.integerBase hZ
  let : K.Full :=
    { map_surjective := fun {Y Y'} g => by
        refine ⟨Over.homMk (ObjectProperty.homMk g) ?_, rfl⟩
        apply ObjectProperty.hom_ext
        exact specULiftZIsTerminal.hom_ext _ _ }
  let xZ := eX.hom.app (op Z) (b.app (op Z) (𝟙 Z))
  let a : yoneda.obj (K.obj Z) ⟶ X := yonedaEquiv.symm xZ
  have ha (Y : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) (k : Y ⟶ Z) :
      a.app (op (K.obj Y)) (K.map k) = eX.hom.app (op Y) (b.app (op Y) k) := by
    change X.map (K.map k).op xZ = _
    have h₁ := eX.hom.naturality_apply k.op (b.app (op Z) (𝟙 Z))
    have h₂ := b.naturality_apply k.op (𝟙 Z)
    change eX.hom.app (op Y) (G.map k.op (b.app (op Z) (𝟙 Z))) =
      X.map (K.map k).op xZ at h₁
    change b.app (op Y) (k ≫ 𝟙 Z) = G.map k.op (b.app (op Z) (𝟙 Z)) at h₂
    rw [Category.comp_id] at h₂
    exact h₁.symm.trans (congrArg (eX.hom.app (op Y)) h₂.symm)
  let v : K.obj V ⟶ T := K.map w ≫ eT.hom
  have hw : a ≫ π = yoneda.map (K.map z) ≫ yoneda.map v := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    change π.app (op (K.obj Z)) xZ = K.map z ≫ v
    rw [hcompat]
    have h := NatTrans.congr_app hb.w (op Z)
    have h' := ConcreteCategory.congr_hom h (𝟙 Z)
    change r.app (op Z) (b.app (op Z) (𝟙 Z)) = z ≫ w at h'
    rw [h', K.map_comp]
    rfl
  let l := pullback.lift a (yoneda.map (K.map z)) hw
  have hl (Y : Stacks.AlgebraicGeometry.BigFppfOver B Stacks.AlgebraicGeometry.integerBase hZ) :
      Function.Bijective (l.app (op (K.obj Y))) := by
    let H := hb.map ((evaluation _ _).obj (op Y))
    let H' := (IsPullback.of_hasPullback π (yoneda.map v)).map
      ((evaluation _ _).obj (op (K.obj Y)))
    have hl₁ (k : K.obj Y ⟶ K.obj Z) :
        (pullback.fst π (yoneda.map v)).app _ (l.app _ k) = a.app _ k :=
      by
        have key := NatTrans.congr_app (pullback.lift_fst a (yoneda.map (K.map z)) hw)
          (op (K.obj Y))
        exact ConcreteCategory.congr_hom key k
    have hl₂ (k : K.obj Y ⟶ K.obj Z) :
        (pullback.snd π (yoneda.map v)).app _ (l.app _ k) = k ≫ K.map z :=
      by
        have key := NatTrans.congr_app (pullback.lift_snd a (yoneda.map (K.map z)) hw)
          (op (K.obj Y))
        exact ConcreteCategory.congr_hom key k
    constructor
    · intro k k' he
      obtain ⟨k, rfl⟩ := K.map_surjective k
      obtain ⟨k', rfl⟩ := K.map_surjective k'
      apply congrArg K.map
      apply Types.ext_of_isPullback H
      · apply (eX.app (op Y)).toEquiv.injective
        change eX.hom.app (op Y) (b.app (op Y) k) =
          eX.hom.app (op Y) (b.app (op Y) k')
        rw [← ha Y k, ← ha Y k', ← hl₁, ← hl₁, he]
      · change k ≫ z = k' ≫ z
        apply K.map_injective
        have hv := congrArg ((pullback.snd π (yoneda.map v)).app (op (K.obj Y))) he
        simpa only [hl₂, ← K.map_comp] using hv
    · intro p
      let x := (pullback.fst π (yoneda.map v)).app (op (K.obj Y)) p
      let y := (pullback.snd π (yoneda.map v)).app (op (K.obj Y)) p
      obtain ⟨y₀, hy₀⟩ := K.map_surjective y
      let x₀ := eX.inv.app (op Y) x
      have hx₀ : eX.hom.app (op Y) x₀ = x := by
        exact ConcreteCategory.congr_hom (eX.inv_hom_id_app (op Y)) x
      have hxy : r.app (op Y) x₀ = y₀ ≫ w := by
        apply K.map_injective
        apply (cancel_mono eT.hom).mp
        rw [K.map_comp, Category.assoc, ← hcompat Y x₀, hx₀]
        have hp := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := π) (g := yoneda.map v))
          (op (K.obj Y))) p
        change π.app (op (K.obj Y)) x = y ≫ v at hp
        simpa only [v, ← hy₀] using hp
      obtain ⟨k, hk₁, hk₂⟩ := Types.exists_of_isPullback H x₀ y₀ hxy
      refine ⟨K.map k, Types.ext_of_isPullback H' ?_ ?_⟩
      · change (pullback.fst π (yoneda.map v)).app _ (l.app _ (K.map k)) = x
        calc
          _ = a.app _ (K.map k) := hl₁ _
          _ = eX.hom.app (op Y) (b.app (op Y) k) := ha Y k
          _ = x := (congrArg (eX.hom.app (op Y)) hk₁).trans hx₀
      · change (pullback.snd π (yoneda.map v)).app _ (l.app _ (K.map k)) = y
        calc
          _ = K.map k ≫ K.map z := hl₂ _
          _ = K.map (k ≫ z) := (K.map_comp _ _).symm
          _ = y := (congrArg K.map hk₂).trans hy₀
  let rA : A ⟶ T := yoneda.preimage (a₀ ≫ π)
  have hrA : a₀ ≫ π = yoneda.map rA := (yoneda.map_preimage _).symm
  let D := pullback rA v
  have hdw : (yoneda.map (pullback.fst rA v) ≫ a₀) ≫ π =
      yoneda.map (pullback.snd rA v) ≫ yoneda.map v := by
    rw [Category.assoc, hrA, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]
  let d := pullback.lift (yoneda.map (pullback.fst rA v) ≫ a₀)
    (yoneda.map (pullback.snd rA v)) hdw
  have hd : Spaces.EtaleAtlas d := by
    have hrect : IsPullback (yoneda.map (pullback.fst rA v))
        (d ≫ pullback.snd π (yoneda.map v)) (a₀ ≫ π) (yoneda.map v) := by
      rw [pullback.lift_snd, hrA]
      exact (IsPullback.of_hasPullback rA v).map yoneda
    have hsq : IsPullback (yoneda.map (pullback.fst rA v)) d a₀
        (pullback.fst π (yoneda.map v)) :=
      ((IsPullback.of_hasPullback π (yoneda.map v)).paste_vert_iff
        (pullback.lift_fst _ _ _).symm).mp hrect
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange _
    exact ⟨MorphismProperty.of_isPullback hsq ha₀.etale,
      MorphismProperty.of_isPullback hsq ha₀.surjective⟩
  have hD : B.Contains D := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hA V.left.property
  have hP : Spaces.IsAlgebraicSpace (pullback π (yoneda.map v)) :=
    isAlgebraicSpace_pullback _ _ hX (Spaces.IsAlgebraicSpace.yoneda_obj _)
      (Spaces.IsAlgebraicSpace.yoneda_obj _)
  have : IsIso l := isIso_of_bounded_components B hZ
    (Spaces.IsAlgebraicSpace.yoneda_obj _) hP
    ⟨K.obj Z, 𝟙 _, Spaces.EtaleAtlas.of_isIso _⟩
    Z.left.property ⟨D, d, hd⟩ hD l hl
  refine ⟨a, ?_⟩
  exact IsPullback.of_iso_pullback ⟨hw⟩ (asIso l)
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end HodgeAtoms.Stack
