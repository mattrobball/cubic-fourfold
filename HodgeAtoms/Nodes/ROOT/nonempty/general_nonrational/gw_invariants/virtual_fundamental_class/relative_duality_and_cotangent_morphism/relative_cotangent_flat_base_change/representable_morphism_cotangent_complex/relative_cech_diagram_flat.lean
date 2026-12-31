module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- A morphism representable with smooth projections is representable with flat projections. -/
@[blueprint "relative_cech_diagram_flat_of_smooth"]
theorem isRepresentableWith_flat_of_smooth
    {F G : SchPseudofunctor.{u}} {f : F ⟶ G}
    (hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) f) :
    IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) f := by
  refine ⟨hf.1, hf.2.1, fun T t => ?_⟩
  obtain ⟨R, E, hsm⟩ := hf.2.2 T t
  exact ⟨R, E, by
    have : AlgebraicGeometry.Smooth (yoneda.preimage (E.a ≫ R.toBase)) := hsm
    infer_instance⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a pullback square of presheaves on schemes, representability with property `P`
pulls back from the right vertical morphism to the left vertical morphism. -/
@[blueprint "relative_cech_diagram_flat"]
theorem isRepresentableWith_of_isPullback
    {A B C D : Scheme.{u}ᵒᵖ ⥤ Type u}
    {p : A ⟶ B} {g₁ : A ⟶ C} {g₂ : B ⟶ D} {q : C ⟶ D}
    (hcart : IsPullback p g₁ g₂ q) {P : BaseHomProperty.{u}}
    (hq : IsRepresentableWith P (Pseudofunctor.ofPresheafMap.{u + 1} q)) :
    IsRepresentableWith P (Pseudofunctor.ofPresheafMap.{u + 1} p) := by
  have hgrp : ∀ (X : Scheme.{u}ᵒᵖ ⥤ Type u),
      IsGroupoidValued (Pseudofunctor.ofPresheaf.{u + 1} X) := fun X T =>
    ⟨fun {x y} m => by
      have hxy : x = y :=
        (Pseudofunctor.ofPresheaf.objEquiv (op T)).injective (Pseudofunctor.ofPresheaf.eq_of_hom m)
      exact ⟨eqToHom hxy.symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  refine ⟨hgrp A, hgrp B, fun T t => ?_⟩
  obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap t
  have ht : t = Pseudofunctor.ofPresheafMap α := hα
  let t' : (schemeStack T).toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} D :=
    Pseudofunctor.ofPresheafMap.{u + 1} (α ≫ g₂)
  obtain ⟨R, hPR⟩ := hq.2.2 T t'
  let hpb (b : Scheme.{u}ᵒᵖ) :=
    (Types.isPullback_iff _ _ _ _).1 (hcart.map ((evaluation _ _).obj b))
  have hpull_eq : ∀ {b : Scheme.{u}ᵒᵖ}
      (x : CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor),
      p.app b (Pseudofunctor.ofPresheaf.objEquiv b x.fst) =
        α.app b (Pseudofunctor.ofPresheaf.objEquiv b x.snd) := by
    intro b x
    have h := Pseudofunctor.ofPresheaf.eq_of_hom x.iso.hom
    simpa [ht, Pseudofunctor.ofPresheafMap, Pseudofunctor.ofPresheaf.objEquiv] using h
  have hpull_eq' : ∀ {b : Scheme.{u}ᵒᵖ}
      (y : CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} q).app ⟨b⟩).toFunctor
        (t'.app ⟨b⟩).toFunctor),
      g₂.app b (α.app b (Pseudofunctor.ofPresheaf.objEquiv b y.snd)) =
        q.app b (Pseudofunctor.ofPresheaf.objEquiv b y.fst) := by
    intro b y
    have h := Pseudofunctor.ofPresheaf.eq_of_hom y.iso.hom
    simpa [t', Pseudofunctor.ofPresheafMap, Pseudofunctor.ofPresheaf.objEquiv] using h.symm
  let pick (b : Scheme.{u}ᵒᵖ)
      (y : CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} q).app ⟨b⟩).toFunctor
        (t'.app ⟨b⟩).toFunctor) :
      {a : A.obj b // p.app b a = α.app b (Pseudofunctor.ofPresheaf.objEquiv b y.snd) ∧
        g₁.app b a = Pseudofunctor.ofPresheaf.objEquiv b y.fst} :=
    let hex := (hpb b).2.2 (α.app b (Pseudofunctor.ofPresheaf.objEquiv b y.snd))
      (Pseudofunctor.ofPresheaf.objEquiv b y.fst) (hpull_eq' y)
    ⟨hex.choose, hex.choose_spec⟩
  let hdisc_sub : ∀ {X : Scheme.{u}ᵒᵖ ⥤ Type u} {b : Scheme.{u}ᵒᵖ}
      {x y : (Pseudofunctor.ofPresheaf.{u + 1} X).obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ :=
    fun m₁ m₂ => Subsingleton.elim m₁ m₂
  let hsch_sub : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩} (m₁ m₂ : x ⟶ y), m₁ = m₂ :=
    fun m₁ m₂ => hdisc_sub m₁ m₂
  let fwd : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} q).app ⟨b⟩).toFunctor
        (t'.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun x =>
        { fst := (Pseudofunctor.ofPresheaf.objEquiv b).symm
            (g₁.app b (Pseudofunctor.ofPresheaf.objEquiv b x.fst))
          snd := x.snd
          iso := eqToIso ((Pseudofunctor.ofPresheaf.objEquiv b).injective (by
            have hx := hpull_eq x
            have hc := congrArg (fun m => m.app b (Pseudofunctor.ofPresheaf.objEquiv b x.fst)) hcart.w
            simpa [t', Pseudofunctor.ofPresheafMap, Pseudofunctor.ofPresheaf.objEquiv] using
              hc.symm.trans (congrArg (g₂.app b) hx))) }
      map := fun m =>
        { fst := eqToHom ((Pseudofunctor.ofPresheaf.objEquiv b).injective (by
            have hf := Pseudofunctor.ofPresheaf.eq_of_hom m.fst
            simpa [Pseudofunctor.ofPresheaf.objEquiv] using congrArg (g₁.app b) hf))
          snd := m.snd
          w := hdisc_sub _ _ }
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> [exact hdisc_sub _ _; exact hsch_sub _ _]
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> [exact hdisc_sub _ _; exact hsch_sub _ _] }
  let bwd : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} q).app ⟨b⟩).toFunctor
        (t'.app ⟨b⟩).toFunctor ⥤
      CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor := fun b =>
    { obj := fun y =>
        { fst := (Pseudofunctor.ofPresheaf.objEquiv b).symm (pick b y).1
          snd := y.snd
          iso := eqToIso ((Pseudofunctor.ofPresheaf.objEquiv b).injective (by
            simpa [ht, Pseudofunctor.ofPresheafMap, Pseudofunctor.ofPresheaf.objEquiv] using
              (pick b y).2.1)) }
      map := fun {y₁ y₂} m =>
        { fst := eqToHom ((Pseudofunctor.ofPresheaf.objEquiv b).injective (by
            have h1 := Pseudofunctor.ofPresheaf.eq_of_hom m.fst
            have h2 := Pseudofunctor.ofPresheaf.eq_of_hom m.snd
            exact (hpb b).2.1 (pick b y₁).1 (pick b y₂).1
              ⟨(pick b y₁).2.1.trans ((congrArg (α.app b) h2).trans (pick b y₂).2.1.symm),
               (pick b y₁).2.2.trans (h1.trans (pick b y₂).2.2.symm)⟩))
          snd := m.snd
          w := hdisc_sub _ _ }
      map_id := fun _ => by apply CategoricalPullback.hom_ext <;> [exact hdisc_sub _ _; exact hsch_sub _ _]
      map_comp := fun _ _ => by apply CategoricalPullback.hom_ext <;> [exact hdisc_sub _ _; exact hsch_sub _ _] }
  let eqvB : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} q).app ⟨b⟩).toFunctor
        (t'.app ⟨b⟩).toFunctor ≌
      CategoricalPullback ((Pseudofunctor.ofPresheafMap.{u + 1} p).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor := fun b =>
    CategoryTheory.Equivalence.mk (bwd b) (fwd b)
      (NatIso.ofComponents
        (fun y => CategoricalPullback.mkIso
          (eqToIso ((Pseudofunctor.ofPresheaf.objEquiv b).injective (by
            simpa [bwd, fwd, Pseudofunctor.ofPresheaf.objEquiv] using (pick b y).2.2.symm)))
          (Iso.refl _)
          (hdisc_sub _ _))
        (fun _ => by apply CategoricalPullback.hom_ext <;> [exact hdisc_sub _ _; exact hsch_sub _ _]))
      (NatIso.ofComponents
        (fun x => CategoricalPullback.mkIso
          (eqToIso ((Pseudofunctor.ofPresheaf.objEquiv b).injective (by
            have hspec := (pick b ((fwd b).obj x)).2
            have heq := (hpb b).2.1 (pick b ((fwd b).obj x)).1
              (Pseudofunctor.ofPresheaf.objEquiv b x.fst)
              ⟨hspec.1.trans (hpull_eq x).symm, hspec.2⟩
            simpa [bwd, fwd, Pseudofunctor.ofPresheaf.objEquiv] using heq)))
          (Iso.refl _)
          (hdisc_sub _ _))
        (fun _ => by apply CategoricalPullback.hom_ext <;> [exact hdisc_sub _ _; exact hsch_sub _ _]))
  let R' : SpaceRep (Pseudofunctor.ofPresheafMap.{u + 1} p) t :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ bwd b
      isEquivalence := fun b =>
        letI : (R.equiv b).IsEquivalence := R.isEquivalence b
        ((R.equiv b).asEquivalence.trans (eqvB b)).isEquivalence_functor
      naturality := fun {b b'} u =>
        NatIso.ofComponents
          (fun z =>
            let hnat := (R.naturality u).hom.app z
            let y1 := (R.equiv b').obj (((Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor.obj z)
            let y0 := (R.equiv b).obj z
            CategoricalPullback.mkIso
              (eqToIso ((Pseudofunctor.ofPresheaf.objEquiv b').injective (by
                have hf1 := Pseudofunctor.ofPresheaf.eq_of_hom hnat.fst
                have hs1 := Pseudofunctor.ofPresheaf.eq_of_hom hnat.snd
                have heq := (hpb b').2.1 (pick b' y1).1
                  (A.map u (pick b y0).1)
                  ⟨(pick b' y1).2.1.trans ((congrArg (α.app b') hs1).trans
                      ((α.naturality_apply u _).trans
                        ((congrArg (B.map u) (pick b y0).2.1.symm).trans
                          (p.naturality_apply u (pick b y0).1).symm))),
                   (pick b' y1).2.2.trans (hf1.trans
                      ((congrArg (C.map u) (pick b y0).2.2.symm).trans
                        (g₁.naturality_apply u (pick b y0).1).symm))⟩
                simpa [bwd, Pseudofunctor.ofPresheaf.objEquiv] using heq)))
              (eqToIso ((Pseudofunctor.ofPresheaf.objEquiv b').injective (by
                exact Pseudofunctor.ofPresheaf.eq_of_hom hnat.snd)))
              (hdisc_sub _ _))
          (fun _ => by apply CategoricalPullback.hom_ext <;> [exact hdisc_sub _ _; exact hsch_sub _ _]) }
  have htoBase : R'.toBase = R.toBase := by
    ext b z
    rfl
  refine ⟨R', ?_⟩
  rw [htoBase]
  exact hPR

end HodgeAtoms.Stack
