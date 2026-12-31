module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map

@[expose] public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms

section StrongTransOfFibredFunctor

open Bicategory
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

variable {C : Type u} [Category.{v} C]

section Generic

variable {K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- The chosen cartesian lift, typed with vertical-inclusion objects. -/
private abbrev cgL {R S : C} (d : K.obj ⟨op S⟩) (b : R ⟶ S) :
    (ι K R).obj ((K.map b.op.toLoc).toFunctor.obj d) ⟶ (ι K S).obj d :=
  cartesianLift d b

private lemma cg_ext {R S : C} {c : K.obj ⟨op R⟩} {d : K.obj ⟨op S⟩} {b : R ⟶ S}
    {m m' : c ⟶ (K.map b.op.toLoc).toFunctor.obj d}
    (h : (ι K R).map m ≫ cgL d b = (ι K R).map m' ≫ cgL d b) : m = m' := by
  erw [Stack.ι_map_comp_cartesianLift b m, Stack.ι_map_comp_cartesianLift b m'] at h
  injection h

private lemma cg_ι_inj {R : C} {c d : K.obj ⟨op R⟩} {m m' : c ⟶ d}
    (h : (ι K R).map m = (ι K R).map m') : m = m' := by
  change (⟨𝟙 R, m ≫ (K.mapId ⟨op R⟩).inv.toNatTrans.app d⟩ :
      Pseudofunctor.CoGrothendieck.Hom (⟨R, c⟩ : K.CoGrothendieck) ⟨R, d⟩) =
    ⟨𝟙 R, m' ≫ (K.mapId ⟨op R⟩).inv.toNatTrans.app d⟩ at h
  injection h with _ h1
  have h2 := h1 =≫ (K.mapId ⟨op R⟩).hom.toNatTrans.app d
  simpa [← Cat.Hom₂.comp_app] using h2

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private abbrev cgIhom {R : C} (d : K.obj ⟨op R⟩) :
    (K.map (𝟙 R).op.toLoc).toFunctor.obj d ⟶ d :=
  (K.mapId ⟨op R⟩).hom.toNatTrans.app d

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma cgI {R : C} (d : K.obj ⟨op R⟩) :
    (ι K R).map (cgIhom d) = cgL d (𝟙 R) := by
  ext
  · simp
  · simp [← Cat.Hom₂.comp_app]

private abbrev cgCinv {T R S : C} (d : K.obj ⟨op S⟩) (b₁ : R ⟶ S) (b₂ : T ⟶ R) :
    (K.map b₂.op.toLoc).toFunctor.obj ((K.map b₁.op.toLoc).toFunctor.obj d) ⟶
      (K.map (b₂ ≫ b₁).op.toLoc).toFunctor.obj d :=
  (K.mapComp b₁.op.toLoc b₂.op.toLoc).inv.toNatTrans.app d

private abbrev cgChom {T R S : C} (d : K.obj ⟨op S⟩) (b₁ : R ⟶ S) (b₂ : T ⟶ R) :
    (K.map (b₂ ≫ b₁).op.toLoc).toFunctor.obj d ⟶
      (K.map b₂.op.toLoc).toFunctor.obj ((K.map b₁.op.toLoc).toFunctor.obj d) :=
  (K.mapComp b₁.op.toLoc b₂.op.toLoc).hom.toNatTrans.app d

private lemma cgC_inv_hom {T R S : C} (d : K.obj ⟨op S⟩) (b₁ : R ⟶ S) (b₂ : T ⟶ R) :
    cgCinv d b₁ b₂ ≫ cgChom d b₁ b₂ = 𝟙 _ := by
  simp [← Cat.Hom₂.comp_app]

private lemma cgC_hom_inv {T R S : C} (d : K.obj ⟨op S⟩) (b₁ : R ⟶ S) (b₂ : T ⟶ R) :
    cgChom d b₁ b₂ ≫ cgCinv d b₁ b₂ = 𝟙 _ := by
  simp [← Cat.Hom₂.comp_app]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma cgC {T R S : C} (d : K.obj ⟨op S⟩) (b₁ : R ⟶ S) (b₂ : T ⟶ R) :
    cgL ((K.map b₁.op.toLoc).toFunctor.obj d) b₂ ≫ cgL d b₁ =
      (ι K T).map (cgCinv d b₁ b₂) ≫ cgL d (b₂ ≫ b₁) := by
  ext
  · simp
  · simp [K.mapComp_id_right_inv_app, Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom,
      ← Cat.Hom₂.comp_app]

private lemma cg_ext₂ {T R S : C} {c : K.obj ⟨op T⟩} {d : K.obj ⟨op S⟩}
    {b₁ : R ⟶ S} {b₂ : T ⟶ R}
    {m m' : c ⟶ (K.map b₂.op.toLoc).toFunctor.obj ((K.map b₁.op.toLoc).toFunctor.obj d)}
    (h : (ι K T).map m ≫ cgL _ b₂ ≫ cgL d b₁ =
      (ι K T).map m' ≫ cgL _ b₂ ≫ cgL d b₁) :
    m = m' := by
  rw [cgC, ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp] at h
  have := cg_ext h
  simpa [cgC_inv_hom] using this =≫ cgChom d b₁ b₂

private def cgV {R S : C} {c : K.obj ⟨op R⟩} {d : K.obj ⟨op S⟩}
    (g : (ι K R).obj c ⟶ (ι K S).obj d) (b : R ⟶ S) (hb : g.base = b) :
    c ⟶ (K.map b.op.toLoc).toFunctor.obj d :=
  g.fiber ≫ eqToHom (by rw [hb]; rfl)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma cgV_spec {R S : C} {c : K.obj ⟨op R⟩} {d : K.obj ⟨op S⟩}
    (g : (ι K R).obj c ⟶ (ι K S).obj d) (b : R ⟶ S) (hb : g.base = b) :
    (ι K R).map (cgV g b hb) ≫ cgL d b = g := by
  erw [Stack.ι_map_comp_cartesianLift b (cgV g b hb)]
  subst hb
  ext <;> simp [cgV]

end Generic

section Main

variable {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
  (f : F.CoGrothendieck ⥤ H.CoGrothendieck)
  (over : f ⋙ Pseudofunctor.CoGrothendieck.forget H ≅ Pseudofunctor.CoGrothendieck.forget F)

private abbrev sOb (x : F.CoGrothendieck) : x.base ⟶ (f.obj x).base := over.inv.app x

private abbrev sObj (x : F.CoGrothendieck) : H.CoGrothendieck :=
  Pseudofunctor.CoGrothendieck.domainCartesianLift (f.obj x).fiber (sOb f over x)

private abbrev sK (x : F.CoGrothendieck) : sObj f over x ⟶ f.obj x :=
  cartesianLift (f.obj x).fiber (sOb f over x)

private instance sK_isIso (x : F.CoGrothendieck) : IsIso (sK f over x) := by
  have := Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
    (f.obj x).fiber (sOb f over x)
  have : IsIso (sOb f over x) := inferInstanceAs (IsIso (over.inv.app x))
  exact Functor.IsStronglyCartesian.isIso_of_base_isIso
    (Pseudofunctor.CoGrothendieck.forget H) (sOb f over x) (sK f over x)

private lemma sMap_base {x y : F.CoGrothendieck} (u : x ⟶ y) :
    ((f.copyObj (sObj f over) (fun x => (asIso (sK f over x)).symm)).map u).base = u.base := by
  change (Pseudofunctor.CoGrothendieck.forget H).map
      (sK f over x ≫ f.map u ≫ inv (sK f over y)) = u.base
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv]
  have hn := over.hom.naturality u
  have hi : inv ((Pseudofunctor.CoGrothendieck.forget H).map (sK f over y)) = over.hom.app y := by
    change inv (over.inv.app y) = _
    simp
  rw [hi]
  change over.inv.app x ≫ (f ⋙ Pseudofunctor.CoGrothendieck.forget H).map u ≫
    over.hom.app y = _
  rw [hn]
  erw [over.inv_hom_id_app_assoc]
  rfl

private lemma sMap_id (x : F.CoGrothendieck) :
    (f.copyObj (sObj f over) (fun x => (asIso (sK f over x)).symm)).map (𝟙 x) = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ x

private lemma sMap_comp {x y z : F.CoGrothendieck} (u : x ⟶ y) (v : y ⟶ z) :
    (f.copyObj (sObj f over) (fun x => (asIso (sK f over x)).symm)).map (u ≫ v) =
      (f.copyObj (sObj f over) (fun x => (asIso (sK f over x)).symm)).map u ≫
        (f.copyObj (sObj f over) (fun x => (asIso (sK f over x)).symm)).map v :=
  Functor.map_comp _ u v

/-- The map of `f` transported along the cartesian lifts, typed with
vertical-inclusion objects: the map of `Functor.copyObj` for `f`. -/
private noncomputable abbrev sMapI {U V : C} {a : F.obj ⟨op U⟩} {a' : F.obj ⟨op V⟩}
    (u : (ι F U).obj a ⟶ (ι F V).obj a') :
    (ι H U).obj (sObj f over ⟨U, a⟩).fiber ⟶ (ι H V).obj (sObj f over ⟨V, a'⟩).fiber :=
  (f.copyObj (sObj f over) (fun x => (asIso (sK f over x)).symm)).map u

private lemma sMapI_base {U V : C} {a : F.obj ⟨op U⟩} {a' : F.obj ⟨op V⟩}
    (u : (ι F U).obj a ⟶ (ι F V).obj a') : (sMapI f over u).base = u.base :=
  sMap_base f over u

private lemma sMapI_comp {U V W : C} {a : F.obj ⟨op U⟩} {a' : F.obj ⟨op V⟩}
    {a'' : F.obj ⟨op W⟩}
    (u : (ι F U).obj a ⟶ (ι F V).obj a') (u' : (ι F V).obj a' ⟶ (ι F W).obj a'') :
    sMapI f over (u ≫ u') = sMapI f over u ≫ sMapI f over u' :=
  sMap_comp f over u u'

private lemma sMapI_ι_base {U : C} {a a' : F.obj ⟨op U⟩} (φ : a ⟶ a') :
    (sMapI f over ((ι F U).map φ)).base = 𝟙 U :=
  sMap_base f over _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private noncomputable abbrev sFib (U : C) : F.obj ⟨op U⟩ ⥤ H.obj ⟨op U⟩ where
  obj a := (sObj f over ⟨U, a⟩).fiber
  map φ :=
    letI : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 U)
        (sMapI f over ((ι F U).map φ)) :=
      IsHomLift.of_fac' (Pseudofunctor.CoGrothendieck.forget H) (𝟙 U)
        (sMapI f over ((ι F U).map φ)) rfl rfl
        (by
          change (sMapI f over ((ι F U).map φ)).base = 𝟙 U ≫ 𝟙 U ≫ 𝟙 U
          rw [sMapI_ι_base f over φ]; simp)
    HasFibers.Fib.homMk (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
      (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
      (sMapI f over ((ι F U).map φ))
  map_id a := by
    have : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 U)
        (sMapI f over ((ι F U).map (𝟙 a))) :=
      IsHomLift.of_fac' (Pseudofunctor.CoGrothendieck.forget H) (𝟙 U)
        (sMapI f over ((ι F U).map (𝟙 a))) rfl rfl
        (by
          change (sMapI f over ((ι F U).map (𝟙 a))).base = 𝟙 U ≫ 𝟙 U ≫ 𝟙 U
          rw [sMapI_ι_base f over (𝟙 a)]; simp)
    apply cg_ι_inj (R := U)
    calc (ι H U).map (HasFibers.Fib.homMk
            (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
            (a := (sObj f over ⟨U, a⟩).fiber) (b := (sObj f over ⟨U, a⟩).fiber)
            (sMapI f over ((ι F U).map (𝟙 a))))
        = sMapI f over ((ι F U).map (𝟙 a)) :=
          HasFibers.Fib.map_homMk (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
            (a := (sObj f over ⟨U, a⟩).fiber) (b := (sObj f over ⟨U, a⟩).fiber)
            (sMapI f over ((ι F U).map (𝟙 a)))
      _ = sMapI f over (𝟙 ((ι F U).obj a)) :=
          congrArg (sMapI f over) ((ι F U).map_id a)
      _ = 𝟙 ((ι H U).obj (sObj f over ⟨U, a⟩).fiber) := sMap_id f over _
      _ = (ι H U).map (𝟙 (sObj f over ⟨U, a⟩).fiber) := ((ι H U).map_id _).symm
  map_comp φ ψ := by
    have : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 U)
        (sMapI f over ((ι F U).map (φ ≫ ψ))) :=
      IsHomLift.of_fac' (Pseudofunctor.CoGrothendieck.forget H) (𝟙 U)
        (sMapI f over ((ι F U).map (φ ≫ ψ))) rfl rfl
        (by
          change (sMapI f over ((ι F U).map (φ ≫ ψ))).base = 𝟙 U ≫ 𝟙 U ≫ 𝟙 U
          rw [sMapI_ι_base f over (φ ≫ ψ)]; simp)
    have : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 U)
        (sMapI f over ((ι F U).map φ)) :=
      IsHomLift.of_fac' (Pseudofunctor.CoGrothendieck.forget H) (𝟙 U)
        (sMapI f over ((ι F U).map φ)) rfl rfl
        (by
          change (sMapI f over ((ι F U).map φ)).base = 𝟙 U ≫ 𝟙 U ≫ 𝟙 U
          rw [sMapI_ι_base f over φ]; simp)
    have : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 U)
        (sMapI f over ((ι F U).map ψ)) :=
      IsHomLift.of_fac' (Pseudofunctor.CoGrothendieck.forget H) (𝟙 U)
        (sMapI f over ((ι F U).map ψ)) rfl rfl
        (by
          change (sMapI f over ((ι F U).map ψ)).base = 𝟙 U ≫ 𝟙 U ≫ 𝟙 U
          rw [sMapI_ι_base f over ψ]; simp)
    apply cg_ι_inj (R := U)
    calc (ι H U).map (HasFibers.Fib.homMk
            (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
            (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
            (sMapI f over ((ι F U).map (φ ≫ ψ))))
        = sMapI f over ((ι F U).map (φ ≫ ψ)) :=
          HasFibers.Fib.map_homMk (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
            (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
            (sMapI f over ((ι F U).map (φ ≫ ψ)))
      _ = sMapI f over ((ι F U).map φ ≫ (ι F U).map ψ) :=
          congrArg (sMapI f over) ((ι F U).map_comp φ ψ)
      _ = sMapI f over ((ι F U).map φ) ≫ sMapI f over ((ι F U).map ψ) :=
          sMapI_comp f over _ _
      _ = (ι H U).map (HasFibers.Fib.homMk
              (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
              (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
              (sMapI f over ((ι F U).map φ))) ≫
            (ι H U).map (HasFibers.Fib.homMk
              (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
              (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
              (sMapI f over ((ι F U).map ψ))) :=
          congrArg₂ (· ≫ ·)
            (HasFibers.Fib.map_homMk (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
              (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
              (sMapI f over ((ι F U).map φ))).symm
            (HasFibers.Fib.map_homMk (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
              (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
              (sMapI f over ((ι F U).map ψ))).symm
      _ = (ι H U).map (HasFibers.Fib.homMk
              (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
              (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
              (sMapI f over ((ι F U).map φ)) ≫
            HasFibers.Fib.homMk
              (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
              (a := (sObj f over ⟨U, _⟩).fiber) (b := (sObj f over ⟨U, _⟩).fiber)
              (sMapI f over ((ι F U).map ψ))) :=
          ((ι H U).map_comp _ _).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma sFib_map_ι (U : C) {a a' : F.obj ⟨op U⟩} (φ : a ⟶ a') :
    (ι H U).map ((sFib f over U).map φ) = sMapI f over ((ι F U).map φ) := by
  have : (Pseudofunctor.CoGrothendieck.forget H).IsHomLift (𝟙 U)
      (sMapI f over ((ι F U).map φ)) :=
    IsHomLift.of_fac' (Pseudofunctor.CoGrothendieck.forget H) (𝟙 U)
      (sMapI f over ((ι F U).map φ)) rfl rfl
      (by
          change (sMapI f over ((ι F U).map φ)).base = 𝟙 U ≫ 𝟙 U ≫ 𝟙 U
          rw [sMapI_ι_base f over φ]; simp)
  exact HasFibers.Fib.map_homMk (p := Pseudofunctor.CoGrothendieck.forget H) (S := U)
    (a := (sObj f over ⟨U, a⟩).fiber) (b := (sObj f over ⟨U, a'⟩).fiber)
    (sMapI f over ((ι F U).map φ))

private noncomputable def sPsi {V U : C} (b : V ⟶ U) (a : F.obj ⟨op U⟩) :
    (sFib f over V).obj ((F.map b.op.toLoc).toFunctor.obj a) ⟶
      (H.map b.op.toLoc).toFunctor.obj ((sFib f over U).obj a) :=
  cgV (sMapI f over (cgL a b)) b (sMapI_base f over _)

private lemma sPsi_spec {V U : C} (b : V ⟶ U) (a : F.obj ⟨op U⟩) :
    (ι H V).map (sPsi f over b a) ≫ cgL ((sFib f over U).obj a) b =
      sMapI f over (cgL a b) :=
  cgV_spec _ _ _

private lemma sPsi_nat {V U : C} (b : V ⟶ U) {a a' : F.obj ⟨op U⟩} (φ : a ⟶ a') :
    (sFib f over V).map ((F.map b.op.toLoc).toFunctor.map φ) ≫ sPsi f over b a' =
      sPsi f over b a ≫ (H.map b.op.toLoc).toFunctor.map ((sFib f over U).map φ) := by
  have hTarget :
      (ι H V).map ((H.map b.op.toLoc).toFunctor.map ((sFib f over U).map φ)) ≫
          cgL ((sFib f over U).obj a') b =
        cgL ((sFib f over U).obj a) b ≫ (ι H U).map ((sFib f over U).map φ) :=
    (Stack.cartesianLift_comp_ι_map b ((sFib f over U).map φ)).symm
  have hSource :
      (ι F V).map ((F.map b.op.toLoc).toFunctor.map φ) ≫ cgL a' b =
        cgL a b ≫ (ι F U).map φ :=
    (Stack.cartesianLift_comp_ι_map b φ).symm
  apply cg_ext (b := b)
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, sPsi_spec, hTarget,
    ← Category.assoc, sPsi_spec, sFib_map_ι, sFib_map_ι, ← sMapI_comp, ← sMapI_comp, hSource]

private lemma sPsi_id (V : C) (a : F.obj ⟨op V⟩) :
    sPsi f over (𝟙 V) a ≫ cgIhom ((sFib f over V).obj a) = (sFib f over V).map (cgIhom a) := by
  apply cg_ι_inj
  rw [Functor.map_comp, cgI, sPsi_spec, sFib_map_ι, cgI]

private lemma sPsi_comp {V₀ V₁ V₂ : C} (b₁ : V₁ ⟶ V₀) (b₂ : V₂ ⟶ V₁)
    (a : F.obj ⟨op V₀⟩) :
    sPsi f over (b₂ ≫ b₁) a ≫ cgChom ((sFib f over V₀).obj a) b₁ b₂ =
      (sFib f over V₂).map (cgChom a b₁ b₂) ≫
        sPsi f over b₂ ((F.map b₁.op.toLoc).toFunctor.obj a) ≫
        (H.map b₂.op.toLoc).toFunctor.map (sPsi f over b₁ a) := by
  apply cg_ext₂ (b₁ := b₁) (b₂ := b₂)
  refine Eq.trans (b := sMapI f over (cgL a (b₂ ≫ b₁))) ?_ ?_
  · rw [cgC, Functor.map_comp, Category.assoc,
      ← Category.assoc ((ι H V₂).map (cgChom _ b₁ b₂)),
      ← Functor.map_comp, cgC_hom_inv, CategoryTheory.Functor.map_id, Category.id_comp, sPsi_spec]
  · symm
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, ← Category.assoc
      ((ι H V₂).map ((H.map b₂.op.toLoc).toFunctor.map (sPsi f over b₁ a)))]
    erw [← Stack.cartesianLift_comp_ι_map b₂ (sPsi f over b₁ a)]
    erw [Category.assoc, sPsi_spec, ← Category.assoc ((ι H V₂).map (sPsi f over b₂ _)),
      sPsi_spec, sFib_map_ι,
      ← sMapI_comp, ← sMapI_comp, cgC, ← Category.assoc, ← Functor.map_comp, cgC_hom_inv,
      CategoryTheory.Functor.map_id, Category.id_comp]

private noncomputable def sPsiIso (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩)) {V U : C}
    (b : V ⟶ U)
    (a : F.obj ⟨op U⟩) :
    (sFib f over V).obj ((F.map b.op.toLoc).toFunctor.obj a) ≅
      (H.map b.op.toLoc).toFunctor.obj ((sFib f over U).obj a) :=
  have := hH (op V)
  have : IsIso (sPsi f over b a) := IsGroupoid.all_isIso (C := H.obj ⟨op V⟩) _
  asIso (sPsi f over b a)

/-- The naturality isomorphism for `sTrans`, with components `sPsiIso`. Here `s_U` is the
fibre functor characterised by `ι_U^H (s_U φ) = s (ι_U^F φ)`, for the separate vertical
inclusions `ι_U^F : F(U) -> ∫F` and `ι_U^H : H(U) -> ∫H` (see `sFib_map_ι`). -/
private noncomputable def sNat (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    {V V' : LocallyDiscrete Cᵒᵖ} (g : V ⟶ V') :
    F.map g ≫ (sFib f over V'.as.unop).toCatHom ≅
      (sFib f over V.as.unop).toCatHom ≫ H.map g :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (app := fun a => sPsiIso f over hH g.as.unop a)
    (naturality := fun φ => sPsi_nat f over g.as.unop φ))

/-- The strong transformation `F -> H` built from a fibred functor, with component functors
`sFib` characterised by `ι_U^H (s_U φ) = s (ι_U^F φ)` for the separate vertical inclusions
`ι_U^F : F(U) -> ∫F` and `ι_U^H : H(U) -> ∫H`, and naturality isomorphisms `sNat`. -/
private noncomputable def sTrans (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩)) : F ⟶ H where
  app V := (sFib f over V.as.unop).toCatHom
  naturality g := sNat f over hH g
  naturality_naturality {V V'} g g' η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext a
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.Hom₂.id_app, Cat.Hom₂.id_app, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  naturality_id V := by
    apply Cat.Hom₂.ext
    ext a
    change sPsi f over (𝟙 V.as.unop) a ≫ cgIhom ((sFib f over V.as.unop).obj a) =
      (sFib f over V.as.unop).map (cgIhom a) ≫ 𝟙 _ ≫ 𝟙 _
    simp only [Category.comp_id]
    exact sPsi_id f over V.as.unop a
  naturality_comp {V₀ V₁ V₂} g g' := by
    apply Cat.Hom₂.ext
    ext a
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
    change sPsi f over (g'.as.unop ≫ g.as.unop) a ≫
        cgChom ((sFib f over V₀.as.unop).obj a) g.as.unop g'.as.unop =
      (sFib f over V₂.as.unop).map (cgChom a g.as.unop g'.as.unop) ≫ 𝟙 _ ≫
        sPsi f over g'.as.unop ((F.map g.as.unop.op.toLoc).toFunctor.obj a) ≫ 𝟙 _ ≫
        (H.map g'.as.unop.op.toLoc).toFunctor.map (sPsi f over g.as.unop a) ≫ 𝟙 _
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    exact sPsi_comp f over g.as.unop g'.as.unop a

private lemma sTrans_mapI (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩)) {U S : C}
    {a : F.obj ⟨op U⟩}
    {d : F.obj ⟨op S⟩} (ub : U ⟶ S) (uf : a ⟶ (F.map ub.op.toLoc).toFunctor.obj d) :
    (Pseudofunctor.CoGrothendieck.map (sTrans f over hH)).map
        (⟨ub, uf⟩ : (ι F U).obj a ⟶ (ι F S).obj d) =
      sMapI f over (⟨ub, uf⟩ : (ι F U).obj a ⟶ (ι F S).obj d) := by
  refine Eq.trans (?_ : _ = (ι H U).map ((sFib f over U).map uf ≫ sPsi f over ub d) ≫
    cgL ((sFib f over S).obj d) ub) ?_
  · exact (Stack.ι_map_comp_cartesianLift (G := H) (y := (sFib f over S).obj d) ub
      ((sFib f over U).map uf ≫ sPsi f over ub d)).symm
  · rw [Functor.map_comp, Category.assoc, sPsi_spec, sFib_map_ι, ← sMapI_comp]
    erw [Stack.ι_map_comp_cartesianLift ub uf]
    rfl

private lemma sTrans_map (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩)) {x y : F.CoGrothendieck}
    (u : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map (sTrans f over hH)).map u =
      (f.copyObj (sObj f over) (fun x => (asIso (sK f over x)).symm)).map u :=
  sTrans_mapI f over hH (U := x.base) (a := x.fiber) (S := y.base) (d := y.fiber) u.base u.fiber

private noncomputable def sE (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩)) :
    Pseudofunctor.CoGrothendieck.map (sTrans f over hH) ≅ f :=
  NatIso.ofComponents
    (fun x => (@asIso _ _ _ _ (sK f over x) (sK_isIso f over x) :
      (Pseudofunctor.CoGrothendieck.map (sTrans f over hH)).obj x ≅ f.obj x))
    (fun {x y} u => by
      rw [sTrans_map]
      change (sK f over x ≫ f.map u ≫ inv (sK f over y)) ≫ sK f over y =
        sK f over x ≫ f.map u
      simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id])

private lemma sE_cond (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩)) (x : F.CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.forget H).map ((sE f over hH).hom.app x) ≫ over.hom.app x =
      𝟙 x.base := by
  change over.inv.app x ≫ over.hom.app x = _
  exact over.inv_hom_id_app x

end Main

end StrongTransOfFibredFunctor

/-- The strong transformation induced by a functor over the base between total categories, with
groupoid target fibres. -/
@[no_expose] noncomputable def strongTransOfFibredFunctor {C : Type u} [Category.{v} C]
    {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (f : F.CoGrothendieck ⥤ H.CoGrothendieck)
    (over : f ⋙ Pseudofunctor.CoGrothendieck.forget H ≅ Pseudofunctor.CoGrothendieck.forget F) :
    F ⟶ H :=
  sTrans f over hH

/-- The canonical isomorphism from the total functor of `strongTransOfFibredFunctor` to the
given functor. -/
@[no_expose] noncomputable def strongTransOfFibredFunctorIso {C : Type u} [Category.{v} C]
    {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (f : F.CoGrothendieck ⥤ H.CoGrothendieck)
    (over : f ⋙ Pseudofunctor.CoGrothendieck.forget H ≅ Pseudofunctor.CoGrothendieck.forget F) :
    Pseudofunctor.CoGrothendieck.map (strongTransOfFibredFunctor hH f over) ≅ f :=
  sE f over hH

/-- `strongTransOfFibredFunctorIso` lies over the identity of the base. -/
theorem strongTransOfFibredFunctorIso_base {C : Type u} [Category.{v} C]
    {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (f : F.CoGrothendieck ⥤ H.CoGrothendieck)
    (over : f ⋙ Pseudofunctor.CoGrothendieck.forget H ≅ Pseudofunctor.CoGrothendieck.forget F)
    (x : F.CoGrothendieck) :
    (Pseudofunctor.CoGrothendieck.forget H).map
        ((strongTransOfFibredFunctorIso hH f over).hom.app x) ≫ over.hom.app x = 𝟙 x.base :=
  sE_cond f over hH x

/-- A functor over the base between total categories, with groupoid target fibres,
is induced by a strong transformation up to a natural isomorphism over the base. -/
@[blueprint "strong_trans_of_fibred_functor"]
theorem strongTrans_of_fibredFunctor {C : Type u} [Category.{v} C]
    {F H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (hH : ∀ U : Cᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (f : F.CoGrothendieck ⥤ H.CoGrothendieck)
    (over : f ⋙ Pseudofunctor.CoGrothendieck.forget H ≅ Pseudofunctor.CoGrothendieck.forget F) :
    ∃ α : F ⟶ H, ∃ e : Pseudofunctor.CoGrothendieck.map α ≅ f,
      ∀ x : F.CoGrothendieck,
        (Pseudofunctor.CoGrothendieck.forget H).map (e.hom.app x) ≫ over.hom.app x =
          𝟙 x.base :=
  ⟨strongTransOfFibredFunctor hH f over, strongTransOfFibredFunctorIso hH f over,
    strongTransOfFibredFunctorIso_base hH f over⟩

end HodgeAtoms
