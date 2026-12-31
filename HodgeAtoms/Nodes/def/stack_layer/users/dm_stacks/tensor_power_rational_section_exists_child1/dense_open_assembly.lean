module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.SheafOfTypes

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe v w u

/-- A compatible family of sections, each of which generates its stalk module with unique
coefficients, trivializes a presheaf of modules: the unit presheaf maps isomorphically to it
by sending a ring element `r` to `r • s`. -/
theorem presheafUnitIsoOfGeneratorFamily {C : Type v} [Category.{w, v} C]
    {R : Cᵒᵖ ⥤ RingCat.{u}} {M : PresheafOfModules.{u} R}
    (s : (X : Cᵒᵖ) → ↑(M.obj X))
    (hcompat : ∀ {X Y : Cᵒᵖ} (f : X ⟶ Y),
      (ConcreteCategory.hom (M.map f)) (s X) = s Y)
    (huniq : ∀ (X : Cᵒᵖ) (x : ↑(M.obj X)), ∃! r : ↑(R.obj X), r • s X = x) :
    Nonempty ((PresheafOfModules.unit R) ≅ M) := by
  let e : ∀ X : Cᵒᵖ, ↑(R.obj X) ≃ₗ[↑(R.obj X)] ↑(M.obj X) := fun X =>
    { toFun := fun r => r • s X
      invFun := fun x => Classical.choose (huniq X x).exists
      left_inv := fun r => (huniq X (r • s X)).unique
        (Classical.choose_spec (huniq X (r • s X)).exists) rfl
      right_inv := fun x => Classical.choose_spec (huniq X x).exists
      map_add' := fun a b => add_smul a b (s X)
      map_smul' := fun r a => by
        simp only [RingHom.id_apply, smul_eq_mul]
        exact mul_smul r a (s X) }
  let compIso : ∀ X : Cᵒᵖ, (PresheafOfModules.unit R).obj X ≅ M.obj X := fun X =>
    { hom := ModuleCat.ofHom (e X).toLinearMap
      inv := ModuleCat.ofHom (e X).symm.toLinearMap
      hom_inv_id := by
        ext
        show (e X).symm ((e X) (1 : ↑(R.obj X))) = 1
        exact (e X).left_inv 1
      inv_hom_id := by
        ext x
        show (e X) ((e X).symm x) = x
        exact (e X).right_inv x }
  refine ⟨PresheafOfModules.isoMk compIso ?_⟩
  intro X Y f
  apply ConcreteCategory.hom_ext
  intro a
  let b : ↑(R.obj X) := a
  show ((ConcreteCategory.hom (R.map f)) b) • s Y =
    (ConcreteCategory.hom (M.map f)) (b • s X)
  rw [PresheafOfModules.map_smul, hcompat f]
  rfl

/-- The final assembly step for a dense-open trivialization: on a full subcategory, a
compatible family of generators with unique coefficients makes the restricted sheaf of
modules isomorphic to the restricted unit, as presheaves of modules. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_assembly"]
theorem pushforwardIsoOfGeneratorFamily {C : Type v} [Category.{w, v} C]
    {J : GrothendieckTopology C} {Rsh : Sheaf J RingCat.{u}}
    (M : SheafOfModules Rsh) {P : ObjectProperty C}
    (s : ∀ X : P.FullSubcategoryᵒᵖ, ↑(M.val.obj ((ObjectProperty.ι P).op.obj X)))
    (hcompat : ∀ {X Y : P.FullSubcategoryᵒᵖ} (f : X ⟶ Y),
      (ConcreteCategory.hom (M.val.map ((ObjectProperty.ι P).op.map f))) (s X) = s Y)
    (huniq : ∀ (X : P.FullSubcategoryᵒᵖ) (x : ↑(M.val.obj ((ObjectProperty.ι P).op.obj X))),
      ∃! r : ↑(Rsh.obj.obj ((ObjectProperty.ι P).op.obj X)), r • s X = x) :
    Nonempty (@Iso _ _
      (PresheafOfModules.pushforward₀Obj (ObjectProperty.ι P) Rsh.obj M.val)
      (PresheafOfModules.pushforward₀Obj (ObjectProperty.ι P) Rsh.obj
        (SheafOfModules.unit Rsh).val)) := by
  obtain ⟨iso⟩ := presheafUnitIsoOfGeneratorFamily
    (R := (ObjectProperty.ι P).op ⋙ Rsh.obj)
    (M := PresheafOfModules.pushforward₀Obj (ObjectProperty.ι P) Rsh.obj M.val)
    s (fun f => by
      rw [PresheafOfModules.pushforward₀Obj_map]
      exact hcompat f) huniq
  exact ⟨iso.symm⟩

/-- The type-valued presheaf of sections of a sheaf of modules is a sheaf. -/
theorem sheafOfModules_presieveIsSheafForget {C : Type v} [Category.{w, v} C]
    {J : GrothendieckTopology C} {Rsh : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} Rsh) :
    Presieve.IsSheaf J (M.val.presheaf ⋙ forget AddCommGrpCat.{u}) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  exact Presheaf.isSheaf_comp_of_isSheaf J _ _ M.isSheaf

/-- The type-valued presheaf of sections of a sheaf of rings is a sheaf. -/
theorem ringSheaf_presieveIsSheafForget {C : Type v} [Category.{w, v} C]
    {J : GrothendieckTopology C} {Rsh : Sheaf J RingCat.{u}} :
    Presieve.IsSheaf J
      (Rsh.obj ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u} ⋙
        forget AddCommGrpCat.{u}) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  exact Presheaf.isSheaf_comp_of_isSheaf J Rsh.obj
    (forget₂ RingCat.{u} AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u})
    Rsh.property

/-- Restriction of sections of a sheaf of modules is semilinear over ring restriction. -/
theorem sheafOfModules_map_smul {C : Type v} [Category.{w, v} C]
    {J : GrothendieckTopology C} {Rsh : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} Rsh) {T V : C} (φ : T ⟶ V)
    (r : ↑(Rsh.obj.obj (Opposite.op V))) (z : ↑(M.val.obj (Opposite.op V))) :
    (ConcreteCategory.hom (M.val.map φ.op)) (r • z) =
      (ConcreteCategory.hom (Rsh.obj.map φ.op)) r •
        (ConcreteCategory.hom (M.val.map φ.op)) z :=
  M.val.map_smul φ.op r z

/-- Gluing step 5, generators: if `s` over one chart `U` is independent of the arrow
into `U` and natural in the arrow, and the arrows admitting a map to `U` cover every
object `X` satisfying `P`, then a section over such an `X` restricting along every such
arrow to `s` of every arrow into `U` exists. -/
theorem gluedGenerator_exists {C : Type v} [Category.{w, v} C]
    {J : GrothendieckTopology C} {Rsh : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} Rsh) {P : ObjectProperty C} (U : C)
    (s : ∀ {V : C} (_f : V ⟶ U), ↑(M.val.obj (Opposite.op V)))
    (hnat : ∀ {T V : C} (φ : T ⟶ V) (f : V ⟶ U),
      (ConcreteCategory.hom (M.val.map φ.op)) (s f) = s (φ ≫ f))
    (hindep : ∀ {V : C} (f g : V ⟶ U), s f = s g)
    (hcover : ∀ (X : C), P X →
      Sieve.generate (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) ∈ J X)
    (X : C) (hX : P X) :
    ∃ t : ↑(M.val.obj (Opposite.op X)), ∀ {V : C} (a : V ⟶ X) (u : V ⟶ U),
      (ConcreteCategory.hom (M.val.map a.op)) t = s u := by
  classical
  have hfam : Presieve.IsSheafFor (M.val.presheaf ⋙ forget AddCommGrpCat.{u})
      (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) :=
    (sheafOfModules_presieveIsSheafForget M).isSheafFor _ (hcover X hX)
  let x : Presieve.FamilyOfElements (M.val.presheaf ⋙ forget AddCommGrpCat.{u})
      (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) :=
    fun {Y} (a : Y ⟶ X) (ha : Nonempty (Y ⟶ U)) => s (Classical.choice ha)
  have hcomp : x.Compatible := by
    intro _Y₁ _Y₂ _Z g₁ g₂ _f₁ _f₂ h₁ h₂ _hcomm
    change (ConcreteCategory.hom (M.val.map g₁.op))
        (s (Classical.choice h₁)) =
      (ConcreteCategory.hom (M.val.map g₂.op)) (s (Classical.choice h₂))
    rw [hnat g₁ (Classical.choice h₁), hnat g₂ (Classical.choice h₂)]
    exact hindep _ _
  refine ⟨hfam.amalgamate x hcomp, fun {V} (a : V ⟶ X) (u : V ⟶ U) => ?_⟩
  rw [← hindep (Classical.choice (⟨u⟩ : Nonempty (V ⟶ U))) u]
  exact Presieve.IsSheafFor.valid_glue hfam hcomp a ⟨u⟩

/-- Gluing step 5, coefficients: a glued generator from `gluedGenerator_exists`
generates uniquely, assuming every section over every domain of an arrow into `U`
is uniquely a scalar multiple of `s` of that arrow. -/
theorem existsUnique_smul_of_gluedGenerator {C : Type v} [Category.{w, v} C]
    {J : GrothendieckTopology C} {Rsh : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} Rsh) {P : ObjectProperty C} (U : C)
    (s : ∀ {V : C} (_f : V ⟶ U), ↑(M.val.obj (Opposite.op V)))
    (hnat : ∀ {T V : C} (φ : T ⟶ V) (f : V ⟶ U),
      (ConcreteCategory.hom (M.val.map φ.op)) (s f) = s (φ ≫ f))
    (hindep : ∀ {V : C} (f g : V ⟶ U), s f = s g)
    (huniqU : ∀ {V : C} (f : V ⟶ U) (m : ↑(M.val.obj (Opposite.op V))),
      ∃! r : ↑(Rsh.obj.obj (Opposite.op V)), r • s f = m)
    (hcover : ∀ (X : C), P X →
      Sieve.generate (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) ∈ J X)
    (X : C) (hX : P X)
    (t : ↑(M.val.obj (Opposite.op X)))
    (ht : ∀ {V : C} (a : V ⟶ X) (u : V ⟶ U),
      (ConcreteCategory.hom (M.val.map a.op)) t = s u)
    (m : ↑(M.val.obj (Opposite.op X))) :
    ∃! r : ↑(Rsh.obj.obj (Opposite.op X)), r • t = m := by
  classical
  have hMfam : Presieve.IsSheafFor (M.val.presheaf ⋙ forget AddCommGrpCat.{u})
      (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) :=
    (sheafOfModules_presieveIsSheafForget M).isSheafFor _ (hcover X hX)
  have hRfam : Presieve.IsSheafFor
      (Rsh.obj ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u} ⋙
        forget AddCommGrpCat.{u})
      (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) :=
    (ringSheaf_presieveIsSheafForget).isSheafFor _ (hcover X hX)
  let coeff : ∀ {Y : C} (a : Y ⟶ X) (ha : Nonempty (Y ⟶ U)),
      ↑(Rsh.obj.obj (Opposite.op Y)) :=
    fun {Y} (a : Y ⟶ X) (ha : Nonempty (Y ⟶ U)) =>
      Classical.choose
        ((huniqU (Classical.choice ha)
          ((ConcreteCategory.hom (M.val.map a.op)) m)).exists)
  have hcoeff_spec : ∀ {Y : C} (a : Y ⟶ X) (ha : Nonempty (Y ⟶ U)),
      (coeff a ha) • s (Classical.choice ha) =
        (ConcreteCategory.hom (M.val.map a.op)) m :=
    fun {Y} (a : Y ⟶ X) (ha : Nonempty (Y ⟶ U)) =>
      Classical.choose_spec
        ((huniqU (Classical.choice ha)
          ((ConcreteCategory.hom (M.val.map a.op)) m)).exists)
  let y : Presieve.FamilyOfElements
      (Rsh.obj ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u} ⋙
        forget AddCommGrpCat.{u})
      (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) :=
    fun {Y} (a : Y ⟶ X) (ha : Nonempty (Y ⟶ U)) => coeff a ha
  have hcomp : y.Compatible := by
    intro _Y₁ _Y₂ _Z g₁ g₂ f₁ f₂ h₁ h₂ hcomm
    change (ConcreteCategory.hom (Rsh.obj.map g₁.op)) (y f₁ h₁) =
      (ConcreteCategory.hom (Rsh.obj.map g₂.op)) (y f₂ h₂)
    have e₁ : (ConcreteCategory.hom (Rsh.obj.map g₁.op)) (y f₁ h₁) •
        s (g₁ ≫ Classical.choice h₁) =
        (ConcreteCategory.hom (M.val.map (g₁ ≫ f₁).op)) m := by
      have step1 : (ConcreteCategory.hom (Rsh.obj.map g₁.op)) (y f₁ h₁) •
            s (g₁ ≫ Classical.choice h₁) =
          (ConcreteCategory.hom (Rsh.obj.map g₁.op)) (y f₁ h₁) •
            (ConcreteCategory.hom (M.val.map g₁.op))
              (s (Classical.choice h₁)) :=
        congrArg ((ConcreteCategory.hom (Rsh.obj.map g₁.op)) (y f₁ h₁) • ·)
          (hnat g₁ (Classical.choice h₁)).symm
      have step2 : (ConcreteCategory.hom (Rsh.obj.map g₁.op)) (y f₁ h₁) •
            (ConcreteCategory.hom (M.val.map g₁.op))
              (s (Classical.choice h₁)) =
          (ConcreteCategory.hom (M.val.map g₁.op))
            ((coeff f₁ h₁) • s (Classical.choice h₁)) :=
        (sheafOfModules_map_smul M g₁ (coeff f₁ h₁)
          (s (Classical.choice h₁))).symm
      have step3 : (ConcreteCategory.hom (M.val.map g₁.op))
            ((coeff f₁ h₁) • s (Classical.choice h₁)) =
          (ConcreteCategory.hom (M.val.map g₁.op))
            ((ConcreteCategory.hom (M.val.map f₁.op)) m) :=
        congrArg (ConcreteCategory.hom (M.val.map g₁.op))
          (hcoeff_spec f₁ h₁)
      exact step1.trans (step2.trans
        (step3.trans (PresheafOfModules.map_comp_apply M.val f₁.op g₁.op m).symm))
    have e₂ : (ConcreteCategory.hom (Rsh.obj.map g₂.op)) (y f₂ h₂) •
        s (g₂ ≫ Classical.choice h₂) =
        (ConcreteCategory.hom (M.val.map (g₂ ≫ f₂).op)) m := by
      have step1 : (ConcreteCategory.hom (Rsh.obj.map g₂.op)) (y f₂ h₂) •
            s (g₂ ≫ Classical.choice h₂) =
          (ConcreteCategory.hom (Rsh.obj.map g₂.op)) (y f₂ h₂) •
            (ConcreteCategory.hom (M.val.map g₂.op))
              (s (Classical.choice h₂)) :=
        congrArg ((ConcreteCategory.hom (Rsh.obj.map g₂.op)) (y f₂ h₂) • ·)
          (hnat g₂ (Classical.choice h₂)).symm
      have step2 : (ConcreteCategory.hom (Rsh.obj.map g₂.op)) (y f₂ h₂) •
            (ConcreteCategory.hom (M.val.map g₂.op))
              (s (Classical.choice h₂)) =
          (ConcreteCategory.hom (M.val.map g₂.op))
            ((coeff f₂ h₂) • s (Classical.choice h₂)) :=
        (sheafOfModules_map_smul M g₂ (coeff f₂ h₂)
          (s (Classical.choice h₂))).symm
      have step3 : (ConcreteCategory.hom (M.val.map g₂.op))
            ((coeff f₂ h₂) • s (Classical.choice h₂)) =
          (ConcreteCategory.hom (M.val.map g₂.op))
            ((ConcreteCategory.hom (M.val.map f₂.op)) m) :=
        congrArg (ConcreteCategory.hom (M.val.map g₂.op))
          (hcoeff_spec f₂ h₂)
      exact step1.trans (step2.trans
        (step3.trans (PresheafOfModules.map_comp_apply M.val f₂.op g₂.op m).symm))
    rw [hcomm] at e₁
    rw [hindep (g₂ ≫ Classical.choice h₂) (g₁ ≫ Classical.choice h₁)] at e₂
    exact (huniqU (g₁ ≫ Classical.choice h₁) _).unique e₁ e₂
  let r : ↑(Rsh.obj.obj (Opposite.op X)) := hRfam.amalgamate y hcomp
  have hr_glue : ∀ {Y : C} (a : Y ⟶ X) (ha : Nonempty (Y ⟶ U)),
      (ConcreteCategory.hom (Rsh.obj.map a.op)) r = y a ha :=
    fun {Y} (a : Y ⟶ X) (ha : Nonempty (Y ⟶ U)) =>
      Presieve.IsSheafFor.valid_glue hRfam hcomp a ha
  have hr_spec : r • t = m := by
    apply hMfam.isSeparatedFor.ext
    intro _Y a ha
    change (ConcreteCategory.hom (M.val.map a.op)) (r • t) =
      (ConcreteCategory.hom (M.val.map a.op)) m
    rw [sheafOfModules_map_smul, hr_glue a ha, ht a (Classical.choice ha)]
    exact hcoeff_spec a ha
  refine ⟨r, hr_spec, fun r' hr' => ?_⟩
  apply hRfam.isSeparatedFor.ext
  intro _Y a ha
  change (ConcreteCategory.hom (Rsh.obj.map a.op)) r' =
    (ConcreteCategory.hom (Rsh.obj.map a.op)) r
  apply (huniqU (Classical.choice ha)
    ((ConcreteCategory.hom (M.val.map a.op)) m)).unique
  · have step1 : (ConcreteCategory.hom (Rsh.obj.map a.op)) r' •
          s (Classical.choice ha) =
        (ConcreteCategory.hom (Rsh.obj.map a.op)) r' •
          (ConcreteCategory.hom (M.val.map a.op)) t :=
      congrArg ((ConcreteCategory.hom (Rsh.obj.map a.op)) r' • ·)
        (ht a (Classical.choice ha)).symm
    have step2 : (ConcreteCategory.hom (Rsh.obj.map a.op)) r' •
          (ConcreteCategory.hom (M.val.map a.op)) t =
        (ConcreteCategory.hom (M.val.map a.op)) (r' • t) :=
      (sheafOfModules_map_smul M a r' t).symm
    exact step1.trans (step2.trans
      (congrArg (ConcreteCategory.hom (M.val.map a.op)) hr'))
  · have step1 : (ConcreteCategory.hom (Rsh.obj.map a.op)) r •
          s (Classical.choice ha) =
        (ConcreteCategory.hom (Rsh.obj.map a.op)) r •
          (ConcreteCategory.hom (M.val.map a.op)) t :=
      congrArg ((ConcreteCategory.hom (Rsh.obj.map a.op)) r • ·)
        (ht a (Classical.choice ha)).symm
    have step2 : (ConcreteCategory.hom (Rsh.obj.map a.op)) r •
          (ConcreteCategory.hom (M.val.map a.op)) t =
        (ConcreteCategory.hom (M.val.map a.op)) (r • t) :=
      (sheafOfModules_map_smul M a r t).symm
    exact step1.trans (step2.trans
      (congrArg (ConcreteCategory.hom (M.val.map a.op)) hr_spec))

/-- Gluing step 5, naturality: two glued generators are compatible with restriction
along every arrow between objects satisfying `P`, by separatedness over the source
cover and the restriction rule for both generators. -/
theorem gluedGenerator_map {C : Type v} [Category.{w, v} C]
    {J : GrothendieckTopology C} {Rsh : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} Rsh) {P : ObjectProperty C} (U : C)
    (s : ∀ {V : C} (_f : V ⟶ U), ↑(M.val.obj (Opposite.op V)))
    (hcover : ∀ (X : C), P X →
      Sieve.generate (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) ∈ J X)
    {Y X : C} (hY : P Y)
    (tX : ↑(M.val.obj (Opposite.op X)))
    (htX : ∀ {V : C} (a : V ⟶ X) (u : V ⟶ U),
      (ConcreteCategory.hom (M.val.map a.op)) tX = s u)
    (tY : ↑(M.val.obj (Opposite.op Y)))
    (htY : ∀ {V : C} (a : V ⟶ Y) (u : V ⟶ U),
      (ConcreteCategory.hom (M.val.map a.op)) tY = s u)
    (φ : Y ⟶ X) :
    (ConcreteCategory.hom (M.val.map φ.op)) tX = tY := by
  classical
  have hMfam : Presieve.IsSheafFor (M.val.presheaf ⋙ forget AddCommGrpCat.{u})
      (fun {Z : C} (_f : Z ⟶ Y) => Nonempty (Z ⟶ U)) :=
    (sheafOfModules_presieveIsSheafForget M).isSheafFor _ (hcover Y hY)
  apply hMfam.isSeparatedFor.ext
  intro _Z a ha
  change (ConcreteCategory.hom (M.val.map a.op))
      ((ConcreteCategory.hom (M.val.map φ.op)) tX) =
    (ConcreteCategory.hom (M.val.map a.op)) tY
  rw [← PresheafOfModules.map_comp_apply, ← op_comp, htX (a ≫ φ) (Classical.choice ha),
    htY a (Classical.choice ha)]

/-- Gluing step 5, assembly: a natural, arrow-independent family `s` over one chart
`U`, generating uniquely over every domain of an arrow into `U`, with the arrows
admitting a map to `U` covering every object satisfying `P`, restricts over the full
subcategory on `P` isomorphically to the unit. -/
theorem pushforwardIsoOfChartGeneratorFamily {C : Type v} [Category.{w, v} C]
    {J : GrothendieckTopology C} {Rsh : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} Rsh) {P : ObjectProperty C} (U : C)
    (s : ∀ {V : C} (_f : V ⟶ U), ↑(M.val.obj (Opposite.op V)))
    (hnat : ∀ {T V : C} (φ : T ⟶ V) (f : V ⟶ U),
      (ConcreteCategory.hom (M.val.map φ.op)) (s f) = s (φ ≫ f))
    (hindep : ∀ {V : C} (f g : V ⟶ U), s f = s g)
    (huniqU : ∀ {V : C} (f : V ⟶ U) (m : ↑(M.val.obj (Opposite.op V))),
      ∃! r : ↑(Rsh.obj.obj (Opposite.op V)), r • s f = m)
    (hcover : ∀ (X : C), P X →
      Sieve.generate (fun {Y : C} (_f : Y ⟶ X) => Nonempty (Y ⟶ U)) ∈ J X) :
    Nonempty (@Iso _ _
      (PresheafOfModules.pushforward₀Obj (ObjectProperty.ι P) Rsh.obj M.val)
      (PresheafOfModules.pushforward₀Obj (ObjectProperty.ι P) Rsh.obj
        (SheafOfModules.unit Rsh).val)) := by
  classical
  have hex : ∀ X : P.FullSubcategoryᵒᵖ,
      ∃ t : ↑(M.val.obj ((ObjectProperty.ι P).op.obj X)),
        ∀ {V : C} (a : V ⟶ X.unop.obj) (u : V ⟶ U),
          (ConcreteCategory.hom (M.val.map a.op)) t = s u :=
    fun X => gluedGenerator_exists M U s hnat hindep hcover
      X.unop.obj X.unop.property
  let t : ∀ X : P.FullSubcategoryᵒᵖ,
      ↑(M.val.obj ((ObjectProperty.ι P).op.obj X)) :=
    fun X => Classical.choose (hex X)
  have ht : ∀ X : P.FullSubcategoryᵒᵖ, ∀ {V : C} (a : V ⟶ X.unop.obj)
      (u : V ⟶ U), (ConcreteCategory.hom (M.val.map a.op)) (t X) = s u :=
    fun X => Classical.choose_spec (hex X)
  refine pushforwardIsoOfGeneratorFamily M t ?_ ?_
  · intro X Y f
    exact gluedGenerator_map M U s hcover Y.unop.property (t X) (ht X) (t Y)
      (ht Y) ((ObjectProperty.ι P).map f.unop)
  · intro X x
    exact existsUnique_smul_of_gluedGenerator M U s hnat hindep huniqU hcover
      X.unop.obj X.unop.property (t X) (ht X) x

end HodgeAtoms.Stack
