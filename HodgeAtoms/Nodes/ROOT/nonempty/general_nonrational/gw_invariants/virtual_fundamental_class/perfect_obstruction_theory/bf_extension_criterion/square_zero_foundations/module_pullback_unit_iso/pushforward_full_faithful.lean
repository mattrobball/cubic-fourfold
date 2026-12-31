module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

/-- The induced map of sheaves of rings. -/
private abbrev psi := (sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app (ringCatSheaf B)

omit [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private lemma pushforward_faithful_aux : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (psi φ)).Faithful where
  map_injective {M N} {f g} h := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro X
    ext m
    have := congrArg (fun k => k.val.app X m) h
    exact this


omit [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private lemma linear_of_surj_aux (surj : Sheaf.IsLocallySurjective φ)
    {M N : SheafOfModules.{w} (ringCatSheaf B)}
    (g : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (psi φ)).obj M ⟶
      (SheafOfModules.pushforward.{w} (F := 𝟭 C) (psi φ)).obj N)
    (X : Cᵒᵖ) (r : (ringCatSheaf B).obj.obj X) (m : M.val.obj X) :
    (show N.val.obj X from g.val.app X (show ((SheafOfModules.pushforward.{w} (F := 𝟭 C)
      (psi φ)).obj M).val.obj X from r • m)) =
      r • (show N.val.obj X from g.val.app X m) := by
  have hS := Presheaf.imageSieve_mem τ φ.hom r
  refine N.isSheaf.isSeparated _ _ hS _ _ fun V f hf => ?_
  obtain ⟨t, ht⟩ := hf
  let gV : M.val.obj (op V) → N.val.obj (op V) := fun y => g.val.app (op V) y
  let gX : M.val.obj X → N.val.obj X := fun y => g.val.app X y
  have nat : ∀ y : M.val.obj X, N.val.map f.op (gX y) = gV (M.val.map f.op y) :=
    fun y => (PresheafOfModules.naturality_apply g.val f.op y).symm
  have lin : ∀ y : M.val.obj (op V),
      gV ((φ.hom.app (op V) t : (ringCatSheaf B).obj.obj (op V)) • y) =
        (φ.hom.app (op V) t : (ringCatSheaf B).obj.obj (op V)) • gV y :=
    fun y => (g.val.app (op V)).hom.map_smul t y
  have ht' : (φ.hom.app (op V) t : (ringCatSheaf B).obj.obj (op V)) =
      (ringCatSheaf B).obj.map f.op r := ht
  change N.val.map f.op (gX (r • m)) = N.val.map f.op (r • gX m)
  rw [nat, M.val.map_smul, ← ht']
  erw [lin]
  rw [ht', N.val.map_smul, nat]
  rfl


omit [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}] in
private lemma pushforward_full_aux (surj : Sheaf.IsLocallySurjective φ) :
    (SheafOfModules.pushforward.{w} (F := 𝟭 C) (psi φ)).Full where
  map_surjective {M N} g := by
    refine ⟨⟨PresheafOfModules.homMk
      (show M.val.presheaf ⟶ N.val.presheaf from
        (PresheafOfModules.toPresheaf (ringCatSheaf A).obj).map g.val)
      (fun X r m => linear_of_surj_aux φ surj g X r m)⟩, ?_⟩
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro X
    ext m
    rfl

/-- Restriction of scalars of sheaves of modules along a locally surjective map of sheaves of
commutative rings is fully faithful. -/
@[blueprint "pushforward_full_faithful_of_locally_surjective"]
theorem sheafModulePushforward_full_faithful_of_isLocallySurjective
    (surj : Sheaf.IsLocallySurjective φ) :
    (SheafOfModules.pushforward.{w} (F := 𝟭 C)
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app
          (ringCatSheaf B))).Full ∧
    (SheafOfModules.pushforward.{w} (F := 𝟭 C)
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app
          (ringCatSheaf B))).Faithful :=
  ⟨pushforward_full_aux φ surj, pushforward_faithful_aux φ⟩

end HodgeAtoms.Stack
