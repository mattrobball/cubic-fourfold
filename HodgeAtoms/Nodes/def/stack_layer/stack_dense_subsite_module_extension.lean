module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DenseSubsiteModules

public section

open CategoryTheory Opposite

universe w u₁ v₁ u₂ v₂

namespace HodgeAtoms.Stack

/-- A sheaf of sets on a site whose restriction to a dense subsite underlies a sheaf of modules
underlies a sheaf of modules extending it. -/
@[blueprint "stack_dense_subsite_module_extension"]
theorem exists_moduleExtension_of_denseSubsite {C : Type u₁} [Category.{v₁} C] {D : Type u₂}
    [Category.{v₂} D] (J : GrothendieckTopology C) (K : GrothendieckTopology D) (Φ : C ⥤ D)
    [Φ.IsDenseSubsite J K] (R : Sheaf K RingCat.{w}) (F : Dᵒᵖ ⥤ Type w)
    (hF : Presheaf.IsSheaf K F)
    (N : SheafOfModules.{w} ((Φ.sheafPushforwardContinuous RingCat.{w} J K).obj R))
    (e : Φ.op ⋙ F ≅ N.val.presheaf ⋙ forget AddCommGrpCat.{w}) :
    ∃ M : SheafOfModules.{w} R,
      Nonempty (M.val.presheaf ⋙ forget AddCommGrpCat.{w} ≅ F) ∧
      Nonempty ((SheafOfModules.pushforward (F := Φ)
        (𝟙 ((Φ.sheafPushforwardContinuous RingCat.{w} J K).obj R))).obj M ≅ N) := by
  have := Functor.IsDenseSubsite.isCoverDense J K Φ
  have := Functor.IsDenseSubsite.isLocallyFull J K Φ
  let FS : Sheaf K (Type w) := ⟨F, hF⟩
  let E : ∀ Y : C, F.obj (op (Φ.obj Y)) ≃ N.val.presheaf.obj (op Y) := fun Y => (e.app (op Y)).toEquiv
  have hE : ∀ {Y Y' : C} (f : Y' ⟶ Y) (x : F.obj (op (Φ.obj Y))),
      E Y' (F.map (Φ.map f).op x) = N.val.presheaf.map f.op (E Y x) := fun f x =>
    CategoryTheory.congr_fun (e.hom.naturality f.op) x
  have hE' : ∀ {Y Y' : C} (f : Y' ⟶ Y) (x : N.val.presheaf.obj (op Y)),
      F.map (Φ.map f).op ((E Y).symm x) = (E Y').symm (N.val.presheaf.map f.op x) := fun f x =>
    (E _).injective (by rw [hE, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  let P : Dᵒᵖ ⥤ Type w :=
    { obj := fun U => F.obj U × F.obj U
      map := fun f => TypeCat.ofHom (fun x => (F.map f x.1, F.map f x.2))
      map_id := fun U => by
        ext x <;> simp
      map_comp := fun f g => by
        ext x <;> simp }
  let T : Dᵒᵖ ⥤ Type w := (Functor.const Dᵒᵖ).obj PUnit
  let addC : Φ.op ⋙ P ⟶ Φ.op ⋙ FS.obj :=
    { app := fun Y => TypeCat.ofHom (fun x => (E Y.unop).symm (E Y.unop x.1 + E Y.unop x.2))
      naturality := fun Y Y' f => by
        ext x
        change (E Y'.unop).symm (E Y'.unop (F.map (Φ.map f.unop).op x.1) +
            E Y'.unop (F.map (Φ.map f.unop).op x.2)) =
          F.map (Φ.map f.unop).op ((E Y.unop).symm (E Y.unop x.1 + E Y.unop x.2))
        rw [hE, hE, hE']
        exact congrArg (E Y'.unop).symm
          (_root_.map_add (N.val.presheaf.map f.unop.op).hom _ _).symm }
  let negC : Φ.op ⋙ F ⟶ Φ.op ⋙ FS.obj :=
    { app := fun Y => TypeCat.ofHom (fun x => (E Y.unop).symm (-(E Y.unop x)))
      naturality := fun Y Y' f => by
        ext x
        change (E Y'.unop).symm (-(E Y'.unop (F.map (Φ.map f.unop).op x))) =
          F.map (Φ.map f.unop).op ((E Y.unop).symm (-(E Y.unop x)))
        rw [hE, hE']
        exact congrArg (E Y'.unop).symm
          (_root_.map_neg (N.val.presheaf.map f.unop.op).hom _).symm }
  let zeroC : Φ.op ⋙ T ⟶ Φ.op ⋙ FS.obj :=
    { app := fun Y => TypeCat.ofHom (fun _ => (E Y.unop).symm 0)
      naturality := fun Y Y' f => by
        ext x
        change (E Y'.unop).symm 0 = F.map (Φ.map f.unop).op ((E Y.unop).symm 0)
        rw [hE']
        exact congrArg (E Y'.unop).symm
          (_root_.map_zero (N.val.presheaf.map f.unop.op).hom).symm }
  let addD : P ⟶ F := Functor.IsCoverDense.Types.presheafHom (G := Φ) (K := K) addC
  let negD : F ⟶ F := Functor.IsCoverDense.Types.presheafHom (G := Φ) (K := K) negC
  let zeroD : T ⟶ F := Functor.IsCoverDense.Types.presheafHom (G := Φ) (K := K) zeroC
  let pair : ∀ U : Dᵒᵖ, F.obj U → F.obj U → P.obj U := fun U a b => Prod.mk a b
  let add : ∀ U : Dᵒᵖ, F.obj U → F.obj U → F.obj U := fun U a b => addD.app U (pair U a b)
  let neg : ∀ U : Dᵒᵖ, F.obj U → F.obj U := fun U a => negD.app U a
  let zero : ∀ U : Dᵒᵖ, F.obj U := fun U => zeroD.app U PUnit.unit
  have add_res : ∀ {U V : Dᵒᵖ} (f : U ⟶ V) (a b : F.obj U),
      F.map f (add U a b) = add V (F.map f a) (F.map f b) := fun f a b =>
    (CategoryTheory.congr_fun (addD.naturality f) (pair _ a b)).symm
  have neg_res : ∀ {U V : Dᵒᵖ} (f : U ⟶ V) (a : F.obj U),
      F.map f (neg U a) = neg V (F.map f a) := fun f a =>
    (CategoryTheory.congr_fun (negD.naturality f) a).symm
  have zero_res : ∀ {U V : Dᵒᵖ} (f : U ⟶ V), F.map f (zero U) = zero V := fun f =>
    (CategoryTheory.congr_fun (zeroD.naturality f) PUnit.unit).symm
  have add_loc : ∀ {U : D} {Y : C} (h : Φ.obj Y ⟶ U) (a b : F.obj (op U)),
      F.map h.op (add (op U) a b) =
        (E Y).symm (E Y (F.map h.op a) + E Y (F.map h.op b)) := fun h a b =>
    Functor.IsCoverDense.Types.appHom_restrict (G := Φ) (K := K) addC h.op (pair _ a b)
  have neg_loc : ∀ {U : D} {Y : C} (h : Φ.obj Y ⟶ U) (a : F.obj (op U)),
      F.map h.op (neg (op U) a) = (E Y).symm (-(E Y (F.map h.op a))) := fun h a =>
    Functor.IsCoverDense.Types.appHom_restrict (G := Φ) (K := K) negC h.op a
  have zero_loc : ∀ {U : D} {Y : C} (h : Φ.obj Y ⟶ U),
      F.map h.op (zero (op U)) = (E Y).symm 0 := fun h =>
    Functor.IsCoverDense.Types.appHom_restrict (G := Φ) (K := K) zeroC h.op PUnit.unit
  have ext' : ∀ (U : Dᵒᵖ) (a b : F.obj U),
      (∀ (Y : C) (h : Φ.obj Y ⟶ U.unop), F.map h.op a = F.map h.op b) → a = b :=
    fun U a b h => Functor.IsCoverDense.ext (K := K) Φ FS U.unop (fun {Y} f => h Y f)
  let grp : ∀ U : Dᵒᵖ, AddCommGroup (F.obj U) := fun U =>
    letI : Add (F.obj U) := ⟨add U⟩
    letI : Neg (F.obj U) := ⟨neg U⟩
    letI : Zero (F.obj U) := ⟨zero U⟩
    { AddGroup.ofLeftAxioms (G := F.obj U)
      (fun a b c => ext' U _ _ (fun Y h => by
        change F.map h.op (add U (add U a b) c) = F.map h.op (add U a (add U b c))
        rw [add_loc, add_loc, add_loc, add_loc, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          add_assoc]))
      (fun a => ext' U _ _ (fun Y h => by
        change F.map h.op (add U (zero U) a) = F.map h.op a
        rw [add_loc, zero_loc, Equiv.apply_symm_apply, zero_add, Equiv.symm_apply_apply]))
      (fun a => ext' U _ _ (fun Y h => by
        change F.map h.op (add U (neg U a) a) = F.map h.op (zero U)
        rw [add_loc, neg_loc, zero_loc, Equiv.apply_symm_apply, neg_add_cancel])) with
      add_comm := fun a b => ext' U _ _ (fun Y h => by
        change F.map h.op (add U a b) = F.map h.op (add U b a)
        rw [add_loc, add_loc, add_comm]) }
  letI := grp
  let G₀ : Dᵒᵖ ⥤ AddCommGrpCat.{w} :=
    { obj := fun U => AddCommGrpCat.of (F.obj U)
      map := fun {U V} f => AddCommGrpCat.ofHom
        (AddMonoidHom.mk' (fun a => F.map f a) (fun a b => add_res f a b))
      map_id := fun U => by
        ext x
        exact CategoryTheory.congr_fun (F.map_id U) x
      map_comp := fun f g => by
        ext x
        exact CategoryTheory.congr_fun (F.map_comp f g) x }
  have forgetIso : G₀ ⋙ forget AddCommGrpCat.{w} ≅ F :=
    NatIso.ofComponents (fun U => Iso.refl _) (fun f => rfl)
  have hG : Presheaf.IsSheaf K G₀ :=
    Presheaf.isSheaf_of_isSheaf_comp K G₀ (forget AddCommGrpCat.{w})
      ((Presheaf.isSheaf_of_iso_iff forgetIso).2 hF)
  let G : Sheaf K AddCommGrpCat.{w} := ⟨G₀, hG⟩
  have E_add : ∀ (Y : C) (a b : F.obj (op (Φ.obj Y))),
      E Y (add (op (Φ.obj Y)) a b) = E Y a + E Y b := by
    intro Y a b
    have h := add_loc (𝟙 (Φ.obj Y)) a b
    simp only [op_id, Functor.map_id_apply] at h
    rw [h, Equiv.apply_symm_apply]
  let ι : (Φ.sheafPushforwardContinuous AddCommGrpCat.{w} J K).obj G ≅
      (SheafOfModules.toSheaf.{w} _).obj N :=
    (fullyFaithfulSheafToPresheaf J AddCommGrpCat.{w}).preimageIso
      (NatIso.ofComponents (fun Y => AddEquiv.toAddCommGrpIso
        ({ E Y.unop with map_add' := E_add Y.unop } : F.obj (op (Φ.obj Y.unop)) ≃+ _))
        (fun {Y Y'} f => by
          ext x
          exact hE f.unop x))
  exact ⟨Stacks.DenseSubsiteModules.extSheaf N G ι, ⟨forgetIso⟩,
    ⟨Stacks.DenseSubsiteModules.extIso N G ι⟩⟩

end HodgeAtoms.Stack
