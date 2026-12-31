module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-! # The associated étale sheaf of modules on an affine scheme -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

/-- For a scheme `U` with an isomorphism `eU : U ≅ Spec R`, the associated étale sheaf of
modules functor `J ↦ J~` from `R`-modules to sheaves of modules over the structure sheaf of the
small étale site `(h_U)_et` of the stack of `U`: pull back the constant presheaf of modules
associated with `J` along the canonical ring homomorphism from `R` to the structure sheaf, and
sheafify. -/
@[blueprint "def.stack_layer.users.concepts.etale_associated_module_functor"]
noncomputable def etaleAssociatedModuleFunctor [UnivLE.{v, u + 1}]
    (R : CommRingCat.{u}) (U : Scheme.{u}) (eU : U ≅ Spec R) :
    ModuleCat.{v} R ⥤
      SheafOfModules.{u + 1} (structureSheaf (schemeStack U).toSchPseudofunctor) :=
  let X := (schemeStack U).toSchPseudofunctor
  let C := AlgebraicSpaceEtaleObject X
  let R_comm := structurePresheaf X
  let R₀ := R_comm ⋙ forget₂ CommRingCat RingCat
  let ψ : ∀ (T : Scheme.{u}ᵒᵖ) (f : (yoneda.obj U).obj T),
      R →+* Scheme.Γ.obj T :=
    fun _ f => (Scheme.Γ.map (f ≫ eU.hom).op).hom.comp (Scheme.ΓSpecIso R).inv.hom
  let uRingHom : R →+* globalFunctions (yoneda.obj U) :=
    { toFun := fun r =>
        ⟨fun j => ψ j.obj j.val r,
         fun {j j'} g => by
          change Scheme.Γ.map g.hom (ψ j.obj j.val r) = ψ j'.obj j'.val r
          rw [← g.map_val]
          let s₀ : Scheme.Γ.obj (op (Spec R)) := (Scheme.ΓSpecIso R).inv r
          change
            Scheme.Γ.map g.hom (Scheme.Γ.map (j.val ≫ eU.hom).op s₀) =
              Scheme.Γ.map ((g.hom.unop ≫ j.val) ≫ eU.hom).op s₀
          rw [← CommRingCat.comp_apply, ← Functor.map_comp]
          rfl⟩
      map_one' := Subtype.ext (funext fun j => map_one (ψ j.obj j.val))
      map_mul' := fun a b => Subtype.ext (funext fun j => map_mul (ψ j.obj j.val) a b)
      map_zero' := Subtype.ext (funext fun j => map_zero (ψ j.obj j.val))
      map_add' := fun a b => Subtype.ext (funext fun j => map_add (ψ j.obj j.val) a b) }
  let φV : ∀ (V : C), V.V.obj ⟶ yoneda.obj U := fun V => homOfStrongTrans V.v
  let ρ : ∀ (V : Cᵒᵖ), R →+* (R_comm.obj V) := fun V =>
    (globalFunctionsMap (φV V.unop)).comp uRingHom
  have hρ : ∀ {V W : Cᵒᵖ} (f : V ⟶ W) (r : R), (R₀.map f).hom (ρ V r) = ρ W r := by
    intro V W f r
    apply Subtype.ext
    funext j
    obtain @⟨T, x⟩ := j
    have hα :
        (φV W.unop).app T x = (φV V.unop).app T ((EtaleSiteHom.φ f.unop).hom.app T x) :=
      hom_eq (yoneda.obj U) (EtaleSiteHom.α f.unop T x).hom
    erw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val, globalFunctionsMap_apply_val]
    change ψ T ((φV V.unop).app T ((EtaleSiteHom.φ f.unop).hom.app T x)) r =
      ψ T ((φV W.unop).app T x) r
    rw [hα]
  let S_ring : Cᵒᵖ ⥤ RingCat.{u + 1} := (Functor.const Cᵒᵖ).obj (RingCat.of (ULift.{u + 1} R))
  let resize : ModuleCat.{v} R ⥤ ModuleCat.{u + 1} R :=
    { obj := fun J => ModuleCat.of R (Shrink.{u + 1} J)
      map := fun {J K} f => ModuleCat.ofHom
        ((Shrink.linearEquiv R K).symm.toLinearMap.comp
          (f.hom.comp (Shrink.linearEquiv R J).toLinearMap))
      map_id := fun J => by ext x; simp
      map_comp := fun f g => by ext x; simp }
  let liftMod : ModuleCat.{v} R ⥤ ModuleCat.{u + 1} (RingCat.of (ULift.{u + 1} R)) :=
    resize ⋙ ModuleCat.extendScalars
      (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{u + 1} R)
  let cS : Cocone S_ring := Cocone.mk (RingCat.of (ULift.{u + 1} R)) (𝟙 S_ring)
  let constMod := liftMod ⋙ PresheafOfModules.constFunctor cS
  let α : S_ring ⟶ (𝟭 C).op ⋙ (structureSheaf X).obj :=
    { app := fun V => RingCat.ofHom ((ρ V).comp ULift.ringEquiv.toRingHom)
      naturality := fun V W f => by
        ext ⟨r⟩
        exact (hρ f r).symm } ≫
      toSheafify (etaleTopology X) R₀
  constMod ⋙
    PresheafOfModules.pullback.{u + 1} (F := 𝟭 C) α ⋙
    PresheafOfModules.sheafification.{u + 1} (R := structureSheaf X)
      (𝟙 (structureSheaf X).obj)

end HodgeAtoms.Stack
