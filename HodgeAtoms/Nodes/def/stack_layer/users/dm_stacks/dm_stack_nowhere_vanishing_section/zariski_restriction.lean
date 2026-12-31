module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.continuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.ring_naturality
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Scalar restriction of presheaves of modules along a family of ring homomorphisms
`φ_W : S(W) →+* R(W)` compatible with restriction, for ring presheaves `R` and `S` on any
category with values in possibly different universes of rings. Both ring presheaves are
lifted into the common universe `max w₁ w₂` by `ULift`, the restriction is performed there
by Mathlib's `PresheafOfModules.restrictScalars` at the induced morphism of ring presheaves,
and the result is restricted back along the canonical equivalences `ULift.ringEquiv`. No
Mathlib functor handles the cross-universe case directly, so the two lifts are the only
manual parts. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_module_restriction"]
def zariskiPresheafModuleRestriction.{v, w₁, w₂, m, c} {D : Type c} [Category.{v} D]
    (R : Dᵒᵖ ⥤ RingCat.{w₁}) (S : Dᵒᵖ ⥤ RingCat.{w₂})
    (φ : ∀ W, S.obj W →+* R.obj W)
    (hφ : ∀ {W V} (i : W ⟶ V) (r : S.obj W), R.map i (φ W r) = φ V (S.map i r)) :
    PresheafOfModules.{m} R ⥤ PresheafOfModules.{m} S := by
  exact
    (fun (R' S' : Dᵒᵖ ⥤ RingCat.{max w₁ w₂})
      (α : S' ⟶ R')
      (ψR : ∀ W, R'.obj W →+* R.obj W)
      (hψR : ∀ {W V} (i : W ⟶ V) (r : R'.obj W), R.map i (ψR W r) = ψR V (R'.map i r))
      (ψS : ∀ W, S.obj W →+* S'.obj W)
      (hψS : ∀ {W V} (i : W ⟶ V) (r : S.obj W), S'.map i (ψS W r) = ψS V (S.map i r)) =>
      ((show PresheafOfModules.{m} R ⥤ PresheafOfModules.{m} R' from
        { obj := fun M =>
            { obj := fun W => (ModuleCat.restrictScalars (ψR W)).obj (M.obj W)
              map := fun {W V} i => ModuleCat.ofHom
                (X := (ModuleCat.restrictScalars (ψR W)).obj (M.obj W))
                (Y := (ModuleCat.restrictScalars (R'.map i).hom).obj
                  ((ModuleCat.restrictScalars (ψR V)).obj (M.obj V)))
                { toFun := M.map i
                  map_add' := map_add _
                  map_smul' := fun r m => (M.map_smul i (ψR W r) m).trans
                    (congrArg (fun a : R.obj V => a • M.map i m) (hψR i r)) }
              map_id := by intro W; ext m; exact congr($(M.map_id W) m)
              map_comp := by intro W V Z i j; ext m; exact M.map_comp_apply i j m }
          map := fun f =>
            { app W := (ModuleCat.restrictScalars (ψR W)).map (f.app W)
              naturality := by intro W V i; ext m; exact congr($(f.naturality i) m) }
          map_id := by intro M; ext W m; rfl
          map_comp := by intro M N L f g; ext W m; rfl }) ⋙
      PresheafOfModules.restrictScalars α ⋙
      (show PresheafOfModules.{m} S' ⥤ PresheafOfModules.{m} S from
        { obj := fun M =>
            { obj := fun W => (ModuleCat.restrictScalars (ψS W)).obj (M.obj W)
              map := fun {W V} i => ModuleCat.ofHom
                (X := (ModuleCat.restrictScalars (ψS W)).obj (M.obj W))
                (Y := (ModuleCat.restrictScalars (S.map i).hom).obj
                  ((ModuleCat.restrictScalars (ψS V)).obj (M.obj V)))
                { toFun := M.map i
                  map_add' := map_add _
                  map_smul' := fun r m => (M.map_smul i (ψS W r) m).trans
                    (congrArg (fun a : S'.obj V => a • M.map i m) (hψS i r)) }
              map_id := by intro W; ext m; exact congr($(M.map_id W) m)
              map_comp := by intro W V Z i j; ext m; exact M.map_comp_apply i j m }
          map := fun f =>
            { app W := (ModuleCat.restrictScalars (ψS W)).map (f.app W)
              naturality := by intro W V i; ext m; exact congr($(f.naturality i) m) }
          map_id := by intro M; ext W m; rfl
          map_comp := by intro M N L f g; ext W m; rfl })))
    { obj := fun W => RingCat.of (ULift.{max w₁ w₂} (R.obj W))
      map := fun i => RingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
        ((R.map i).hom.comp ULift.ringEquiv.toRingHom))
      map_id := by intro W; ext ⟨r⟩; simp
      map_comp := by intro W V Z i j; ext ⟨r⟩; simp }
    { obj := fun W => RingCat.of (ULift.{max w₁ w₂} (S.obj W))
      map := fun i => RingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
        ((S.map i).hom.comp ULift.ringEquiv.toRingHom))
      map_id := by intro W; ext ⟨r⟩; simp
      map_comp := by intro W V Z i j; ext ⟨r⟩; simp }
    { app := fun W => RingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp
        ((φ W).comp ULift.ringEquiv.toRingHom))
      naturality := by intro W V i; ext ⟨r⟩; exact (hφ i r).symm }
    (fun _ => ULift.ringEquiv.toRingHom) (fun _ _ => rfl)
    (fun _ => ULift.ringEquiv.symm.toRingHom) (fun _ _ => rfl)

/-- The scalar restriction above leaves the underlying abelian presheaf unchanged. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_module_restriction_presheaf"]
theorem zariskiPresheafModuleRestriction_presheaf.{v, w₁, w₂, m, c} {D : Type c}
    [Category.{v} D] (R : Dᵒᵖ ⥤ RingCat.{w₁}) (S : Dᵒᵖ ⥤ RingCat.{w₂})
    (φ : ∀ W, S.obj W →+* R.obj W)
    (hφ : ∀ {W V} (i : W ⟶ V) (r : S.obj W), R.map i (φ W r) = φ V (S.map i r))
    (M : PresheafOfModules.{m} R) :
    ((zariskiPresheafModuleRestriction R S φ hφ).obj M).presheaf = M.presheaf := by
  fapply CategoryTheory.Functor.ext
  · intro W; rfl
  · intro W V i; rfl

/-- The Zariski restriction `F ↦ F_U` of `O_Y`-modules on the small étale site of `Y` to
`O_U`-modules, for a representable étale morphism `u : h_U ⟶ Y` from a scheme `U`: the
presheaf pushforward along `W ↦ (W, h_W ⟶ h_U ⟶ Y)` (Mathlib's `PresheafOfModules.pushforward₀`)
followed by scalar restriction along `Γ(U, W) → Γ(h_W, O) → O_Y(W)` (pullback of functions
followed by the structure map to the sheafification), lifted to sheaves via the comparison
with the continuous-site pushforward. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction"]
def zariskiRestriction (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (u : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).StrongTrans Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u) :
    SheafOfModules.{u + 1} (structureSheaf Y) ⥤ SheafOfModules.{u + 1} U.ringCatSheaf := by
  let C₀ : U.Opens ⥤ Scheme.{u} := U.restrictFunctor ⋙ Over.forget U
  let G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y := zariskiRestrictionSiteFunctor Y U u hu
  have hG : G.IsContinuous (Opens.grothendieckTopology U) (etaleTopology Y) :=
    openRestriction_isContinuous Y U G
      (NatIso.ofComponents (fun W => Iso.refl _) (by intro W V i; rfl))
  letI := hG
  let γ : ∀ W : U.Opens, U.ringCatSheaf.obj.obj (op W) →+* globalFunctions (yoneda.obj (C₀.obj W)) :=
    fun W => (representedGlobalSectionsEvaluation (C₀.obj W)).symm.toRingHom.comp
      (U.restrictFunctorΓ.inv.app (op W)).hom
  let η : structurePresheaf Y ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1} ⟶
      (structureSheaf Y).obj :=
    toSheafify (etaleTopology Y) (structurePresheaf Y ⋙ forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
  let φ : ∀ W : U.Opens, U.ringCatSheaf.obj.obj (op W) →+*
      (G.op ⋙ (structureSheaf Y).obj).obj (op W) := fun W =>
    ((η.app (op (G.obj W))).hom).comp (γ W)
  have hφ : ∀ {W V : U.Opens} (i : W ⟶ V) (a : U.ringCatSheaf.obj.obj (op V)),
      (G.op ⋙ (structureSheaf Y).obj).map i.op (φ V a) =
        φ W (U.ringCatSheaf.obj.map i.op a) :=
    fun i a => openRestriction_ringNaturality Y U G (fun _ => rfl)
      (fun _ => HEq.rfl) γ (fun _ _ _ _ => rfl) i a
  let Q := PresheafOfModules.pushforward₀ G (structureSheaf Y).obj ⋙
    zariskiPresheafModuleRestriction
      (G.op ⋙ (structureSheaf Y).obj) U.ringCatSheaf.obj
      (fun W => φ W.unop) (fun i r => hφ i.unop r)
  exact (fun (Q : PresheafOfModules.{u + 1} (structureSheaf Y).obj ⥤
      PresheafOfModules.{u + 1} U.ringCatSheaf.obj)
      (hQ : ∀ M : SheafOfModules.{u + 1} (structureSheaf Y),
        Presheaf.IsSheaf (Opens.grothendieckTopology U) (Q.obj M.val).presheaf) =>
    { obj := fun M => { val := Q.obj M.val, isSheaf := hQ M }
      map := fun f => { val := Q.map f.val }
      map_id := fun M => SheafOfModules.hom_ext (Q.map_id M.val)
      map_comp := fun f g => SheafOfModules.hom_ext (Q.map_comp f.val g.val) }) Q (fun M =>
    (Presheaf.isSheaf_of_iso_iff
      (eqToIso (zariskiPresheafModuleRestriction_presheaf (G.op ⋙ (structureSheaf Y).obj)
        U.ringCatSheaf.obj (fun W => φ W.unop) (fun i r => hφ i.unop r)
        ((PresheafOfModules.pushforward₀ G (structureSheaf Y).obj).obj M.val)) ≪≫
        (PresheafOfModules.pushforward₀CompToPresheaf G (structureSheaf Y).obj).app M.val)).2
      (G.op_comp_isSheaf_of_isSheaf (Opens.grothendieckTopology U)
        (etaleTopology Y) M.val.presheaf M.isSheaf))


end HodgeAtoms.Stack
