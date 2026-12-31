module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.CategoryTheory.Sites.Whiskering

/-!
# The module on another site with the same sections in a larger universe

Let `G : D ⥤ C` be a continuous functor of sites and let `θ` be a natural family of ring maps from
the sections of a sheaf of rings `T` on `D` over `Z` to the sections of a sheaf of rings `R` on `C`
over `G Z`. A sheaf of `R`-modules `N` gives a sheaf of `T`-modules with sections `N (G Z)` over
`Z`, lifted to a larger universe.
-/

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w r r' v v' u u' t

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} {T : Sheaf K RingCat.{r'}}
  (G : D ⥤ C) [G.IsContinuous K J]
  (θ : ∀ Z : D, T.obj.obj (op Z) →+* R.obj.obj (op (G.obj Z)))
  (hθ : ∀ {Z Z' : D} (g : Z' ⟶ Z) (a : T.obj.obj (op Z)),
    θ Z' (T.obj.map g.op a) = R.obj.map (G.map g).op (θ Z a))

/-- The scalars of `T` act on the lifted sections of `N` over `G Z` through the ring map `θ`. -/
@[instance_reducible]
private def liftModuleAction (G : D ⥤ C)
    (θ : ∀ Z : D, T.obj.obj (op Z) →+* R.obj.obj (op (G.obj Z))) (N : SheafOfModules.{w} R) (Z : Dᵒᵖ) :
    Module (T.obj.obj Z)
      ((G.op ⋙ N.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{t, w}).obj Z) :=
  letI : Module (T.obj.obj Z) (N.val.obj (op (G.obj Z.unop))) :=
    Module.compHom _ (θ Z.unop)
  (inferInstance : Module (T.obj.obj Z) (ULift.{t} (N.val.obj (op (G.obj Z.unop)))))

/-- The sheaf of `T`-modules on `D` with the lifted sections of `N` over `G Z` as sections
over `Z`. -/
def liftModule (N : SheafOfModules.{w} R) : SheafOfModules.{max w t} T where
  val :=
    letI := liftModuleAction.{w, r, r', v, v', u, u', t} G θ N
    PresheafOfModules.ofPresheaf (R := T.obj)
      (G.op ⋙ N.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{t, w}) (fun {Z Z'} g a m => by
        refine ULift.ext ?_
        refine (PresheafOfModules.map_smul N.val (G.map g.unop).op (θ Z.unop a) m.down).trans ?_
        exact congrArg (· • N.val.map (G.map g.unop).op m.down) (hθ g.unop a).symm)
  isSheaf := by
    have h : Presheaf.IsSheaf K (G.op ⋙ N.val.presheaf) :=
      G.op_comp_isSheaf K J ⟨N.val.presheaf, N.isSheaf⟩
    exact Presheaf.isSheaf_comp_of_isSheaf K _ AddCommGrpCat.uliftFunctor.{t, w} h

/-- The sections of the lifted module over `Z` are the sections of `N` over `G Z`. -/
def liftModuleSection (N : SheafOfModules.{w} R) (Z : D) :
    N.val.obj (op (G.obj Z)) ≃+ (liftModule.{w, r, r', v, v', u, u', t} G θ hθ N).val.obj (op Z) :=
  AddEquiv.ulift.symm

theorem liftModuleSection_smul (N : SheafOfModules.{w} R) (Z : D) (a : T.obj.obj (op Z))
    (m : N.val.obj (op (G.obj Z))) :
    liftModuleSection.{w, r, r', v, v', u, u', t} G θ hθ N Z (θ Z a • m) =
      a • liftModuleSection G θ hθ N Z m := by rfl

theorem liftModuleSection_map (N : SheafOfModules.{w} R) {Z Z' : D} (g : Z' ⟶ Z)
    (m : N.val.obj (op (G.obj Z))) :
    (liftModule.{w, r, r', v, v', u, u', t} G θ hθ N).val.map g.op
        (liftModuleSection G θ hθ N Z m) =
      liftModuleSection G θ hθ N Z' (N.val.map (G.map g).op m) := by rfl

/-- The lifted module is functorial in the module. -/
def liftModuleMap {N N' : SheafOfModules.{w} R} (f : N ⟶ N') :
    liftModule.{w, r, r', v, v', u, u', t} G θ hθ N ⟶ liftModule G θ hθ N' where
  val :=
    { app := fun Z => ModuleCat.ofHom
        (X := (liftModule.{w, r, r', v, v', u, u', t} G θ hθ N).val.obj Z)
        (Y := (liftModule.{w, r, r', v, v', u, u', t} G θ hθ N').val.obj Z)
        { toFun := fun m => ULift.up (f.val.app (op (G.obj Z.unop)) (ULift.down m))
          map_add' := fun m m' => ULift.ext (map_add (f.val.app _).hom _ _)
          map_smul' := fun a m => ULift.ext (map_smul (f.val.app _).hom _ _) }
      naturality := fun {Z Z'} g => by
        refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
        exact ULift.ext (PresheafOfModules.naturality_apply f.val (G.map g.unop).op m.down) }

theorem liftModuleMap_section {N N' : SheafOfModules.{w} R} (f : N ⟶ N') (Z : D)
    (m : N.val.obj (op (G.obj Z))) :
    (liftModuleMap.{w, r, r', v, v', u, u', t} G θ hθ f).val.app (op Z)
        (liftModuleSection G θ hθ N Z m) =
      liftModuleSection G θ hθ N' Z (f.val.app (op (G.obj Z)) m) := by rfl

end HodgeAtoms.Stack
