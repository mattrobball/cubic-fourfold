module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.RingTheory.Coalgebra.Hom
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section CartesianConstructor


/-- Component on an open `V ⊆ y'.base` of the test-point transition isomorphism
`f.base^* (M.pullback y) ≅ M.pullback y'` derived from `M.carrier` and `M.pullbackIso`. -/
def stackFiniteLocallyFree_transApp {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) (V : y'.base.Opens) :
    ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj).val.obj (op V) ≅
      (M.pullback y').obj.val.obj (op V) := by
  let y'_V : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨V.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.ι))).toFunctor.obj y'.fiber⟩
  let j_V : y'_V ⟶ y' := ⟨V.ι, 𝟙 _⟩
  let α : Γ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj, V) →ₛₗ[(V.ι.appLE V ⊤ (by simp)).hom]
      Γ((Scheme.Modules.pullback (V.ι ≫ f.base)).obj (M.pullback y).obj, ⊤) :=
    { toFun := Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V.ι rfl V ⊤ (by simp)
      map_add' := fun s s' => by
        simp only [Scheme.Modules.bigSectionsRestrictLE_apply, map_add]
      map_smul' := fun r s => by
        simp only [Scheme.Modules.bigSectionsRestrictLE_apply, map_smulₛₗ,
          Scheme.Modules.Hom.app_smul] }
  have hα : Function.Bijective α :=
    Scheme.Modules.bijective_bigSectionsRestrictLE_ι (M.pullback y).obj f.base V rfl
  let φ : ((Scheme.Modules.pullback (V.ι ≫ f.base)).obj (M.pullback y).obj).val.obj (op ⊤) ≅
      ((Scheme.Modules.pullback V.ι).obj (M.pullback y').obj).val.obj (op ⊤) :=
    { hom := (M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f))) ≫
        (M.pullbackIso y').hom.app (op (Over.mk j_V))
      inv := (M.pullbackIso y').inv.app (op (Over.mk j_V)) ≫
        (M.pullbackIso y).hom.app (op (Over.mk (j_V ≫ f)))
      hom_inv_id := by
        apply ModuleCat.hom_ext
        ext x
        have h1 := congrArg
          (fun η => (η.app (op (Over.mk j_V))) ((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f))) x))
          (M.pullbackIso y').hom_inv_id
        have h2 := congrArg (fun η => (η.app (op (Over.mk (j_V ≫ f)))) x)
          (M.pullbackIso y).inv_hom_id
        exact (congrArg (fun z => (M.pullbackIso y).hom.app (op (Over.mk (j_V ≫ f))) z) h1).trans h2
      inv_hom_id := by
        apply ModuleCat.hom_ext
        ext x
        have h1 := congrArg
          (fun η => (η.app (op (Over.mk (j_V ≫ f)))) ((M.pullbackIso y').inv.app (op (Over.mk j_V)) x))
          (M.pullbackIso y).hom_inv_id
        have h2 := congrArg (fun η => (η.app (op (Over.mk j_V))) x)
          (M.pullbackIso y').inv_hom_id
        exact (congrArg (fun z => (M.pullbackIso y').hom.app (op (Over.mk j_V)) z) h1).trans h2 }
  let eφ : Γ((Scheme.Modules.pullback (V.ι ≫ f.base)).obj (M.pullback y).obj, ⊤) ≃ₗ[Γ(V.toScheme, ⊤)]
      Γ((Scheme.Modules.pullback V.ι).obj (M.pullback y').obj, ⊤) :=
    { toFun := φ.hom.hom
      invFun := φ.inv.hom
      map_add' := φ.hom.hom.map_add
      map_smul' := φ.hom.hom.map_smul
      left_inv := fun x => congrArg (fun k => k.hom x) φ.hom_inv_id
      right_inv := fun x => congrArg (fun k => k.hom x) φ.inv_hom_id }
  let β := V.ι.pullbackSectionsLE (M.pullback y').obj V ⊤ (by simp)
  have hβ : Function.Bijective β :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y').obj V ⊤ rfl
  let eβ := Equiv.ofBijective β hβ
  have hβe : ∀ x, β (eβ.symm x) = x := fun x => eβ.apply_symm_apply x
  let lin : Γ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj, V) →ₗ[Γ(y'.base, V)]
      Γ((M.pullback y').obj, V) :=
    { toFun := fun s => eβ.symm (eφ (α s))
      map_add' := fun s s' => hβ.1 <|
        (hβe _).trans <|
          (congrArg eφ (map_add α s s')).trans <|
            (map_add eφ (α s) (α s')).trans <|
              (congrArg₂ (· + ·) (hβe _).symm (hβe _).symm).trans
                (map_add β _ _).symm
      map_smul' := fun r s => hβ.1 <|
        (hβe _).trans <|
          (congrArg eφ (map_smulₛₗ α r s)).trans <|
            (map_smul eφ _ (α s)).trans <|
              (congrArg (_ • ·) (hβe _).symm).trans
                (map_smulₛₗ β r _).symm }
  have hlin : Function.Bijective lin :=
    eβ.symm.bijective.comp (eφ.bijective.comp hα)
  exact (LinearEquiv.ofBijective lin hlin).toModuleIso

end CartesianConstructor

end HodgeAtoms.Stack
