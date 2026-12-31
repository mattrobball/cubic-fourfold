module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
public import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf.Pushforward
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Limits.Final.Type
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-- The test-scheme object of `Y` associated to a scheme point of an étale algebraic-space
object `U` of `Y_et`. -/
def etaleElemToCoGroth (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) : Y.toSchPseudofunctor.CoGrothendieck :=
  ⟨j.1.unop, (U.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))⟩

/-- The morphism in the big site of `Y` associated to a morphism in `U.V.obj.Elements`. -/
def etaleElemHomToCoGroth (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {j j' : U.V.obj.Elements} (g : j ⟶ j') :
    etaleElemToCoGroth U j' ⟶ etaleElemToCoGroth U j :=
  let src : (ofAlgSpace U.V).toSchPseudofunctor.CoGrothendieck :=
    ⟨j'.1.unop, ULift.up.{u + 1, u} (Discrete.mk j'.2)⟩
  let tgt : (ofAlgSpace U.V).toSchPseudofunctor.CoGrothendieck :=
    ⟨j.1.unop, ULift.up.{u + 1, u} (Discrete.mk j.2)⟩
  let f : src ⟶ tgt := ⟨g.1.unop, homOfEq U.V.obj g.2.symm⟩
  (Pseudofunctor.CoGrothendieck.map U.v).map f

/-- Restricting a module sheaf `M` on the big fppf site along the identity of a scheme point is
the identity. -/
@[blueprint "HodgeAtoms.Stack.etaleModuleMap_id"]
theorem etaleModuleMap_id (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements) :
    M.val.map (etaleElemHomToCoGroth U (𝟙 j)).op =
      𝟙 (M.val.obj (op (etaleElemToCoGroth U j))) := by
  have hinner : ∀ (src : (ofAlgSpace U.V).toSchPseudofunctor.CoGrothendieck)
      (a : src ⟶ src), a.base = 𝟙 (src.base) →
      (Pseudofunctor.CoGrothendieck.map U.v).map a =
        𝟙 ((Pseudofunctor.CoGrothendieck.map U.v).obj src) := by
    intro src a ha
    have h0 : a = 𝟙 src := by
      ext
      · exact ha
      · letI : Subsingleton (src.fiber ⟶
          ((ofAlgSpace U.V).toSchPseudofunctor.map a.base.op.toLoc).toFunctor.obj
            src.fiber) :=
          HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
            _ _ _
        exact Subsingleton.elim _ _
    rw [h0, CategoryTheory.Functor.map_id]
  have h : etaleElemHomToCoGroth U (𝟙 j) = 𝟙 (etaleElemToCoGroth U j) := by
    simp only [etaleElemHomToCoGroth]
    exact hinner _ _ (by simp)
  ext x
  show (M.val.map (etaleElemHomToCoGroth U (𝟙 j)).op).hom x = x
  rw [h]
  simp <;> rfl

@[blueprint "HodgeAtoms.Stack.etaleModuleMap_comp"]
theorem etaleModuleMap_comp (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {j j' j'' : U.V.obj.Elements} (g : j ⟶ j') (h : j' ⟶ j'') :
    ∀ x, (M.val.map (etaleElemHomToCoGroth U (g ≫ h)).op).hom x =
      (M.val.map (etaleElemHomToCoGroth U h).op).hom
        ((M.val.map (etaleElemHomToCoGroth U g).op).hom x) := by
  have hcomp : ∀ {a b c :
      (ofAlgSpace U.V).toSchPseudofunctor.CoGrothendieck}
      (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c), k.base = f.base ≫ g.base →
      (Pseudofunctor.CoGrothendieck.map U.v).map k =
        (Pseudofunctor.CoGrothendieck.map U.v).map f ≫
          (Pseudofunctor.CoGrothendieck.map U.v).map g := by
    intro a b c f g k hk
    have h0 : k = f ≫ g := by
      ext
      · simp [hk]
      · letI : Subsingleton (a.fiber ⟶
          ((ofAlgSpace U.V).toSchPseudofunctor.map k.base.op.toLoc).toFunctor.obj
            c.fiber) :=
          HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
            _ _ _
        exact Subsingleton.elim _ _
    rw [h0, CategoryTheory.Functor.map_comp]
  have h : etaleElemHomToCoGroth U (g ≫ h) =
      etaleElemHomToCoGroth U h ≫ etaleElemHomToCoGroth U g := by
    simp only [etaleElemHomToCoGroth]
    exact hcomp _ _ _ (by simp)
  intro x
  rw [h]
  simp [CategoryTheory.op_comp]
  exact ModuleCat.restrictScalarsComp'App_inv_apply _ _ _ _ _ _

/-- Evaluation of a global function on `U` at a scheme point `j`, landing in the structure
ring of the big flat site at `etaleElemToCoGroth U j`. -/
def etaleGlobalEval (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (j : U.V.obj.Elements) :
    globalFunctions U.V.obj →+*
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
        (op (etaleElemToCoGroth U j)) :=
  (Pi.evalRingHom _ j).comp (globalFunctions U.V.obj).subtype

/-- The functor on the category of elements of `U.V.obj` sending a scheme point `j` to the
module of `M` at the associated test-scheme object, with scalars restricted to the global
functions of `U` along `etaleGlobalEval U j` (`ModuleCat.restrictScalars`). -/
def etaleSectionsFunctor (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    U.V.obj.Elements ⥤ ModuleCat.{u} (globalFunctions U.V.obj) where
  obj j := (ModuleCat.restrictScalars (etaleGlobalEval U j)).obj
    (M.val.obj (op (etaleElemToCoGroth U j)))
  map {j j'} g := (ModuleCat.restrictScalars (etaleGlobalEval U j)).map
      (M.val.map (etaleElemHomToCoGroth U g).op) ≫
    (ModuleCat.restrictScalarsComp' (etaleGlobalEval U j)
      (RingCat.Hom.hom ((TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.map
          (etaleElemHomToCoGroth U g).op))
      (etaleGlobalEval U j') (RingHom.ext fun r => (r.2 g).symm)).inv.app _
  map_id j := by
    ext x
    exact congrArg (fun φ : M.val.obj (op (etaleElemToCoGroth U j)) ⟶
      M.val.obj (op (etaleElemToCoGroth U j)) => φ.hom x) (etaleModuleMap_id M U j)
  map_comp {j j' j''} g h := by
    ext x
    exact etaleModuleMap_comp M U g h x

end EtaleRestriction

end HodgeAtoms.Stack
