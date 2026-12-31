module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

open Stack

set_option backward.isDefEq.respectTransparency false

/-- Pullback of the universal monomial to the product of the torus and a stack,
characterized by its value on each scheme point of each étale chart. -/
@[blueprint "split_torus_monomial_sections"]
theorem splitTorusMonomialSection_exists {S : Scheme.{u}} (Y : StackOver S) {r : ℕ}
    (χ : Fin r → ℤ) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let F := structurePresheaf P.toSchPseudofunctor ⋙ forget CommRingCat
    ∃ s : F.sections, ∀ (U : AlgebraicSpaceEtaleObject P.toSchPseudofunctor @Etale)
      (j : U.V.obj.Elements),
      let pt := (U.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
      let t : j.1.unop ⟶ T.X.left := pt.fst.down.as
      (show globalFunctions U.V.obj from s.val (op U)).val j = (Scheme.Γ.map t.op) (splitTorusMonomial S χ) := by
  intro T P F
  refine ⟨⟨fun U => ⟨fun j => (Scheme.Γ.map
      ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))).fst.down.as.op)
      (splitTorusMonomial S χ), ?_⟩, ?_⟩, ?_⟩
  · intro j j' f
    have key : (((unop U).v.app ⟨j'.1⟩).toFunctor.obj (ULift.up (Discrete.mk j'.2))).fst.down.as
        = f.1.unop ≫
          (((unop U).v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))).fst.down.as := by
      rw [← f.2, ← groupSchemeActionProduct_map_fst]
      exact groupSchemeActionProduct_fst_eq_of_hom ((Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.naturality (unop U).v f.1.toLoc)).app
          (ULift.up (Discrete.mk j.2))).hom
    change (Scheme.Γ.map f.1) _ = _
    dsimp only
    rw [key, op_comp, Functor.map_comp]
    rfl
  · intro U U' g
    apply Subtype.ext
    funext j
    have key := groupSchemeActionProduct_fst_eq_of_hom (EtaleSiteHom.α g.unop j.1 j.2).hom
    change (((structurePresheaf P.toSchPseudofunctor).map g).hom _).1 j = _
    rw [structurePresheaf_map_hom]
    refine (globalFunctionsMap_apply_val _ _ _).trans ?_
    dsimp only [NatTrans.mapElements]
    rw [← key]
  · intro U j
    rfl

/-- Multiplication by a torus monomial on the structure module of the product. -/
@[blueprint "split_torus_monomial_multiplication"]
def splitTorusMonomialMultiplication {S : Scheme.{u}} (Y : StackOver S) {r : ℕ}
    (χ : Fin r → ℤ) :
    let P := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X
    let F := ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)
    SheafOfModules.unit F ⟶ SheafOfModules.unit F := by
  intro P F
  let R := structurePresheaf P.toSchPseudofunctor
  let J := etaleTopology P.toSchPseudofunctor
  let b := (splitTorusMonomialSection_exists Y χ).choose
  let e := toSheafify J R
  exact (SheafOfModules.unit F).unitHomEquiv.symm
    (PresheafOfModules.sectionsMk
      (fun U => e.app U (b.val U))
      (fun {_ _} f => by
        change (F.obj.map f) (e.app _ (b.val _)) = e.app _ (b.val _)
        rw [← b.property f]
        exact (ConcreteCategory.congr_hom (e.naturality f) (b.val _)).symm))

end HodgeAtoms
