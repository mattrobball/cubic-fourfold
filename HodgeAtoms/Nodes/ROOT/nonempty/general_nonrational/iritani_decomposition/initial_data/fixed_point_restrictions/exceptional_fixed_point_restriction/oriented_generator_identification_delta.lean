module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.descended_objcomp_identification
public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
import StacksFrontier.LinearAlgebra.ExteriorPower.SemilinearDerivedLongExact

public section

namespace HodgeAtoms

open CategoryTheory Limits

universe w v v' u u'

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
  {F : C ⥤ D} [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [F.PreservesHomology] {R : C}

/-- The descended ObjComp homology identification in degree `1 + 1` intertwines the
connecting morphism of a topological pair with the inverse of the singular homology
ObjComp identification in degree `1` on its subspace. -/
@[blueprint "oriented_generator_identification_delta"]
theorem descendedObjCompHomologyMap_singularHomologyDelta_one
    (P : TopPair.{w}) :
    descendedObjCompHomologyMap (F := F) (R := R) P (1 + 1) ≫
        F.map (P.singularHomologyδ R (1 + 1) 1) =
      P.singularHomologyδ (F.obj R) (1 + 1) 1 ≫
        (CategoryTheory.Functor.singularHomologyFunctorObjCompIso F R 1).inv.app
          P.snd := by
  let Q := TopPair.toSSetPair.obj P
  let S := Q.chainComplexShortComplex R
  let T := Q.chainComplexShortComplex (F.obj R)
  let G := F.mapHomologicalComplex (ComplexShape.down ℕ)
  let a := (SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q.left
  let b := (SSet.chainComplexFunctorObjCompMapIso F R).inv.app Q.right
  have h₁ : a ≫ (S.map G).f = T.f ≫ b := by
    exact ((SSet.chainComplexFunctorObjCompMapIso F R).inv.naturality Q.hom).symm
  have h₂ : b ≫ (S.map G).g = T.g ≫ descendedObjCompInvChainMap (F := F) (R := R) P := by
    exact (descendedObjCompInvChainMap_spec (F := F) (R := R) P).symm
  let φ : T ⟶ S.map G := ShortComplex.homMk a b
    (descendedObjCompInvChainMap (F := F) (R := R) P) h₁ h₂
  have hS : S.ShortExact := Q.shortExact_chainComplexShortComplex R
  have hT : T.ShortExact := Q.shortExact_chainComplexShortComplex (F.obj R)
  have hSG : (S.map G).ShortExact :=
    Stacks.CategoryTheory.ShortComplex.ShortExact.map_mapHomologicalComplex F hS
  have hn := HomologicalComplex.HomologySequence.δ_naturality φ hT hSG (1 + 1) 1 (by simp)
  have hf := Stacks.CategoryTheory.ShortComplex.ShortExact.δ_comp_mapHomologyIso_hom F hS hSG (1 + 1) 1 (by simp)
  rw [descendedObjCompHomologyMap_def,
    CategoryTheory.Functor.singularHomologyFunctorObjCompIso_inv_app,
    CategoryTheory.Functor.singularChainComplexFunctorObjCompMapIso_inv_app]
  rw [CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso_hom_app]
  simp only [Category.assoc]
  change HomologicalComplex.homologyMap φ.τ₃ (1 + 1) ≫
      (Stacks.HomologicalComplex.mapHomologyIso S.X₃ F (1 + 1)).hom ≫
        F.map (hS.δ (1 + 1) 1 (by simp)) =
    hT.δ (1 + 1) 1 (by simp) ≫ HomologicalComplex.homologyMap φ.τ₁ 1 ≫
      (Stacks.HomologicalComplex.mapHomologyIso S.X₁ F 1).hom
  rw [← hf, ← Category.assoc, ← hn]
  simp only [Category.assoc]

end HodgeAtoms
