module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Pullback of scheme functions to the open-object diagram, followed by the structure-sheaf
map, commutes with restrictions. -/
@[blueprint "def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.ring_naturality"]
theorem openRestriction_ringNaturality (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y)
    (hV : ∀ W, (G.obj W).V = AlgSpace.ofScheme.obj ((U.restrictFunctor ⋙ Over.forget U).obj W))
    (hm : ∀ {W V} (i : W ⟶ V), HEq (EtaleSiteHom.φ (G.map i))
      (AlgSpace.ofScheme.map ((U.restrictFunctor ⋙ Over.forget U).map i)))
    (γ : ∀ W : U.Opens, Γ(U, W) →+* globalFunctions (G.obj W).V.obj)
    (hγ : ∀ W a (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ (U.restrictFunctor ⋙ Over.forget U).obj W),
      (γ W a).1 (Functor.elementsMk (G.obj W).V.obj B
          (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) (hV W)).symm x)) =
        Scheme.Γ.map x.op ((U.restrictFunctorΓ.inv.app (op W)) a))
    {W V : U.Opens} (i : W ⟶ V) (a : Γ(U, V)) :
    (structureSheaf Y).obj.map (G.map i).op
      ((toSheafify (etaleTopology Y) (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app
        (op (G.obj V)) (γ V a)) =
      (toSheafify (etaleTopology Y) (structurePresheaf Y ⋙ forget₂ CommRingCat RingCat)).app
        (op (G.obj W)) (γ W (U.presheaf.map i.op a)) := by
  let C₀ := U.restrictFunctor ⋙ Over.forget U
  have hres : (Scheme.Γ.map (C₀.map i).op) ((U.restrictFunctorΓ.inv.app (op V)) a) =
      (U.restrictFunctorΓ.inv.app (op W)) (U.presheaf.map i.op a) := by
    have h := congrArg (fun f => f a) (U.restrictFunctorΓ.inv.naturality i.op)
    simp only [CommRingCat.comp_apply] at h
    exact h.symm
  have aux : ∀ (AW AV : AlgSpace.{u}) (hW : AW = AlgSpace.ofScheme.obj (C₀.obj W))
      (hV' : AV = AlgSpace.ofScheme.obj (C₀.obj V)) (φ : AW ⟶ AV)
      (_ : HEq φ (AlgSpace.ofScheme.map (C₀.map i)))
      (sW : globalFunctions AW.obj) (sV : globalFunctions AV.obj)
      (_ : ∀ (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ C₀.obj W),
        sW.1 (Functor.elementsMk AW.obj B
            (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) hW).symm x)) =
          Scheme.Γ.map x.op ((U.restrictFunctorΓ.inv.app (op W)) (U.presheaf.map i.op a)))
      (_ : ∀ (B : Scheme.{u}ᵒᵖ) (x : B.unop ⟶ C₀.obj V),
        sV.1 (Functor.elementsMk AV.obj B
            (cast (congrArg (fun P : AlgSpace.{u} => P.obj.obj B) hV').symm x)) =
          Scheme.Γ.map x.op ((U.restrictFunctorΓ.inv.app (op V)) a)),
      globalFunctionsMap φ.hom sV = sW := by
    intro AW AV hW hV' φ hφ sW sV hsW hsV
    subst hW hV'
    have hφ' := eq_of_heq hφ
    subst hφ'
    apply Subtype.ext
    funext j
    let x : j.1.unop ⟶ C₀.obj W := j.2
    have h1 : sV.1 (Functor.elementsMk _ j.1 (x ≫ C₀.map i)) =
        Scheme.Γ.map (x ≫ C₀.map i).op ((U.restrictFunctorΓ.inv.app (op V)) a) :=
      hsV j.1 (x ≫ C₀.map i)
    have h2 : sW.1 (Functor.elementsMk _ j.1 x) =
        Scheme.Γ.map x.op ((U.restrictFunctorΓ.inv.app (op W)) (U.presheaf.map i.op a)) :=
      hsW j.1 x
    rw [globalFunctionsMap_apply_val]
    change sV.1 (Functor.elementsMk _ j.1 (x ≫ C₀.map i)) =
      sW.1 (Functor.elementsMk _ j.1 x)
    rw [h1, h2, ← hres, op_comp, Functor.map_comp, CommRingCat.comp_apply]
  have hγi : globalFunctionsMap (EtaleSiteHom.φ (G.map i)).hom (γ V a) =
      γ W (U.presheaf.map i.op a) :=
    aux _ _ (hV W) (hV V) _ (hm i) _ _ (hγ W _) (hγ V a)
  let P := structurePresheaf Y ⋙ forget₂ CommRingCat RingCat
  let η := toSheafify (etaleTopology Y) P
  have hη := η.naturality (G.map i).op
  have hη' := congrArg (fun f => f (γ V a)) hη
  rw [← hγi]
  change ((sheafify (etaleTopology Y) P).map (G.map i).op)
      ((η.app (op (G.obj V))) (γ V a)) =
    (η.app (op (G.obj W))) ((P.map (G.map i).op) (γ V a))
  exact hη'.symm


end HodgeAtoms.Stack
