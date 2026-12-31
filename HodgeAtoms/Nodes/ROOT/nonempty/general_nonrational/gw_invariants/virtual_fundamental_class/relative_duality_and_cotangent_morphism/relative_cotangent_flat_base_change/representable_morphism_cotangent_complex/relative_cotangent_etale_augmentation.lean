module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_diagram_public.relativeCechAlgebraicSpaceModels

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

local notation "Map" => HodgeAtoms.Stack.ofPresheafHom

/-- Compose a chart of a Čech level with its augmentation to X. -/
def relativeCechEtaleObjectAugmentation {P : MorphismProperty AlgSpace.{u}}
    (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)) P) :
    (ofAlgSpace U.obj.left).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
  Map U.obj.hom.hom ≫ relativeCechSourceAugmentation hS f hf a U.obj.right

set_option maxHeartbeats 500000 in
/-- The square of a morphism in the total chart site induces the comparison between
the two composites to X. -/
@[blueprint "relative_cotangent_etale_augmentation", no_expose]
def relativeCechEtaleAugmentationNaturality {P : MorphismProperty AlgSpace.{u}}
    {U V : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)) P} (r : U ⟶ V) :
    relativeCechEtaleObjectAugmentation hS f hf a U ≅
      Map r.hom.left.hom ≫ relativeCechEtaleObjectAugmentation hS f hf a V := by
  let e := relativeCechSourceAugmentationNaturality hS f hf a r.hom.right
  let p := U.obj.hom.hom
  let q := V.obj.hom.hom
  let g := r.hom.left.hom
  let k := (((strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))).map r.hom.right).hom
  let v := relativeCechSourceAugmentation hS f hf a V.obj.right
  have hw : p ≫ k = g ≫ q := (congrArg InducedCategory.Hom.hom r.hom.w).symm
  have h : Map p ≫ Map k ≅ Map g ≫ Map q :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp p k).symm ≪≫
      eqToIso (congrArg (fun x => Map x) hw) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp g q
  exact whiskerLeftIso (Map p) e.symm ≪≫ (associator (Map p) (Map k) v).symm ≪≫
    whiskerRightIso h v ≪≫ associator (Map g) (Map q) v

/-- For an étale algebraic space `(V, v)` over `X`, a section over an object of the total
Čech site consists of a map of algebraic spaces and its specified 2-cell over `X`. -/
@[local ext (iff := false)]
structure relativeCechEtaleLift (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) where
  /-- The underlying morphism from the source chart to the étale algebraic space. -/
  liftedMap : U.obj.left ⟶ V.V
  /-- The specified invertible modification from the augmentation to the composite. -/
  comparison : relativeCechEtaleObjectAugmentation hS f hf a U ≅ Map liftedMap.hom ≫ V.v

/-- Restrict a lift using a comparison between the chosen augmentations at the two objects. -/
def relativeCechEtaleLiftRestrict {U W : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))} (r : U ⟶ W)
    {T : SchPseudofunctor.{u}} {V : AlgSpace.{u}}
    {α : (ofAlgSpace U.obj.left).toSchPseudofunctor ⟶ T}
    {β : (ofAlgSpace W.obj.left).toSchPseudofunctor ⟶ T}
    {v : (ofAlgSpace V).toSchPseudofunctor ⟶ T}
    (e : α ≅ Map r.hom.left.hom ≫ β)
    (k : Σ φ : W.obj.left ⟶ V, β ≅ Map φ.hom ≫ v) :
    Σ φ : U.obj.left ⟶ V, α ≅ Map φ.hom ≫ v := by
  let q := r.hom.left
  refine ⟨q ≫ k.1, ?_⟩
  exact e ≪≫ whiskerLeftIso (Map q.hom) k.2 ≪≫
    (associator (Map q.hom) (Map k.1.hom) v).symm ≪≫
    whiskerRightIso
      (show HodgeAtoms.Stack.ofPresheafHom (q.hom ≫ k.1.hom) ≅
              HodgeAtoms.Stack.ofPresheafHom q.hom ≫ HodgeAtoms.Stack.ofPresheafHom k.1.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} q.hom k.1.hom).symm v

end HodgeAtoms.Stack
