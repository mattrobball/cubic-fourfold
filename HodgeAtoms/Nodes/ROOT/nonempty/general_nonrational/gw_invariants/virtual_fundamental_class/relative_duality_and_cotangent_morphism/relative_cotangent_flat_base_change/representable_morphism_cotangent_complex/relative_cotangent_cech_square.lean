module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_diagram_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w uI vI


section Fibre

variable {X S X' S' : StackInGroupoids.{u}}
    {U U' : SchPseudofunctor.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {t : U ⟶ S.toSchPseudofunctor} {t' : U' ⟶ S'.toSchPseudofunctor}
    {b : U' ⟶ U}











end Fibre

section Square

variable {X S X' S' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hf' : IsRepresentableWith (fun _ _ _ => True) f')
    (h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (h' : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (comm : h' ≫ f ≅ f' ≫ h)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor)
    (b : a'.U ⟶ a.U)
    (e : HodgeAtoms.Stack.ofPresheafHom (yoneda.map b) ≫ a.map ≅ a'.map ≫ h)

set_option quotPrecheck false in
local notation "F" => (relativeCechDiagramMap f a.map
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
  (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).2.2))

local notation "SpaceMap" => HodgeAtoms.Stack.ofPresheafHom
local notation "Aug" => relativeCechSourceAugmentation hS f hf a
local notation "Aug'" => relativeCechSourceAugmentation hS' f' hf' a'
local notation "ObjectAug" => relativeCechEtaleObjectAugmentation hS f hf a
local notation "ObjectAug'" => relativeCechEtaleObjectAugmentation hS' f' hf' a'


/-! This pointwise compatibility predicate only uses represented diagrams over a
base category. The relative Čech square supplies its particular point operation
when specializing the predicate below. -/












set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- A section pair on the primed small étale site can be evaluated on a lift
from a primed total-site object by composing maps and their 2-cells. The source site
is formed from the strictified represented diagram of the relative Čech diagram of
`f'` and `a'`. -/
def relativeCechSquareComposeLift (U : SimplicialSpaceEtaleSite (strictifyRepresentedDiagram (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f' a'.map) (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.1) (fun n => (relativeCechAlgebraicSpaceModels hS' f' hf' a' n).1.2)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (k : relativeCechEtaleLift hS' f' hf' a' U V')
    (l : ((sectionPairFunctor h' hX hX').obj V).obj.obj (op V')) :
    Σ φ : U.obj.left ⟶ V.V, ObjectAug' U ≫ h' ≅ SpaceMap φ.hom ≫ V.v := by
  refine ⟨k.liftedMap ≫ l.1, ?_⟩
  exact whiskerRightIso k.comparison h' ≪≫ associator (SpaceMap k.liftedMap.hom) V'.v h' ≪≫
    whiskerLeftIso (SpaceMap k.liftedMap.hom) l.2.symm ≪≫
    (associator (SpaceMap k.liftedMap.hom) (SpaceMap l.1.hom) V.v).symm ≪≫
    whiskerRightIso (show HodgeAtoms.Stack.ofPresheafHom (k.liftedMap.hom ≫ l.1.hom) ≅
              HodgeAtoms.Stack.ofPresheafHom k.liftedMap.hom ≫ HodgeAtoms.Stack.ofPresheafHom l.1.hom from
            CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} k.liftedMap.hom l.1.hom).symm V.v












end Square

end HodgeAtoms.Stack
