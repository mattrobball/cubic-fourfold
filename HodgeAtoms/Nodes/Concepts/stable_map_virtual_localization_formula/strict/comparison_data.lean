module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.translate_laws
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.bicategory_square_cells

/-!
# The data which compare a strict action with a coherent one

The data are stated for arbitrary maps, with the labelled translations of the coherent action given.
-/

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false

local notation "J" G:max => (yonedaGrp.obj G).singleObjSection.toFunctor
local notation "Trv[" G "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)

variable {S : Scheme.{u}} {G : Grp (Over S)}


/-- A comparison of an action map `aC`, translated by `tC`, with a strict action `s` along `aS`: the
labelled translations of `s` satisfy the unit and the multiplication law, and a cell carries `tC` to
them. -/
structure StrictTranslationComparison
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (s : StrictSliceGroupAction G ((J G).toPseudofunctor.comp B))
    {W : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (aC aS pr : W ⟶ sliceExtension ((J G).toPseudofunctor.comp B))
    (gp : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), (yonedaGrp.obj G).obj (op (pointTotal pr V z).base))
    (tC : totalAfter (labelledTotalInclusion B (J G)) aC ≅
      totalAfter (labelledTotalInclusion B (J G)) pr) where
  /-- The labelled translation. -/
  τ : ∀ (x : ((J G).toPseudofunctor.comp B).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base)),
    (labelledTotalInclusion B (J G)).obj (s.totalObj x g) ⟶ (labelledTotalInclusion B (J G)).obj x
  /-- The unit law. -/
  unit : ∀ (x : ((J G).toPseudofunctor.comp B).CoGrothendieck) (h : s.totalObj x 1 = x),
    τ x 1 = (labelledTotalInclusion B (J G)).map (eqToHom h)
  /-- The multiplication law. -/
  mul : ∀ (x : ((J G).toPseudofunctor.comp B).CoGrothendieck)
    (g k : (yonedaGrp.obj G).obj (op x.base))
    (h : s.totalObj (s.totalObj x k) g = s.totalObj x (g * k)),
    τ (s.totalObj x k) g ≫ τ x k =
      (labelledTotalInclusion B (J G)).map (eqToHom h) ≫ τ x (g * k)
  /-- The translations along the strict action map. -/
  total : totalAfter (labelledTotalInclusion B (J G)) aS ≅
    totalAfter (labelledTotalInclusion B (J G)) pr
  /-- They are the labelled translations. -/
  total_spec : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
    IsStrictTranslate s τ (pointTotal pr V z) (gp V z) (a := pointTotal aS V z)
      (total.hom.app ⟨V, z⟩)
  /-- The comparison of the action maps. -/
  cell : aC ≅ aS
  /-- It carries the given translations to the strict ones. -/
  cell_spec : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
    cellTotal (labelledTotalInclusion B (J G)) cell V z ≫ total.hom.app ⟨V, z⟩ =
      tC.hom.app ⟨V, z⟩

/-- The parts of the fixing cell of a map `i` from a stack with trivial action, over a map `j` of
action products: a comparison `c` of the projection with the action map of the source, given by
identities, and an equivariance cell. -/
structure FixingCellParts
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (α : Trv[G,K] ⟶ B)
    (i : sliceExtension ((J G).toPseudofunctor.comp (Trv[G,K])) ⟶
      sliceExtension ((J G).toPseudofunctor.comp B))
    {W W' : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {actY prY : W ⟶ sliceExtension ((J G).toPseudofunctor.comp (Trv[G,K]))}
    {actX prX : W' ⟶ sliceExtension ((J G).toPseudofunctor.comp B)}
    {j : W ⟶ W'} (H : prY ≫ i ≅ j ≫ prX)
    (tY : totalAfter (labelledTotalInclusion (Trv[G,K]) (J G)) actY ≅
      totalAfter (labelledTotalInclusion (Trv[G,K]) (J G)) prY)
    (tX : totalAfter (labelledTotalInclusion B (J G)) actX ≅
      totalAfter (labelledTotalInclusion B (J G)) prX)
    (c : prY ≅ actY) (cell : actY ≫ i ≅ j ≫ actX) where
  /-- The comparison of `i` with the map of labelled stacks. -/
  e : CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map ((J G).toPseudofunctor.whiskerLeft α)
  /-- The comparison of the source is given by identities. -/
  source_spec : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩), (labelledTotalForget (Grothendieck.forget
    (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map (fixingArrow tY c V z) = 𝟙 _
  /-- The components of the equivariance cell. -/
  cell_spec : ∀ (V : Scheme.{u}) (z : W.obj ⟨op V⟩),
    EquivarianceCellIdentityAt α e H tY tX cell V z

end HodgeAtoms
