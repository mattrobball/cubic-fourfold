module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.direct_image_ring_sheaves
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-!
# Ring laws of the section-pair values

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionwiseRingLaws` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers). The direct image of sheaves of commutative rings along a geometric morphism is general
category theory and is used as it is.
-/

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `g : X' ⟶ X` of Deligne–Mumford stacks, let `T = g_et,* O_{X'}` be the direct
image of the structure sheaf of commutative rings of `X'_et` along the induced geometric morphism.
For every object `V` of `X_et`, the section-pair value map `s ↦ sectionwiseValue g V s` from the
global functions on `V` to `T(V)` sends `0`, `1`, sums and products to `0`, `1`, sums and products
of `T(V)`; and for every arrow `f : V' ⟶ V` of `X_et` and global function `s` on `V`, restricting
the value of `s` along `f` in `T` gives the value at `V'` of the pullback of `s` along `f`. -/
@[blueprint "def.stack_layer.users.relative_duality.sectionwise_ring_laws"]
theorem sectionwiseRingLaws {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    let T := (Sheaf.ringedDirectImage (inducedEtaleGeometricMorphism g hX hX')).obj
      (structureSheafCommRing X'.toSchPseudofunctor)
    (∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      letI : CommRing (T.obj.obj (Opposite.op V)) := (T.obj.obj (Opposite.op V)).commRing
      (sectionwiseValue g hX hX' V 0 : T.obj.obj (Opposite.op V)) =
          (0 : T.obj.obj (Opposite.op V)) ∧
        (sectionwiseValue g hX hX' V 1 : T.obj.obj (Opposite.op V)) =
          (1 : T.obj.obj (Opposite.op V)) ∧
        (∀ a b : globalFunctions V.V.obj,
          (sectionwiseValue g hX hX' V (a + b) : T.obj.obj (Opposite.op V)) =
            @Add.add (T.obj.obj (Opposite.op V)) inferInstance
              (sectionwiseValue g hX hX' V a) (sectionwiseValue g hX hX' V b)) ∧
        (∀ a b : globalFunctions V.V.obj,
          (sectionwiseValue g hX hX' V (a * b) : T.obj.obj (Opposite.op V)) =
            @Mul.mul (T.obj.obj (Opposite.op V)) inferInstance
              (sectionwiseValue g hX hX' V a) (sectionwiseValue g hX hX' V b))) ∧
    (∀ (V V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f : V' ⟶ V)
        (s : globalFunctions V.V.obj),
      T.obj.map f.op (sectionwiseValue g hX hX' V s) =
        sectionwiseValue g hX hX' V' (globalFunctionsMap f.φ.hom s)) := by
  intro T
  let gm := inducedEtaleGeometricMorphism g hX hX'
  let J := etaleTopology X.toSchPseudofunctor
  let K := etaleTopology X'.toSchPseudofunctor
  let S := structureSheafCommRing X'.toSchPseudofunctor
  let G := (sheafCompose K (forget CommRingCat.{u + 1})).obj S
  let : MonoidalCategory (Sheaf J (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : MonoidalCategory (Sheaf K (Type (u + 1))) :=
    CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory
  let : @BraidedCategory (Sheaf J (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf K (Type (u + 1))) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : Limits.PreservesLimitsOfSize.{0, 0} gm.R := gm.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts gm.R := inferInstance
  let : gm.R.Braided := Functor.Braided.ofChosenFiniteProducts gm.R
  have hμ_app : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (x y : (sectionPairFunctor g hX hX').obj V ⟶ G)
      (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ)
      (p : ((sectionPairFunctor g hX hX').obj V).obj.obj W),
      (((Functor.LaxMonoidal.μ gm.R G G).hom.app (Opposite.op V) (x, y)).hom.app W p) =
        (x.hom.app W p, y.hom.app W p) := by
    intro V x y W p
    have hfst := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst gm.R G G))
        (Opposite.op V))
      ((x, y) : (gm.R.obj G).obj.obj (Opposite.op V) × (gm.R.obj G).obj.obj (Opposite.op V))
    have hsnd := ConcreteCategory.congr_hom (CC := fun X ↦ X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd gm.R G G))
        (Opposite.op V))
      ((x, y) : (gm.R.obj G).obj.obj (Opposite.op V) × (gm.R.obj G).obj.obj (Opposite.op V))
    have hfst' : (((Functor.LaxMonoidal.μ gm.R G G).hom.app (Opposite.op V) (x, y)).hom.app W p).1 =
        x.hom.app W p :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hfst) W) p
    have hsnd' : (((Functor.LaxMonoidal.μ gm.R G G).hom.app (Opposite.op V) (x, y)).hom.app W p).2 =
        y.hom.app W p :=
      ConcreteCategory.congr_hom (CC := fun X ↦ X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hsnd) W) p
    exact Prod.ext hfst' hsnd'
  constructor
  · intro V
    let : CommRing (T.obj.obj (Opposite.op V)) := (T.obj.obj (Opposite.op V)).commRing
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext W p
      change ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom 0) =
          (0 : S.obj.obj W)
      rw [map_zero]
      exact (((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf X'.toSchPseudofunctor)).app W).hom.map_zero
    · ext W p
      change ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom 1) =
          (1 : S.obj.obj W)
      rw [map_one]
      exact (((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf X'.toSchPseudofunctor)).app W).hom.map_one
    · intro a b
      ext W p
      have hμ := hμ_app V (sectionwiseValue g hX hX' V a) (sectionwiseValue g hX hX' V b) W p
      let x₁ : S.obj.obj W := (((Functor.LaxMonoidal.μ gm.R G G).hom.app (Opposite.op V)
        (sectionwiseValue g hX hX' V a, sectionwiseValue g hX hX' V b)).hom.app W p).1
      let x₂ : S.obj.obj W := (((Functor.LaxMonoidal.μ gm.R G G).hom.app (Opposite.op V)
        (sectionwiseValue g hX hX' V a, sectionwiseValue g hX hX' V b)).hom.app W p).2
      have hμ₁ : x₁ = ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
          (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom a) :=
        congrArg Prod.fst hμ
      have hμ₂ : x₂ = ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
          (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom b) :=
        congrArg Prod.snd hμ
      change ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
          (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom (a + b)) =
        x₁ + x₂
      rw [hμ₁, hμ₂, map_add]
      exact (((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf X'.toSchPseudofunctor)).app W).hom.map_add _ _
    · intro a b
      ext W p
      have hμ := hμ_app V (sectionwiseValue g hX hX' V a) (sectionwiseValue g hX hX' V b) W p
      let x₁ : S.obj.obj W := (((Functor.LaxMonoidal.μ gm.R G G).hom.app (Opposite.op V)
        (sectionwiseValue g hX hX' V a, sectionwiseValue g hX hX' V b)).hom.app W p).1
      let x₂ : S.obj.obj W := (((Functor.LaxMonoidal.μ gm.R G G).hom.app (Opposite.op V)
        (sectionwiseValue g hX hX' V a, sectionwiseValue g hX hX' V b)).hom.app W p).2
      have hμ₁ : x₁ = ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
          (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom a) :=
        congrArg Prod.fst hμ
      have hμ₂ : x₂ = ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
          (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom b) :=
        congrArg Prod.snd hμ
      change ((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
          (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom (a * b)) =
        x₁ * x₂
      rw [hμ₁, hμ₂, map_mul]
      exact (((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf X'.toSchPseudofunctor)).app W).hom.map_mul _ _
  · intro V V' f s
    show @Eq ((sectionPairFunctor g hX hX').obj V' ⟶ G)
      (T.obj.map f.op (sectionwiseValue g hX hX' V s))
      (sectionwiseValue g hX hX' V' (globalFunctionsMap f.φ.hom s))
    ext W p
    exact congrArg
      (((sheafificationAdjunction K CommRingCat.{u + 1}).unit.app
        (structurePresheaf X'.toSchPseudofunctor)).app W)
      (globalFunctionsMap_comp_apply p.1.hom f.φ.hom s).symm

end HodgeAtoms.Stack
