module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.field_stack_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

open IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

/-- A finite surjective scheme cover has a point over a generic point of any integral closed
substack of the target: there are a point `z` of the point space of the cover source and a point
`w₀` of the point space of `W` such that the point map of `p` sends `z` to the image of `w₀` under
the point map of the inclusion of `W`, and `w₀` is generic (its closure is all of `|W|`). -/
@[blueprint "finite_cover_point_over_generic"]
theorem finiteCover_point_overGeneric {k : Type u} [Field k]
    (X : StackOver (Spec (CommRingCat.of k)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : Over (Spec (CommRingCat.of k)))
    (p : StackOver.Hom (schemeOverAsStack Z) X)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack X Z p)
    (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
    (hp : IsProperMorphismDMStacks hZ hX p)
    (W : IntegralClosedSubstack X) :
    ∃ (z : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X)
      (w₀ : dmFiniteTypeProperStacks.points W.W.toStack),
      (Classical.choose (exists_continuous_points_map_mk p.left)) z =
        (Classical.choose (exists_continuous_points_map_mk (W.W.inclusionOver X).left)) w₀ ∧
      @closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) {w₀} = Set.univ := by
  classical
  -- A generic point `η` of `|W|` (the point space of an integral DM stack is quasi-sober).
  have hWp := closedSubstack_inherits_stack_properties X W
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hIrr : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (W.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  obtain ⟨η, hη⟩ := field_stack_generic_point (W.W.toStackOver X) hWp hIrr
  have hηcl : @closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) {η} = Set.univ :=
    hη
  -- A field-valued representative `a₀` of `η`.
  let a₀ : StackFieldPoint W.W.toStack.toSchPseudofunctor := Quot.out η
  have hηrep : (Quot.mk _ a₀ : dmFiniteTypeProperStacks.points W.W.toStack) = η := Quot.out_eq η
  have mkHom : ∀ {Z' : StackInGroupoids.{u}} (S : Scheme.{u})
      (x : Z'.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ ψ : StackInGroupoids.Hom (schemeStack S) Z',
        Nonempty ((ψ.app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) ≅ x) :=
    fun {Z'} S x =>
      ⟨(StackInGroupoids.yonedaEquiv S Z').inverse.obj x,
        ⟨(Cat.Hom.toNatIso (Z'.toSchPseudofunctor.mapId _)).app x⟩⟩
  obtain ⟨ψ₀, ⟨eψ₀⟩⟩ := mkHom a₀.S a₀.x
  -- The test morphism `schemeStack a₀.S ⟶ X.X` and surjectivity of `p` representability.
  let t : (schemeStack a₀.S).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp ψ₀ (W.W.inclusionOver X).left
  obtain ⟨R, hR⟩ := hcover.2.2.2.2.2.2.2.2.2 a₀.S t
  obtain ⟨π, hπ⟩ := hR
  -- A point of the étale presentation over the unique point of `a₀.S`.
  obtain ⟨K₀, hK₀, ⟨eS₀⟩⟩ := a₀.isSpecOfField
  let _ := hK₀.toField
  let eS₀ : a₀.S ≅ Spec (CommRingCat.of K₀) := eS₀
  let s₀ : a₀.S := eS₀.inv default
  haveI : Surjective (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  obtain ⟨u, hu⟩ := Scheme.Hom.surjective (yoneda.preimage (π.a ≫ R.toBase)) s₀
  -- The fibre-product object over `π.U` and the point `z`.
  let ξ : R.space.obj (op π.U) := (π.a.app (op π.U)) (𝟙 π.U)
  let pull := (R.equiv (op π.U)).obj
    (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨ξ⟩⟩)
  let z₀ := pull.fst
  let w₀ := pull.snd
  let e := pull.iso
  -- The underlying morphism of `w₀` is the surjective presentation map.
  have hkey : yoneda.preimage (π.a ≫ R.toBase) = (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U) := by
    rw [← Yoneda.fullyFaithful_preimage (π.a ≫ R.toBase)]
    apply Yoneda.fullyFaithful.map_injective
    rw [Functor.map_preimage]
    exact (Yoneda.fullyFaithful.map_preimage (π.a ≫ R.toBase)).symm
  have hg : pt (yoneda.obj a₀.S) w₀ = yoneda.preimage (π.a ≫ R.toBase) := by
    rw [hkey]
    change pt (yoneda.obj a₀.S) w₀ = (π.a ≫ R.toBase).app (op π.U) (𝟙 π.U)
    change pt (yoneda.obj a₀.S) w₀ = R.toBase.app (op π.U) ξ
    change pt (yoneda.obj a₀.S) w₀ =
      pt (yoneda.obj a₀.S) ((R.equiv (op π.U)).obj ⟨⟨ξ⟩⟩).snd
    have hsnd : ((R.equiv (op π.U)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op π.U))) from ⟨⟨ξ⟩⟩)).snd = w₀ := rfl
    rw [hsnd]
  -- The composition `j : Spec κ(u) ⟶ a₀.S`.
  let L : Scheme.{u} := Spec (π.U.residueField u)
  let hL : IsSpecOfField L := ⟨π.U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let rk : L ⟶ π.U := π.U.fromSpecResidueField u
  let j : L ⟶ a₀.S := rk ≫ (yoneda.preimage (π.a ≫ R.toBase))
  -- The field point of `Z` and its class.
  let aZ : StackFieldPoint (schemeOverAsStack Z).X.toSchPseudofunctor :=
    ⟨L, hL, ((schemeOverAsStack Z).X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.obj z₀⟩
  have h1 : (Classical.choose (exists_continuous_points_map_mk p.left)) (Quot.mk _ aZ) =
      Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, (p.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩ :=
    (Classical.choose_spec (exists_continuous_points_map_mk p.left)).2 aZ
  have h2 : (Classical.choose (exists_continuous_points_map_mk (W.W.inclusionOver X).left))
      (Quot.mk _ a₀) =
      Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
        ((W.W.inclusionOver X).left.app ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :=
    (Classical.choose_spec (exists_continuous_points_map_mk (W.W.inclusionOver X).left)).2 a₀
  refine ⟨Quot.mk _ aZ, η, ?_, hηcl⟩
  rw [← hηrep]
  have hClass :
      (Quot.mk _ ⟨aZ.S, aZ.isSpecOfField, (p.left.app ⟨op aZ.S⟩).toFunctor.obj aZ.x⟩ :
        dmFiniteTypeProperStacks.points X.X) =
      (Quot.mk _ ⟨a₀.S, a₀.isSpecOfField,
        ((W.W.inclusionOver X).left.app ⟨op a₀.S⟩).toFunctor.obj a₀.x⟩ :
        dmFiniteTypeProperStacks.points X.X) := by
    -- One-step Rel: common field `L`, identity on the left, `rk ≫ f_π` on the right.
    let fπ : π.U ⟶ a₀.S := yoneda.preimage (π.a ≫ R.toBase)
    let j' := (rk ≫ fπ).op.toLoc
    have hj' : j' = fπ.op.toLoc ≫ rk.op.toLoc := by simp [j']
    let g' : π.U ⟶ a₀.S := pt (yoneda.obj a₀.S) w₀
    have hg' : g' = fπ := hg
    -- the iso chain, in the `X`-fibre over `L`
    have w₀eq : ((schemeStack a₀.S).toSchPseudofunctor.map fπ.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (a₀.S ⟶ a₀.S)) from ⟨⟨𝟙 a₀.S⟩⟩) = w₀ := by
      apply ULift.ext
      apply Discrete.ext
      change fπ ≫ 𝟙 a₀.S = g'
      rw [Category.comp_id, hg']
    -- The iso chain in the `X`-fibre over `L`, from the left field point to the right one.
    have E2 := (Cat.Hom.toNatIso (p.left.naturality rk.op.toLoc)).app z₀
    have E3 := (X.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.mapIso e
    have E4 :=
      (X.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.mapIso
        (Iso.refl ((t.app ⟨op π.U⟩).toFunctor.obj w₀))
    -- E5: naturality of `ψ₀` at `fπ`, then the fibre-product identification `w₀eq`.
    have natIso :=
      (Cat.Hom.toNatIso (ψ₀.naturality fπ.op.toLoc)).app
        (show ULift.{u + 1} (Discrete (a₀.S ⟶ a₀.S)) from ⟨⟨𝟙 a₀.S⟩⟩)
    have leaf :
        (W.W.toStack.toSchPseudofunctor.map fπ.op.toLoc).toFunctor.obj
            ((ψ₀.app ⟨op a₀.S⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (a₀.S ⟶ a₀.S)) from ⟨⟨𝟙 a₀.S⟩⟩)) ≅
          (ψ₀.app ⟨op π.U⟩).toFunctor.obj ⟨⟨g'⟩⟩ :=
      natIso.symm ≪≫ eqToIso (congrArg (ψ₀.app ⟨op π.U⟩).toFunctor.obj w₀eq)
    have natIso2 := leaf
    have E5 :=
      (X.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.mapIso
        (((W.W.inclusionOver X).left.app ⟨op π.U⟩).toFunctor.mapIso natIso2.symm)
    have E6 :=
      (X.X.toSchPseudofunctor.map rk.op.toLoc).toFunctor.mapIso
        (((W.W.inclusionOver X).left.app ⟨op π.U⟩).toFunctor.mapIso
          ((W.W.toStack.toSchPseudofunctor.map fπ.op.toLoc).toFunctor.mapIso eψ₀))
    have E7 :=
      (Cat.Hom.toNatIso ((W.W.inclusionOver X).left.naturality rk.op.toLoc)).app
        ((W.W.toStack.toSchPseudofunctor.map fπ.op.toLoc).toFunctor.obj a₀.x)
    -- E9: the map-composition iso for `j'`.
    have mc :=
      (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
        fπ.op.toLoc rk.op.toLoc)).app a₀.x
    have N := eqToIso
      (congrArg (fun (m : (⟨op a₀.S⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ) ⟶ ⟨op L⟩) =>
        (W.W.toStack.toSchPseudofunctor.map m).toFunctor.obj a₀.x) hj') ≪≫ mc
    have E9 := ((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.mapIso N
    have E9' : (((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj
      ((W.W.toStack.toSchPseudofunctor.map (rk ≫ fπ).op.toLoc).toFunctor.obj a₀.x) ≅
      ((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj
        ((W.W.toStack.toSchPseudofunctor.map rk.op.toLoc).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map fπ.op.toLoc).toFunctor.obj a₀.x))) := E9
    -- E8: naturality of the inclusion at `j'`, then E9.
    have E8 :=
      (Cat.Hom.toNatIso ((W.W.inclusionOver X).left.naturality (rk ≫ fπ).op.toLoc)).app a₀.x
    have E1 := (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op L⟩)).app
      ((p.left.app ⟨op L⟩).toFunctor.obj aZ.x)
    have full := E1 ≪≫ E2 ≪≫ E3 ≪≫ E4 ≪≫ E5 ≪≫ E6 ≪≫ E7 ≪≫ (E8 ≪≫ E9).symm
    exact Quot.sound ⟨L, hL, 𝟙 L, rk ≫ fπ, ⟨full⟩⟩
  exact h1.trans (hClass.trans h2.symm)

end HodgeAtoms.Stack
