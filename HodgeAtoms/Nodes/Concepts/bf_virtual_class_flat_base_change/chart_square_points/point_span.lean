module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}


local notation "CG" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false in
/-- Recover the fibre isomorphism over the underlying map of schemes. -/
theorem exists_chartPoint_pair (W : RelativeConeEmbeddingChart p)
    (x : X'.toSchPseudofunctor.CoGrothendieck) (φ : (CG g).obj x ⟶ W.point) :
    ∃ (k : x.base ⟶ W.U)
      (η : (g.app ⟨op x.base⟩).toFunctor.obj x.fiber ≅
        (W.toSource.app ⟨op x.base⟩).toFunctor.obj (schemePt (d := op x.base) k))
      (β : (⟨x.base, schemePt k⟩ : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck) ⟶
        ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩),
      φ = (ι X.toSchPseudofunctor x.base).map η.hom ≫ (CG W.toSource).map β := by
  let k : x.base ⟶ W.U := φ.base
  let β : (⟨x.base, schemePt k⟩ : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩ :=
    ⟨k, eqToHom ((schemePt_eq_mk (d := op x.base) k).trans
      (congrArg (fun q => ULift.up (Discrete.mk q)) (Category.comp_id k).symm))⟩
  let v := ((CG W.toSource).map β).fiber
  have hv : IsIso v := (X.isGroupoid _).all_isIso v
  have hφ : IsIso φ.fiber := (X.isGroupoid _).all_isIso φ.fiber
  refine ⟨k, asIso φ.fiber ≪≫ (asIso v).symm, β, ?_⟩
  refine Eq.trans ?_ (ι_map_comp_cgHom (G := X.toSchPseudofunctor) k _ v).symm
  refine Pseudofunctor.CoGrothendieck.Hom.ext φ _ rfl ?_
  change φ.fiber = ((asIso φ.fiber ≪≫ (asIso v).symm).hom ≫ v) ≫ 𝟙 _
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- A span in the two-fibre product gives the required equality of point maps. -/
theorem exists_pointMap_of_span {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient)
    (x : X'.toSchPseudofunctor.CoGrothendieck) (k : x.base ⟶ W.U)
    (η : (g.app ⟨op x.base⟩).toFunctor.obj x.fiber ≅
      (W.toSource.app ⟨op x.base⟩).toFunctor.obj (schemePt (d := op x.base) k))
    (β : (⟨x.base, schemePt k⟩ : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩)
    (z : (TauCeti.Stack.twoFiberProduct.{1, 0} g W.toSource).CoGrothendieck)
    (l : z ⟶ ⟨x.base, ⟨x.fiber, schemePt k, η⟩⟩)
    (r : z ⟶ ⟨W'.U, ((TauCeti.Stack.twoFiberProduct.lift.{1, 0} g W.toSource W'.toSource
      (HodgeAtoms.schemeStackMap sq.h) sq.c₁).app ⟨op W'.U⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 W'.U)))⟩) :
    ∃ φ' : restrictPoint x l.base ⟶ W'.point, (CG g).map φ' ≫ sq.pointMap =
      (CG g).map (restrictPointMap x l.base) ≫
        (ι X.toSchPseudofunctor x.base).map η.hom ≫ (CG W.toSource).map β := by
  let F := TauCeti.Stack.twoFiberProduct.fst.{1, 0} g W.toSource
  let G := TauCeti.Stack.twoFiberProduct.snd.{1, 0} g W.toSource
  have nat := fun {a b : (TauCeti.Stack.twoFiberProduct.{1, 0} g W.toSource).CoGrothendieck}
      (t : a ⟶ b) => coGrothendieck_map_modification_naturality (F ≫ g) (G ≫ W.toSource)
        (TauCeti.Stack.twoFiberProduct.iso.{1, 0} g W.toSource).hom t
  have hl := nat l
  have hr := nat r
  rw [coGrothendieckMap_comp_map, coGrothendieckMap_comp_map] at hl hr
  obtain ⟨β', heq⟩ := pointMap_as_pair sq
  have uniq : (CG G).map r ≫ β' = (CG G).map l ≫ β := by
    suffices ∀ (y : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck)
        (u v : y ⟶ ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩), u = v from this _ _ _
    intro y u v
    have hb : u.base = v.base := by
      have hu : y.fiber.down.as = u.base ≫ 𝟙 W.U := Discrete.eq_of_hom u.fiber
      have hv : y.fiber.down.as = v.base ≫ 𝟙 W.U := Discrete.eq_of_hom v.fiber
      exact (Category.comp_id u.base).symm.trans (hu.symm.trans (hv.trans (Category.comp_id v.base)))
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb ?_
    exact Subsingleton.elim (α := y.fiber.down ⟶ Discrete.mk (u.base ≫ 𝟙 W.U)) _ _
  obtain ⟨σ, hσ⟩ := exists_restrictPoint_section (X := X') (x := x) ((CG F).map l)
  refine ⟨σ ≫ (CG F).map r, ?_⟩
  rw [(CG g).map_comp σ ((CG F).map r), Category.assoc]
  have aux : (CG g).map ((CG F).map r) ≫ sq.pointMap =
      (CG g).map ((CG F).map l) ≫ (ι X.toSchPseudofunctor x.base).map η.hom ≫
        (CG W.toSource).map β := by
    rw [heq, ← Category.assoc, ← Category.assoc _ _ ((CG W.toSource).map β)]
    refine (congrArg (fun u => u ≫ (CG W.toSource).map β') hr).trans ?_
    refine Eq.trans ?_ (congrArg (fun u => u ≫ (CG W.toSource).map β) hl.symm)
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, uniq]
  rw [aux, ← Category.assoc, ← Functor.map_comp, hσ]
  rfl

end HodgeAtoms.Stack

