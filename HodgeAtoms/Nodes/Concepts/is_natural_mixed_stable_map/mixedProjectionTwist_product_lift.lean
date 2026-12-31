module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.torus_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.product_twist_lift
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension Opposite CategoryTheory.Limits
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))


/-- Let X be the separated finite type DM mixed stable map stack of a rank-one stable good pair for a smooth projective target. For a fibrewise equivalence τ of X preserving the base projection and preserving the action quotient projection up to isomorphism, there is a map A from the torus product W to X and two fibrewise self-equivalences u and e of W. Writing p for the projection, A after u is isomorphic to p, p after e to τ after p and A after e to A. -/
theorem mixedProjectionTwist_product_lift
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hT : IsSplitTorusOver T) {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d) :
    let M := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let q := stackActionQuotientForget T M.stack M.action
    let bm := (StackOver.twoFibreProductSnd q a.classifying).left
    ∀ (_ : IsSeparatedDMFiniteType (a.mixed q)) (τ : StackOver.Hom (a.mixed q) (a.mixed q)),
      τ.left.vcomp bm = bm →
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (a.mixed q).X.toSchPseudofunctor)
          (G := (stackActionQuotient T M.stack M.action).X.toSchPseudofunctor))
          (τ.left.vcomp (a.toQuotient q).left) (a.toQuotient q).left) →
      τ.left.IsFiberwiseEquiv →
      let X := a.mixed q
      let W := groupSchemeActionProduct (T).X X
      let p : StackOver.Hom W X := Over.homMk (groupSchemeActionProjectionPseudofunctor (T).X X) rfl
      ∃ (A : StackOver.Hom W X) (u e : StackOver.Hom W W),
        u.left.IsFiberwiseEquiv ∧ e.left.IsFiberwiseEquiv ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := W.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
          (u.left.vcomp A.left) p.left) ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := W.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
          (e.left.vcomp p.left) (p.left.vcomp τ.left)) ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := W.X.toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
          (e.left.vcomp A.left) A.left) := by
  intro M q bm _ τ hb hq heq
  have : IsCommMonObj (T).X := HodgeAtoms.IsSplitTorusOver.isCommMonObj hT
  rw [EdidinGrahamStablePair.toQuotient_def] at hq
  exact twoFiberProduct_twist_product_lift T q a.classifying τ hb hq heq

end HodgeAtoms
