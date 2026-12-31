module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.ZPow
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Topology.Algebra.GroupAction.Quotient
public import TauCeti.Topology.Covering.BalancedProduct.Basic
public import Mathlib.Topology.Category.TopCat.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.Adjunction
import Mathlib.Order.SuccPred.Fin
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.RingTheory.Ideal.AssociatedGraded

/-!
# The Kirwan map `κ_X`

Iritani's degeneration space `W` carries an action of `T = ℂˣ`, and `X = X × {∞}` is one of its
fixed components. The Kirwan map `κ_X : H_T^*(W; ℂ) → H^*(X; ℂ)` restricts an equivariant class to
`X` and then sets the equivariant parameter `λ = c₁(weight-one representation)` to `0`.

`T`-equivariant Borel cohomology `H_T^k(Y; ℂ)` of a space `Y` with continuous `ℂˣ`-action is
`H^k(ET ×_T Y; ℂ)`. In degree `k` we compute it on the `k`-th finite model
`E_k ×_T Y = ((ℂ^(k+1) ∖ {0}) × Y) / ℂˣ` of the Borel construction: `ℂ^(k+1) ∖ {0}` is
`2k`-connected with free scalar action, so the inclusion into `ET = ℂ^∞ ∖ {0}` is an isomorphism on
cohomology in degrees `≤ 2k`, in particular in degree `k`.

For a fixed component `X`, the action on `X` is trivial and `H_T^*(X; ℂ) = H^*(X; ℂ)[λ]`, so
setting `λ = 0` is restriction to the fibre `{[e₀]} × X` of `E_k ×_T X → E_k / T` over the base
point `[e₀] ∈ ℙ^k`.

The degeneration geometry supplies the deformation blowup `W`, its `T`-action, and the
infinity-component inclusion `X → W`; the definition uses their complex points.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false
set_option maxHeartbeats 1200000

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)






/-- The rank-one torus point equivalence sends complex units continuously to complex points. -/
theorem continuous_rankOneTorusPoint :
    @Continuous ℂˣ (ComplexPoint (Grp.X T)) inferInstance Point.analyticTopology
      ClosedPointAction.pointsEquiv.symm := by
  let G := TauCeti.SplitTorus.characterGroup (Fin 1)
  let A := MonoidAlgebra ℂ G
  let f (t : ℂˣ) : A →ₐ[ℂ] ℂ :=
    (ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm t)).ofConv
  have hf : Continuous f := by
    rw [continuous_induced_rng]
    refine continuous_pi fun a => ?_
    change Continuous (fun t => f t a)
    induction a using MonoidAlgebra.induction_on with
    | of m =>
      change Continuous (fun t => f t (MonoidAlgebra.single m 1))
      have hm (t : ℂˣ) : f t (MonoidAlgebra.single m 1) =
          (↑(t ^ (Multiplicative.toAdd m) 0) : ℂ) :=
        ClosedPointAction.monomial_pullback t (Multiplicative.toAdd m)
      simp only [hm]
      exact Units.continuous_val.comp (continuous_zpow _)
    | add a b ha hb =>
      simp only [map_add]
      exact ha.add hb
    | smul c a ha =>
      simp only [map_smul, smul_eq_mul]
      exact continuous_const.mul ha
  have hG : Grp.X T = Over.mk (ComplexPoint.affineSpecStructureMap A) := by
    change (TauCeti.DiagonalizableGroup.groupScheme ℂ G).X = _
    rw [TauCeti.DiagonalizableGroup.groupScheme_def, TauCeti.hopfSpec_obj_eq_asOver]
    rfl
  let e := eqToIso hG.symm
  have h := (Point.continuous_map e.hom).comp
    ((ComplexPoint.continuous_affineSpecEquiv_symm A).comp hf)
  refine h.congr ?_
  intro t
  apply Over.OverMorphism.ext
  let p := ClosedPointAction.pointsEquiv.symm t
  change Spec.map (CommRingCat.ofHom (f t).toRingHom) ≫ e.hom.left = p.left
  let E := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := ℂ) (A := ℂ) G
  have he : E (ClosedPointAction.baseIso.hom ≫ p) = ClosedPointAction.firstStage p := rfl
  have hp := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
    G (ClosedPointAction.baseIso.hom ≫ p)
  rw [he, Over.comp_left,
    show ClosedPointAction.baseIso.hom.left = 𝟙 S from rfl] at hp
  let left : S ⟶ (Grp.X T).left := p.left
  change (𝟙 S ≫ left) ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G) =
    Spec.map (CommRingCat.ofHom (f t).toRingHom) at hp
  rw [Category.id_comp] at hp
  have heLeft : e.hom.left =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ G).symm := by
    change (Over.forget S).map (eqToHom hG.symm) = _
    rw [eqToHom_map]
  rw [heLeft, ← hp, Category.assoc]
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id, left]



end HodgeAtoms
