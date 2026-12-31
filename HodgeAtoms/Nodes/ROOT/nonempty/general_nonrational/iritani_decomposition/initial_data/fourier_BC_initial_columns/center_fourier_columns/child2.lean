module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import Mathlib.Topology.Algebra.Group.Units

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- For every smooth connected projective complex variety `X`, smooth connected closed subvariety
`Z ⊂ X` of codimension `r ≥ 2`, homogeneous `ℂ`-bases `{φ_{X,i}}` of `H*(X(ℂ); ℂ)` and `{φ_{Z,m}}`
of `H*(Z(ℂ); ℂ)` containing the unit classes, exceptional index `0 ≤ l ≤ r - 2`, and center basis
index `m`, the actual finite-slice column `c_{l,m}` satisfies
`i_Z^* c_{l,m} = (-1)^l λ^(l+1) φ_{Z,m}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.child2"]
theorem centerFourierColumns_child2
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    let hZ : ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
        Point.continuousMap g.centerComponent (t • z) =
          t • Point.continuousMap g.centerComponent z :=
      masterFixedInclusion_equivariant g coprod.inr (iF := g.centerComponent) (by simp)
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    ∀ (q : ℕ) (l : Fin (r - 1)) (m : ιZ q),
      let k := 2 * l.val + q + 2
      let B := borelApproximation (ComplexPoint Z[X,I]) k
      let lambda : Hℂ B 2 :=
        pull (TopCat.ofHom (finiteModelProjectiveProjection (ComplexPoint Z[X,I]) k)) 2
          (weightOneChernClass k)
      let phi : Hℂ B q :=
        pull (finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) k) q (bZ q m)
      let lambdaPower := (singularCohomologyCupPower B lambda).val (l.val + 1)
      let expected := B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q k (by omega)
        lambdaPower phi
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ k).hom
          (c.2.1 q l m) = ((-1 : ℂ) ^ l.val) • expected :=
  exceptionalFixedPointRestriction X hX I r hr hcodim g h bX bZ hUnitX hUnitZ

end HodgeAtoms
