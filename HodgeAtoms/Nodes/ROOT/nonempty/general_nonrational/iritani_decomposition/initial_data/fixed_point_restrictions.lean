module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterFixedInclusion_equivariant
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.base_fixed_point_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum

namespace HodgeAtoms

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

/-- For every smooth connected projective complex variety `X` and smooth connected
closed `Z ⊂ X` of codimension `r ≥ 2`, the fixed-point restrictions of the slice
classes `c_i`, `c_{l,m}` along the actual `T`-fixed inclusion `i_Z : Z → W` are
`i_Z^* c_i = ι^* φ_{X,i}` and `i_Z^* c_{l,m} = (-1)^l λ^{l+1} φ_{Z,m}`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions"]
theorem fixedPointRestrictions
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
    let inclZ : Z[X,I] ⟶ X := Over.homMk I.subschemeι rfl
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    (∀ (q : ℕ) (i : ιX q),
      (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap g.centerComponent) hZ q).hom
        (c.1 q i) =
        pull (finiteModelProjection (ComplexPoint Z[X,I]) (fun _ _ => rfl) q) q
          (pull (TopCat.ofHom (Point.continuousMap inclZ)) q (bX q i))) ∧
    (∀ q (l : Fin (r - 1)) (m : ιZ q),
      let k := 2 * l.val + q + 2
      let Center := ComplexPoint Z[X,I]
      let fixedPointProperty :
          ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
            t • Point.map g.centerComponent z = Point.map g.centerComponent z := by
        intro t z
        let incl : Z[X,I] ⟶ (X ⨿ Over.mk ((I).blowUpπ ≫ (X).hom)) ⨿ Z[X,I] := coprod.inr
        let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
        have hclosed : IsClosedImmersion components.left := g.fixed_closed
        have hmono : Mono components := Over.mono_of_mono_left components
        have hincl : incl ≫ components = g.centerComponent := by
          simp [incl, components]
        have hfixed := (g.fixed_universal (Z[X,I]) g.centerComponent).mpr
          ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
        change (Grp.X T ◁ g.centerComponent) ≫
            ModObj.smul (M := Grp.X T) (X := W[X,I]) =
          snd (Grp.X T) (Z[X,I]) ≫ g.centerComponent at hfixed
        change lift (ClosedPointAction.pointsEquiv.symm t)
            (z ≫ g.centerComponent) ≫
              ModObj.smul (M := Grp.X T) (X := W[X,I]) = z ≫ g.centerComponent
        simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
          congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) z ≫ f) hfixed
      letI : MulAction ℂˣ Center :=
        { smul := fun _ z => z, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
      letI : ContinuousSMul ℂˣ Center := ⟨continuous_snd⟩
      let fixedMap := Point.continuousMap g.centerComponent
      let fixedMapEquivariant :
          ∀ (t : ℂˣ) (z : ComplexPoint Z[X,I]),
            fixedMap (t • z) = t • fixedMap z := by
        intro t z
        change Point.map g.centerComponent z = t • Point.map g.centerComponent z
        exact (fixedPointProperty t z).symm
      let B := HodgeAtoms.borelApproximation Center k
      let htriv : ∀ (t : ℂˣ) (z : Center), t • z = z := fun _ _ => rfl
      let pCenter := HodgeAtoms.finiteModelProjection Center htriv k
      let pProjective := HodgeAtoms.finiteModelProjectiveProjection Center k
      let lambda : Hℂ B 2 :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom pProjective) 2).hom
          (HodgeAtoms.weightOneChernClass k)
      let phi : Hℂ B q :=
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) pCenter q).hom (bZ q m)
      let lambdaPower := (HodgeAtoms.singularCohomologyCupPower B lambda).val (l.val + 1)
      let expected := B.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l.val + 1)) q k (by omega)
        lambdaPower phi
      ConcreteCategory.hom
          (borelRestriction (ModuleCat.of ℂ ℂ) fixedMap fixedMapEquivariant k)
          (c.2.1 q l m) = ((-1 : ℂ) ^ l.val) • expected) := by
  let : ModObj (Grp.X T) W[X,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X,I]) := complexPoint_continuousSMul W[X,I]
  let : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  let : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  intro hZ inclZ c
  refine ⟨?_, ?_⟩
  · exact baseFixedPointRestriction X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
  · exact exceptionalFixedPointRestriction X hX I r hr hcodim g h bX bZ hUnitX hUnitZ

end HodgeAtoms
