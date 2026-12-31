module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterNormalChernClasses_exists_unique
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.center_clause_conditional
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.center_relation_coeff
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.u_expansion_factor
import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- **Clause 5 of the support restrictions from a pure-degree expansion, the relation on
`D = ℙ(N_{Z/X})`, and the normalization `u_0 = 1`.** This is the algebraic assembly of
`master_borel_support_restrictions`: the two remaining geometric statements are the relation
`hrel` (through `center_relation_coeff_eq_mul`) and the normalization `hnorm`. -/
theorem masterBorelSupportGysin_snd_snd_restriction_eq_e_mul_of_relation_and_norm
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) :
    let W := W[X,I]
    let Xt := Bl[X,I]
    let Z := Z[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    letI : MulAction ℂˣ (ComplexPoint Xt) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let cChern := (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose
    let e := ∑ a : Fin (r + 1),
      ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl) (cChern a) *
        (-borelLambda (ComplexPoint Z) ℂ) ^ (r - a.val)
    let U := (masterBorelRestriction (R := ℂ) X I g
      ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
        (1 : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ))).2.1
    ∀ (u : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Z[X,I]) ℂ),
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint Z[X,I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
        u i = DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Z[X,I])).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α) →
      U = ∑ i : Fin (r + 1),
        ordinaryToBorelCohomology (ComplexPoint Z[X,I]) (fun _ _ => rfl) (u i) *
          (-borelLambda (ComplexPoint Z[X,I]) ℂ) ^ (r - i.val) →
      (∑ i : Fin (r + 1),
        ordinaryCohomologyPullback ℂ (Point.continuousMap (masterExceptionalProj X I)) (u i) *
          (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint
            (Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)))).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalHyperplaneClass X I g)) ^ (r - i.val) = 0) →
      u 0 = 1 →
      ∀ c : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ,
        (masterBorelRestriction (R := ℂ) X I g
          ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2 c)).2.1 = e * c := by
  dsimp only
  intro u hdeg hU hrel hnorm c
  let W := W[X,I]
  let Xt := Bl[X,I]
  let Z := Z[X,I]
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  letI : MulAction ℂˣ (ComplexPoint Xt) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Xt))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Xt)
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let cChern := (masterNormalChernClasses_exists_unique X I r hr hcodim g).exists.choose
  let e := ∑ a : Fin (r + 1),
    ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl) (cChern a) *
      (-borelLambda (ComplexPoint Z) ℂ) ^ (r - a.val)
  let U := (masterBorelRestriction (R := ℂ) X I g
    ((masterBorelSupportGysin (R := ℂ) X I r hr hcodim g).2.2
      (1 : BorelCohomologyRing (ComplexPoint Z[X,I]) ℂ))).2.1
  have hB : ∀ i : Fin (r + 1), u i = u 0 * cChern i :=
    center_relation_coeff_eq_mul X I r hr hcodim g u hdeg hrel
  have hUe : U = e := by
    have h := ordinaryToBorelCohomology_u_expansion_factor (ComplexPoint Z) (fun _ _ => rfl) r
      u cChern hB U hU
    rw [hnorm, map_one, one_mul] at h
    exact h
  exact masterBorelSupportGysin_snd_snd_restriction_eq_e_mul_of_one X I r hr hcodim g hUe c

end HodgeAtoms
