module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.evaluation_law
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.coinduced_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.derived_linearization.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.evaluation_form

/-!
# Coinduced modules and the evaluation of derived coinduction on homology
-/

public section

open CategoryTheory Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

section General

local notation "cochain" => ComplexShape.up ℤ
local notation "Hh(" X ", " n ")" => DerivedCategory.homologyFunctor (DifferentialStackModules X) n
local notation "fac(" X ", " n ")" =>
  DerivedCategory.homologyFunctorFactors (DifferentialStackModules X) n
local notation "Lp(" p ", " hX ", " hU ")" => dmStackDerivedPullback p hX hU
local notation "Mp(" p ", " hX ", " hU ")" => dmModulePullback p hX hU

variable {X U : StackInGroupoids.{u}} {p a : StackInGroupoids.Hom U X} {hX : IsDeligneMumford X}
  {hU : IsDeligneMumford U}
local notation "R(" p ", " hX ", " hU ")" =>
  moduleDirectImage (inducedEtaleRingedToposMorphism p hX hU)

/-- Let `J` be the complex with terms `p_* a^* Dⁿ`. The map on homology induced by the counits recovers
the map on homology induced by a derived map `k` from the map `h` to `J` which is adjoint to `k`. -/
theorem coinduced_evaluation_on_homology [Mp(p, hX, hU).Additive] [Mp(a, hX, hU).Additive]
    [Mp(p, hX, hU).PreservesHomology] [Mp(a, hX, hU).PreservesHomology] [R(p, hX, hU).Additive]
    {n : ℤ} {D : CochainComplex (DifferentialStackModules X) ℤ}
    [IsIso (dmPullbackCochain a hX hU D)] {K : DerivedCategory (DifferentialStackModules X)}
    (e : DerivedCategory.Q.obj D ≅ K) (k : Lp(p, hX, hU).obj K ⟶ Lp(a, hX, hU).obj K)
    (h : K ⟶ DerivedCategory.Q.obj ((R(p, hX, hU).mapHomologicalComplex cochain).obj
      ((Mp(a, hX, hU).mapHomologicalComplex cochain).obj D)))
    (ht : Lp(p, hX, hU).map h ≫ dmPullbackCochain p hX hU _ ≫ DerivedCategory.Q.map
        (((dmModulePullbackAdj p hX hU).mapHomologicalComplex cochain).counit.app
          ((Mp(a, hX, hU).mapHomologicalComplex cochain).obj D)) =
      k ≫ Lp(a, hX, hU).map e.inv ≫ dmPullbackCochain a hX hU D)
    {ev : Mp(p, hX, hU).obj (((R(p, hX, hU).mapHomologicalComplex cochain).obj
        ((Mp(a, hX, hU).mapHomologicalComplex cochain).obj D)).homology n) ⟶
      Mp(a, hX, hU).obj (D.homology n)}
    (hev : IsInducedOnHomology Mp(p, hX, hU) Mp(a, hX, hU) _ D n
      (by exact (dmModulePullbackAdj p hX hU).counit.app (Mp(a, hX, hU).obj (D.X n))) ev)
    (y : Mp(p, hX, hU).obj (Hh(X, n).obj K) ⟶ Mp(a, hX, hU).obj (Hh(X, n).obj K))
    (hy : IsInducedCohomologyLinearization p a hX hU K k n y) :
    Mp(p, hX, hU).map (Hh(X, n).map h) ≫ (Mp(p, hX, hU).map (fac(X, n).hom.app _) ≫ ev) ≫
      Mp(a, hX, hU).map (fac(X, n).inv.app D ≫ Hh(X, n).map e.hom) = y := by
  refine evaluation_on_homology e k h _ ht ?_ y hy
  rw [Adjunction.mapHomologicalComplex_counit_app_f]
  exact hev

end General

/-- A map which presents a module as coinduced, is equivariant for a linearization of it, and recovers
`y` along `h`, makes `h` a coinduction evaluation. -/
theorem isCoinductionEvaluation_of_action {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hT : IsDeligneMumford (tripDom (G := G) toBase)) {Y Z : DifferentialStackModules X}
    (y : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).obj Y ≅
      (dmModulePullback a.smul hX hG).obj Y)
    (x : DmStackModuleLinearization S G hX a hG hT Z) (h : Y ⟶ Z)
    (ev : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).obj Z ⟶
      (dmModulePullback a.smul hX hG).obj Y)
    (h₁ : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG).map h ≫
      ev = y.hom)
    (h₂ : IsActionTranslation hX a hG hT x.lin.hom ev)
    (h₃ : IsActionCoinducedEvaluation hX a hG hT ev) :
    IsCoinductionEvaluation
      (P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) hX hG)
      (A := dmModulePullback a.smul hX hG) (M := dmModulePullback a.mulWhisker hG hT)
      (Q := dmModulePullback a.faceDrop hG hT)
      (B := dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hG hT)
      (dmModulePullbackSquare hT hG hG hX a.mulWhisker
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.faceDrop
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩)
        (a.mulWhisker_snd.trans a.faceDrop_snd.symm)).symm
      (dmModulePullbackSquare hT hG hG hX (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
        (groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩) a.faceDrop a.smul
        (equivariantLinearization_hbq S G a)).symm
      (dmModulePullbackSquare hT hG hG hX a.mulWhisker a.smul
        (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) a.smul a.mul_smul) y x.lin h :=
  isCoinductionEvaluation_of_homTo hX hG hT (actionFaces_proj a) (actionFaces_mid a)
    (actionFaces_smul a) y x.lin h ev h₁ ((isActionTranslation_iff hX a hG hT _ _).mp h₂)
    (h₃.face Y).1

end HodgeAtoms
