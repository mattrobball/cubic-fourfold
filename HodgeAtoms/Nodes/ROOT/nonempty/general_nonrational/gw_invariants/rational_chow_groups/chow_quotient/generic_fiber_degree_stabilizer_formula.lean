module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_compatible_diagram
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_coarse_tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_stabilizer_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a finite representable proper morphism `q : W ⟶ V` of equal-dimensional integral closed
substacks of separated finite-type Deligne-Mumford stacks over `Spec K`, with field points of `W`
mapping densely onto the points of `V`, with coarse function-field degree `d` (finite, via the
selected coarse spaces and compatible dense affine opens), the finite fibre degree over a field
point at the generic point of `V` satisfies `deg · e(W) = d · e(V)`. -/
@[blueprint "stack_generic_fiber_degree_stabilizer_formula"]
theorem genericFiberDegree_mul_stabilizer {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hdim : W.dimension = V.dimension)
    (hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      q.left)
    (d : ℕ) (hd : HasCoarseDegree W V q d)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ) :
    finitePointFiberDegree q.left rV * genericStabilizerOrder S W =
      d * genericStabilizerOrder X V := by
  obtain ⟨U_W, U_V, A, B, h, sW, sV, g,
      hUW, hUV, hA, hB, hdh, hdsW, hdsV, hdg, hcomm, hfinite, hfinAB, hpos,
      ⟨f, jA, jB, hcoarseWitness, aW, aV, haV, hcart, hcoW, hcoV⟩, hT⟩ :=
    genericFibreCompatibleDiagram_exists W V q hq hdense hdim hfin d hd
  obtain ⟨T, R, eT, p, hFiber, hFiberFinite⟩ := hT F rV hgen
  obtain ⟨hdeg, hddeg⟩ := genericFibreDegEqualsSchemeDegree W V q hq hdense hdim hfin d hd
    F rV hgen U_W U_V A B h sW sV g hUW hUV hA hB hdh hdsW hdsV hdg hcomm
    hfinite f jA jB hcoarseWitness aW aV haV hcart hcoW hcoV
  have htower := genericFibreCoarseTower U_W A B sW g hA hB hdsW hdg hfinAB
  have hstab := genericFibreStabilizerProduct W V q hdense U_W U_V A B h sW sV aW aV haV hcart
    jA jB hcoarseWitness.2.2.2.2.2.2.1 hcoarseWitness.2.2.2.2.2.2.2.2.1 hcoW hcoV
    hUW hUV hA hB hdsW hdsV
  rw [hcomm] at hdeg
  have key :
      (finitePointFiberDegree q.left rV * genericStabilizerOrder S W) *
        (letI : Algebra B.functionField
                ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
                ((Scheme.ΓSpecIso B.functionField).inv ≫
                  (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
          Module.finrank B.functionField
            ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) =
      (d * genericStabilizerOrder X V) *
        (letI : Algebra B.functionField
                ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
                ((Scheme.ΓSpecIso B.functionField).inv ≫
                  (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
          Module.finrank B.functionField
            ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) := by
    calc (finitePointFiberDegree q.left rV * genericStabilizerOrder S W) *
          (letI : Algebra B.functionField
                  ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
                  ((Scheme.ΓSpecIso B.functionField).inv ≫
                    (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
            Module.finrank B.functionField
              ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)))
        = (letI : Algebra B.functionField
                  ((Limits.pullback (sW ≫ g) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
                  ((Scheme.ΓSpecIso B.functionField).inv ≫
                    (Limits.pullback.snd (sW ≫ g) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
            Module.finrank B.functionField
              ((Limits.pullback (sW ≫ g) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) *
            genericStabilizerOrder S W := by
          rw [hdeg]; ring
      _ = (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
            Module.finrank B.functionField A.functionField) *
            ((letI : Algebra A.functionField
                    ((Limits.pullback (sW) (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
                    ((Scheme.ΓSpecIso A.functionField).inv ≫
                      (Limits.pullback.snd (sW) (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
              Module.finrank A.functionField
                ((Limits.pullback (sW) (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) *
              genericStabilizerOrder S W) := by
          rw [htower]; ring
      _ = (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
            Module.finrank B.functionField A.functionField) *
            ((letI : Algebra B.functionField
                    ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
                    ((Scheme.ΓSpecIso B.functionField).inv ≫
                      (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
              Module.finrank B.functionField
                ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) *
              genericStabilizerOrder X V) := by
          rw [hstab]
      _ = (d * genericStabilizerOrder X V) *
            (letI : Algebra B.functionField
                    ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
                    ((Scheme.ΓSpecIso B.functionField).inv ≫
                      (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
              Module.finrank B.functionField
                ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) := by
          rw [← hddeg]; ring
  exact Nat.eq_of_mul_eq_mul_right hpos key

end HodgeAtoms.Stack
