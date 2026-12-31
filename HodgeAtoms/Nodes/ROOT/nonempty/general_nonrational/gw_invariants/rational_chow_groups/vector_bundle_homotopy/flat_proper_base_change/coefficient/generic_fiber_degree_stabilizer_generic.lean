module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_compatible_diagram_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fiber_deg_eq_scheme_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_coarse_tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_stabilizer_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Generic-point-only form of `genericFiberDegree_mul_stabilizer`: no finite
representability of `q` after every base change is assumed, only that the finite
point fibre degree at the generic field point `rV` is nonzero (equivalently the
generic fibre has a finite scheme representation). The existing theorem needs
representability by finite morphisms after every scheme base change, which is
false for proper `q` in general: for the blow-up of `A^2` at `0`, with `g = id`,
`Z = X`, `T = Y`, the map `q_Z` is the blow-up, not finite representable, yet the
formula holds at the generic point (degree `1`, both stabilizer orders `1`,
coarse degree `1`). Tested also on the identity `q = id` of `B mu_2`
(degree `1`, stabilizers `2`, coarse degree `1`: `1 * 2 = 1 * 2`). -/
@[blueprint "generic_fiber_degree_stabilizer_generic"]
theorem genericFiberDegree_mul_stabilizer_at_genericPoint {K : Type u} [Field K]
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
    (d : ℕ) (hd : HasCoarseDegree W V q d)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack (Spec (CommRingCat.of F)) rV
        (IsLocalRing.closedPoint F)) Set.univ)
    (hne : finitePointFiberDegree q.left rV ≠ 0) :
    finitePointFiberDegree q.left rV * genericStabilizerOrder S W =
      d * genericStabilizerOrder X V := by
  classical
  have hgen' : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} =
      Set.univ := hgen
  obtain ⟨R, T, e, hfinrep, -⟩ :=
    exists_nonempty_finite_fiber_of_ne_zero q.left rV hne
  obtain ⟨U_W, U_V, A, B, h, sW, sV, g,
      hUW, hUV, hA, hB, hdh, hdsW, hdsV, hdg, hcomm, hfinite, hfinAB, hpos, hFiberData⟩ :=
    genericFibreCompatibleDiagram_generic_exists W V q hq hdense hdim d hd F rV hgen'
      ⟨R, T, e, hfinrep⟩
  rcases hFiberData with
    ⟨T', R', eT, p, hFiber, hFiberFinite, f, jA, jB, hcoarseWitness,
      aW, aV, haV, hcart, hcoW, hcoV⟩
  obtain ⟨hdeg, hddeg⟩ := genericFibreDegEqualsSchemeDegree_generic W V q hq hdense hdim d hd
    F rV hgen' U_W U_V A B h sW sV g hUW hUV hA hB hdh hdsW hdsV hdg hcomm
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
