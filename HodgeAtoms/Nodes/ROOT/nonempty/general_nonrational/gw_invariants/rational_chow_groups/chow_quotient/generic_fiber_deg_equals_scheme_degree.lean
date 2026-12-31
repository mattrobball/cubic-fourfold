module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.chart_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.global_sections_rank

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Over the generic point of `B`, the chart `h`, being the base change of `q` along the étale
chart `aV`, is finite locally free of rank the finite fibre degree of `q` at the generic point
`rV`, so the generic rank of `h ≫ sV` is that degree times the generic rank of `sV`; the
displayed coarse witness identifies `g` as the map defining the coarse degree. -/
@[blueprint "stack_generic_fiber_deg_equals_scheme_degree"]
theorem genericFibreDegEqualsSchemeDegree {K : Type u} [Field K]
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
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sW : U_W ⟶ A) (sV : U_V ⟶ B) (g : A ⟶ B)
    (hUW : AlgebraicGeometry.IsReduced U_W) (hUV : AlgebraicGeometry.IsReduced U_V) (hA : AlgebraicGeometry.IsIntegral A) (hB : AlgebraicGeometry.IsIntegral B)
    (hdh : IsDominant h) (hdsW : IsDominant sW) (hdsV : IsDominant sV)
    (hdg : IsDominant g)
    (hcomm : h ≫ sV = sW ≫ g)
    (hfinite : IsFinite h)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hcoarseWitness :
      DenseRange (Points.map f.left.hom) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
        (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)) ∧
      IsAffine A ∧ Nonempty A ∧ IsAffine B ∧ Nonempty B ∧
      (@IsOpenImmersion).presheaf jA ∧ DenseRange (Points.map jA) ∧
      (@IsOpenImmersion).presheaf jB ∧ DenseRange (Points.map jB) ∧
      yoneda.map g ≫ jB = jA ≫ f.left.hom ∧
      (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.finrank B.functionField A.functionField = d))
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (hcoW : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))))
    (hcoV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)))) :
    (letI : Algebra B.functionField
            ((Limits.pullback (h ≫ sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd (h ≫ sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
      Module.finrank B.functionField
        ((Limits.pullback (h ≫ sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) =
      finitePointFiberDegree q.left rV *
      (letI : Algebra B.functionField
              ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) ∧
    d = (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
          Module.finrank B.functionField A.functionField) := by
  refine ⟨?_, hcoarseWitness.2.2.2.2.2.2.2.2.2.2.2.symm⟩
  rcases hcoarseWitness with
    ⟨_, _, _, _, _, _, _, _, hjB, hdjB, _, _⟩
  let t := B.fromSpecStalk (genericPoint B)
  let k : Limits.pullback (h ≫ sV) t ⟶ Limits.pullback sV t :=
    Limits.pullback.lift
      (Limits.pullback.fst (h ≫ sV) t ≫ h)
      (Limits.pullback.snd (h ≫ sV) t)
      (by simp only [Category.assoc, Limits.pullback.condition])
  obtain ⟨hkfinite, hkflat, hkdom, hred, hlqf, hrank⟩ :=
    genericCoarseChart_finite_fiber_rank W V q F rV hgen U_W U_V B h sV
      hUV hB hdh hfinite jB hjB hdjB aW aV haV hcart hcoV
  letI : IsFinite k := hkfinite
  letI : Flat k := hkflat
  letI : IsDominant k := hkdom
  letI : AlgebraicGeometry.IsReduced (Limits.pullback sV t) := hred
  letI : LocallyQuasiFinite (Limits.pullback.snd sV t) := hlqf
  exact HodgeAtoms.finiteFlat_globalSections_rank k (Limits.pullback.snd sV t)
    (Limits.pullback.snd (h ≫ sV) t) (by simp [k]) hrank

end HodgeAtoms.Stack
