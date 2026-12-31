module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_chart_of_coarse_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_pullback_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_coarse_witness_preimage

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Compatible diagram for the degree formula: reduced, possibly disconnected étale charts
`U_W`, `U_V` of `W`, `V` (with `U_W` the 2-fibre product of `q` and the chart of `V`) and
integral coarse opens `A`, `B` with `h ≫ sV = sW ≫ g`, `h` finite, and `sV` of positive generic
rank: the dimension over `K(B)` of the global functions on the generic fibre of `sV`. -/
@[blueprint "stack_generic_fiber_compatible_diagram"]
theorem genericFibreCompatibleDiagram_exists {K : Type u} [Field K]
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
    (d : ℕ) (hd : HasCoarseDegree W V q d) :
    ∃ (U_W U_V A B : Scheme.{u})
      (h : U_W ⟶ U_V) (sW : U_W ⟶ A) (sV : U_V ⟶ B) (g : A ⟶ B)
      (_ : AlgebraicGeometry.IsReduced U_W) (_ : AlgebraicGeometry.IsReduced U_V) (_ : AlgebraicGeometry.IsIntegral A) (_ : AlgebraicGeometry.IsIntegral B)
      (_ : IsDominant h) (_ : IsDominant sW) (_ : IsDominant sV) (_ : IsDominant g),
      h ≫ sV = sW ≫ g ∧ IsFinite h ∧
      (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.Finite B.functionField A.functionField) ∧
      0 < (letI : Algebra B.functionField
              ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
              ((Scheme.ΓSpecIso B.functionField).inv ≫
                (Limits.pullback.snd (sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) ∧
      (∃ (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
          (selectedCoarseDenseAffineOpen X V).1)
        (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
        (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj),
        (DenseRange (Points.map f.left.hom) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
            ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
              (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
            (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)) ∧
          IsAffine A ∧ Nonempty A ∧ IsAffine B ∧ Nonempty B ∧
          (@IsOpenImmersion).presheaf jA ∧ DenseRange (Points.map jA) ∧
          (@IsOpenImmersion).presheaf jB ∧ DenseRange (Points.map jB) ∧
          yoneda.map g ≫ jB = jA ≫ f.left.hom ∧
          (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
            Module.finrank B.functionField A.functionField = d)) ∧
        ∃ (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
          (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) aV ∧
          IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)))) ∧
      ∀ (F : Type u) [Field F]
        (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
        (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ),
        ∃ (T : Scheme.{u}) (R : SpaceRep q.left rV)
          (eT : yoneda.obj T ≅ R.space) (p : T ⟶ Spec (CommRingCat.of F)),
          yoneda.map p = eT.hom ≫ R.toBase ∧
            IsFinite (yoneda.preimage (eT.hom ≫ R.toBase)) := by
  obtain ⟨A, B, g, hAint, hBint, hgdom, f, jA, jB, hfdense, hmodq, hAaff, hAne, hBaff, hBne,
    hjAopen, hjAdense, hjBopen, hjBdense, hsq, hdeg, hpre⟩ :=
    genericFibreCoarseWitnessPreimage W V q hq hdense hdim hfin d hd
  haveI : AlgebraicGeometry.IsIntegral A := hAint
  haveI : AlgebraicGeometry.IsIntegral B := hBint
  haveI : IsDominant g := hgdom
  have hT : ∀ (F : Type u) [Field F]
      (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
      (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ),
      ∃ (T : Scheme.{u}) (R : SpaceRep q.left rV)
        (eT : yoneda.obj T ≅ R.space) (p : T ⟶ Spec (CommRingCat.of F)),
        yoneda.map p = eT.hom ≫ R.toBase ∧
          IsFinite (yoneda.preimage (eT.hom ≫ R.toBase)) := by
    intro F _ rV _
    obtain ⟨-, -, hrep⟩ := (isRepresentableWith_iff q.left).mp hfin
    obtain ⟨R, hR⟩ := hrep (Spec (CommRingCat.of F)) rV
    obtain ⟨T, eT, hTfin⟩ := hR
    exact ⟨T, R, eT, yoneda.preimage (eT.hom ≫ R.toBase), yoneda.map_preimage _, hTfin⟩
  obtain ⟨U_V, aV, sV, hUVred, hsVdom, haVet, hsVrank, hmodV⟩ :=
    genericFibreChart_of_coarse_open V B jB hjBopen hjBdense
  haveI : AlgebraicGeometry.IsReduced U_V := hUVred
  haveI : IsDominant sV := hsVdom
  obtain ⟨U_W, h, sW, aW, hUWred, hdom, hhfin, hsWdom, hfinFF, hcomm, hcart, hmodW⟩ :=
    genericFibrePullbackChart W V q hq hdense hdim hfin A B g f jA jB hjAopen hjAdense hjBopen
      hjBdense hsq hmodq hpre U_V aV haVet sV hmodV
  have hmid : ∃ (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
        (selectedCoarseDenseAffineOpen X V).1)
      (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
      (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj),
      (DenseRange (Points.map f.left.hom) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
          (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)) ∧
        IsAffine A ∧ Nonempty A ∧ IsAffine B ∧ Nonempty B ∧
        (@IsOpenImmersion).presheaf jA ∧ DenseRange (Points.map jA) ∧
        (@IsOpenImmersion).presheaf jB ∧ DenseRange (Points.map jB) ∧
        yoneda.map g ≫ jB = jA ≫ f.left.hom ∧
        (letI : Algebra B.functionField A.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
          Module.finrank B.functionField A.functionField = d)) ∧
      ∃ (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
        (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) aV ∧
        IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))) :=
    ⟨f, jA, jB, ⟨hfdense, hmodq, hAaff, hAne, hBaff, hBne, hjAopen, hjAdense, hjBopen,
      hjBdense, hsq, hdeg⟩, ⟨aW, aV, haVet, hcart, hmodW, hmodV⟩⟩
  refine ⟨U_W, U_V, A, B, h, sW, sV, g, hUWred, hUVred, hAint, hBint, hdom, hsWdom, hsVdom,
    hgdom, ?_⟩
  exact And.intro hcomm (And.intro hhfin (And.intro hfinFF
    (And.intro hsVrank (And.intro hmid hT))))

end HodgeAtoms.Stack
