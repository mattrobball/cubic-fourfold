module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_chart_rank_mul_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_coarse_tower
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_function_field_of_finite_generic_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_rank_eq_finrank_function_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finrank_eq_generic_rank_at_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_generic_rank_rho_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Degree and rank identities for a finite flat atlas pullback chart:
given schemes `H`, `U_W`, `U_V` with a finite flat `h : U_W ⟶ U_V`, a
dominant `ρ : U_W ⟶ H` exhibiting `U_W` as the 2-fibre product of
`aH ≫ q` and a representable étale chart `aV : U_V ⟶ V`, coarse
factorisations of `aH`, of `aW = ρ ≫ aH` and of `aV` through dense
opens `A`, `B` of the selected coarse spaces with `h ≫ sV = sW ≫ g`,
`ρ ≫ sU = sW`, `g : A ⟶ B` of function-field finrank `d`, and generic
points of the charts mapping to the generic points of `W` and `V`,
there are positive integers `e`, `eV` and `m` with `e = m * eV` such
that the finite fibre degree of `aW` at every generic field-valued
point of `W` is `e`, that of `aV` at every generic field-valued point
of `V` is `eV`, that of `aH` at every generic field-valued point of
`W` is `m`, and the finrank of `h` at every generic point of `U_V` is
`e * d * stab(V) / (eV * stab(W))` in the rationals. Step of
`flatProperFiniteFlatAtlasChartOverImage`: constancy and positivity
come from `genericChart_rank_mul_stabilizer` applied to the three
charts (the generic ranks of `sU`, `sW`, `sV` do not depend on the
point), multiplicativity of generic ranks in the tower
`U_W ⟶ H ⟶ A` together with the 2-Cartesian transport of finite
point fibre degrees gives `e = m * eV`, and the tower identity for
`h ≫ sV = sW ≫ g` gives the finrank formula. -/
@[blueprint "atlas_chart_degree_rank"]
theorem atlasChartDegreeRank {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (q : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (A B : Scheme.{u}) (g : A ⟶ B)
    (hA : AlgebraicGeometry.IsIntegral A) (hB : AlgebraicGeometry.IsIntegral B) (hdg : IsDominant g)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen Y V).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjAdense : DenseRange (Points.map jA))
    (hjBdense : DenseRange (Points.map jB))
    (d : ℕ)
    (hdeq : (letI : Algebra B.functionField A.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.finrank B.functionField A.functionField) = d)
    (hfinAB : (letI : Algebra B.functionField A.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.Finite B.functionField A.functionField))
    (H U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) [IsFinite h] [Flat h] (ρ : U_W ⟶ H)
    (sU : H ⟶ A) (sW : U_W ⟶ A) (sV : U_V ⟶ B)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hHint : AlgebraicGeometry.IsIntegral H) (hredUW : AlgebraicGeometry.IsReduced U_W) (hintUV : AlgebraicGeometry.IsIntegral U_V)
    (hdρ : IsDominant ρ) (hdh : IsDominant h) (hdsU : IsDominant sU)
    (hdsW : IsDominant sW) (hdsV : IsDominant sV)
    (hfinAH : (letI : Algebra A.functionField H.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
      Module.Finite A.functionField H.functionField))
    (hcomm : h ≫ sV = sW ≫ g) (hρsU : ρ ≫ sU = sW)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (haW : IsRepresentableWith (HoldsViaSome @Etale)
      ((HodgeAtoms.schemeStackMap ρ).vcomp aH))
    (hcart : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ)
      (HodgeAtoms.schemeStackMap h) (aH.vcomp q.left) aV)
    (hcoarseH : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aH.vcomp (selectedCoarseDenseAffineOpen X W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sU ≫ jA))))
    (hcoarseW : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
        (selectedCoarseDenseAffineOpen X W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))))
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen Y V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η))
    (hgenW : ∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
      IsSubstackGenericPointImage X.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
          (((HodgeAtoms.schemeStackMap ρ).vcomp aH).vcomp
            (W.W.inclusionOver X).left) η)) :
    ∃ (e eV m : ℕ),
      0 < e ∧ 0 < eV ∧ 0 < m ∧ e = m * eV ∧
      (∀ (F' : Type u) [Field F']
        (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.W.toStack),
        closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
        finitePointFiberDegree ((HodgeAtoms.schemeStackMap ρ).vcomp aH) t = e) ∧
      (∀ (F' : Type u) [Field F']
        (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) V.W.toStack),
        closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
        finitePointFiberDegree aV t = eV) ∧
      (∀ η : U_V, η ∈ genericPoints U_V →
        (h.finrank η : ℚ) = (e : ℚ) * (d : ℚ) * (genericStabilizerOrder Y V : ℚ) /
          ((eV : ℚ) * (genericStabilizerOrder X W : ℚ))) ∧
      (∀ (F' : Type u) [Field F']
        (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.W.toStack),
        closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
        finitePointFiberDegree aH t = m) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral A := hA
  haveI : AlgebraicGeometry.IsIntegral B := hB
  haveI : AlgebraicGeometry.IsIntegral H := hHint
  haveI : AlgebraicGeometry.IsIntegral U_V := hintUV
  haveI : AlgebraicGeometry.IsReduced U_W := hredUW
  haveI : IsDominant g := hdg
  haveI : IsDominant ρ := hdρ
  haveI : IsDominant h := hdh
  haveI : IsDominant sU := hdsU
  haveI : IsDominant sW := hdsW
  haveI : IsDominant sV := hdsV
  have hdegH : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aH t =
        (letI : Algebra A.functionField
            ((Limits.pullback sU (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso A.functionField).inv ≫
              (Limits.pullback.snd sU (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
          Module.finrank A.functionField
            ((Limits.pullback sU (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) *
          genericStabilizerOrder X W := by
    intro F' _ t ht
    exact (genericChart_rank_mul_stabilizer W H A sU aH haH jA hjA hjAdense hcoarseH
      (by infer_instance) hA hdsU F' t ht).symm
  have hdegW : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree ((HodgeAtoms.schemeStackMap ρ).vcomp aH) t =
        (letI : Algebra A.functionField
            ((Limits.pullback sW (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso A.functionField).inv ≫
              (Limits.pullback.snd sW (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
          Module.finrank A.functionField
            ((Limits.pullback sW (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) *
          genericStabilizerOrder X W := by
    intro F' _ t ht
    exact (genericChart_rank_mul_stabilizer W U_W A sW
      ((HodgeAtoms.schemeStackMap ρ).vcomp aH) haW jA hjA hjAdense hcoarseW
      hredUW hA hdsW F' t ht).symm
  have hdegV : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) V.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aV t =
        (letI : Algebra B.functionField
            ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
          Module.finrank B.functionField
            ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) *
          genericStabilizerOrder Y V := by
    intro F' _ t ht
    exact (genericChart_rank_mul_stabilizer V U_V B sV aV haV jB hjB hjBdense hcoarseV
      (by infer_instance) hB hdsV F' t ht).symm
  have htowρ :
      (letI : Algebra A.functionField
          ((Limits.pullback sW (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso A.functionField).inv ≫
            (Limits.pullback.snd sW (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
        Module.finrank A.functionField
          ((Limits.pullback sW (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) =
      (letI : Algebra H.functionField
          ((Limits.pullback ρ (H.fromSpecStalk (genericPoint H))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso H.functionField).inv ≫
            (Limits.pullback.snd ρ (H.fromSpecStalk (genericPoint H))).appTop).hom.toAlgebra;
        Module.finrank H.functionField
          ((Limits.pullback ρ (H.fromSpecStalk (genericPoint H))).presheaf.obj (op ⊤))) *
      (letI : Algebra A.functionField H.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
        Module.finrank A.functionField H.functionField) := by
    have ht := genericFibreCoarseTower U_W H A ρ sU hHint hA hdρ hdsU hfinAH
    rwa [hρsU] at ht
  have htowW :
      (letI : Algebra B.functionField
          ((Limits.pullback (sW ≫ g) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso B.functionField).inv ≫
            (Limits.pullback.snd (sW ≫ g) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (sW ≫ g) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) =
      (letI : Algebra A.functionField
          ((Limits.pullback sW (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso A.functionField).inv ≫
            (Limits.pullback.snd sW (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
        Module.finrank A.functionField
          ((Limits.pullback sW (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) *
      (letI : Algebra B.functionField A.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
        Module.finrank B.functionField A.functionField) :=
    genericFibreCoarseTower U_W A B sW g hA hB hdsW hdg hfinAB
  have hfinGenV : IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))) :=
    genericFibreFiniteOfEtaleChart V B hB jB hjB U_V hintUV aV sV haV hcoarseV
  have hfinVB : (letI : Algebra B.functionField U_V.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
      Module.Finite B.functionField U_V.functionField) :=
    finiteDimensional_functionField_of_isFinite_pullback_snd sV hfinGenV
  have htowh :
      (letI : Algebra B.functionField
          ((Limits.pullback (h ≫ sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso B.functionField).inv ≫
            (Limits.pullback.snd (h ≫ sV) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback (h ≫ sV) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) =
      (letI : Algebra U_V.functionField
          ((Limits.pullback h (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso U_V.functionField).inv ≫
            (Limits.pullback.snd h (U_V.fromSpecStalk (genericPoint U_V))).appTop).hom.toAlgebra;
        Module.finrank U_V.functionField
          ((Limits.pullback h (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤))) *
      (letI : Algebra B.functionField U_V.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
        Module.finrank B.functionField U_V.functionField) :=
    genericFibreCoarseTower U_W U_V B h sV hintUV hB hdh hdsV hfinVB
  have hRv_eq :
      (letI : Algebra B.functionField
          ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso B.functionField).inv ≫
            (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) =
      (letI : Algebra B.functionField U_V.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
        Module.finrank B.functionField U_V.functionField) :=
    genericRank_eq_finrank_functionField sV hfinVB
  have hRhRv :
      (letI : Algebra U_V.functionField
          ((Limits.pullback h (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso U_V.functionField).inv ≫
            (Limits.pullback.snd h (U_V.fromSpecStalk (genericPoint U_V))).appTop).hom.toAlgebra;
        Module.finrank U_V.functionField
          ((Limits.pullback h (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤))) *
      (letI : Algebra B.functionField
          ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso B.functionField).inv ≫
            (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) =
      (letI : Algebra A.functionField
          ((Limits.pullback sW (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso A.functionField).inv ≫
            (Limits.pullback.snd sW (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
        Module.finrank A.functionField
          ((Limits.pullback sW (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) * d := by
    rw [hRv_eq, ← htowh, hcomm, htowW, hdeq]
  have hRu_eq :
      (letI : Algebra A.functionField
          ((Limits.pullback sU (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso A.functionField).inv ≫
            (Limits.pullback.snd sU (A.fromSpecStalk (genericPoint A))).appTop).hom.toAlgebra;
        Module.finrank A.functionField
          ((Limits.pullback sU (A.fromSpecStalk (genericPoint A))).presheaf.obj (op ⊤))) =
      (letI : Algebra A.functionField H.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
        Module.finrank A.functionField H.functionField) :=
    genericRank_eq_finrank_functionField sU hfinAH
  have hRρ_eq :
      (letI : Algebra H.functionField
          ((Limits.pullback ρ (H.fromSpecStalk (genericPoint H))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso H.functionField).inv ≫
            (Limits.pullback.snd ρ (H.fromSpecStalk (genericPoint H))).appTop).hom.toAlgebra;
        Module.finrank H.functionField
          ((Limits.pullback ρ (H.fromSpecStalk (genericPoint H))).presheaf.obj (op ⊤))) =
      (letI : Algebra B.functionField
          ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso B.functionField).inv ≫
            (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) *
        genericStabilizerOrder Y V :=
    atlasGenericRankRho_eq W V q A B g hA hB hdg jB hjB hjBdense H U_W U_V h ρ
      sU sW sV aH aV hHint hredUW hintUV hdρ hdsU hdsW hdsV hfinAH hcomm hρsU
      haH haV haW hcart hcoarseV hgenV hgenW
  have hfinrankh : ∀ η : U_V, η ∈ genericPoints U_V →
      h.finrank η =
        (letI : Algebra U_V.functionField
            ((Limits.pullback h (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso U_V.functionField).inv ≫
              (Limits.pullback.snd h (U_V.fromSpecStalk (genericPoint U_V))).appTop).hom.toAlgebra;
          Module.finrank U_V.functionField
            ((Limits.pullback h (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤))) := by
    intro η hη
    have hηg : η = genericPoint U_V := by
      rw [genericPoints_eq_singleton] at hη
      exact Set.mem_singleton_iff.mp hη
    rw [hηg]
    exact finrank_eq_generic_rank_at_generic h
  have hstabW : 0 < genericStabilizerOrder X W := genericStabilizerOrder_pos X W
  have hstabV : 0 < genericStabilizerOrder Y V := genericStabilizerOrder_pos Y V
  have hRvpos : 0 <
      (letI : Algebra B.functionField
          ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso B.functionField).inv ≫
            (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
        Module.finrank B.functionField
          ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) :=
    hposV
  have hdHApos : 0 <
      (letI : Algebra A.functionField H.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra;
        Module.finrank A.functionField H.functionField) := by
    letI : Algebra A.functionField H.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap sU).hom.toAlgebra
    haveI : Module.Finite A.functionField H.functionField := hfinAH
    exact Module.finrank_pos
  refine ⟨_, _, _, ?_, ?_, ?_, ?_, hdegW, hdegV, ?_, hdegH⟩
  · rw [htowρ, hRρ_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hRvpos hstabV) hdHApos) hstabW
  · exact Nat.mul_pos hRvpos hstabV
  · rw [hRu_eq]
    exact Nat.mul_pos hdHApos hstabW
  · rw [htowρ, hRu_eq, hRρ_eq]
    ring
  · intro η hη
    have h1 := congrArg (fun n : ℕ => (n : ℚ)) (hfinrankh η hη)
    have key := congrArg (fun n : ℕ => (n : ℚ)) hRhRv.symm
    push_cast at key
    have hRv0 : (0 : ℚ) ≠ Nat.cast
        (letI : Algebra B.functionField
            ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
          Module.finrank B.functionField
            ((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) := by
      exact_mod_cast hRvpos.ne
    have hstabW0 : (genericStabilizerOrder X W : ℚ) ≠ 0 := by
      exact_mod_cast hstabW.ne'
    have hstabV0 : (genericStabilizerOrder Y V : ℚ) ≠ 0 := by
      exact_mod_cast hstabV.ne'
    rw [h1]
    push_cast
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero hRv0.symm hstabV0) hstabW0)]
    linear_combination -((genericStabilizerOrder Y V : ℚ) *
      (genericStabilizerOrder X W : ℚ)) * key

end HodgeAtoms.Stack
