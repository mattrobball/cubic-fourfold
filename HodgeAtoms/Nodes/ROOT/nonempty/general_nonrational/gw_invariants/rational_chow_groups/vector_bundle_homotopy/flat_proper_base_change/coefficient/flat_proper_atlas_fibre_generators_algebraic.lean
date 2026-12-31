module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».chow.coarse_space_point_generic_of_obj
import HodgeAtoms.Nodes.«def».chow.presheaf_open_immersion_lift_generic
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_reduced_of_integral_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_chart_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_evaluations_agree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_points_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_residue_algebraic_of_chart

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Every element of the residue field at the atlas point, transported to
the residue field at a point of the representing scheme, is algebraic over
the residue field at its image in the field spectrum: the residue field at
the atlas point is algebraic over the function field of `W`, that function
field is finite over the function field of `V` by properness and equal
dimensions, and the two evaluations of the function field of `V` at a point
of the fibre agree. Step of `flat_proper_atlas_fibre_residue_algebraic`. -/
@[blueprint "flat_proper_atlas_fibre_generators_algebraic"]
theorem flatProperAtlasFibreGeneratorsAlgebraic {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdim : W.dimension = V.dimension)
    (hV : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X))
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space) (h : T ⟶ U)
    (hh : yoneda.map h = e.hom ≫ R.toSource)
    (hgenT : ∀ t : T, closure {StackPoints.ofScheme aU (h t)} = Set.univ)
    (t : T) (x : U.residueField (h t)) :
    letI := ((yoneda.preimage (e.hom ≫ R.toBase)).residueFieldMap t).hom.toAlgebra;
    IsAlgebraic
      ((Spec (CommRingCat.of F)).residueField (yoneda.preimage (e.hom ≫ R.toBase) t))
      ((h.residueFieldMap t).hom x) := by
  classical
  let second : T ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e.hom ≫ R.toBase)
  -- Compatible coarse chart opens from properness and density of the point image.
  have hdense := flatProperAtlasFibrePointsDense q.left F rV hgen U aU R T e h hh t
  obtain ⟨A, B, g, hAint, hBint, hgdom, f, jA, jB, hfdense, hπf, hAaff, hAne, hBaff,
    hBne, hjA, hdjA, hjB, hdjB, hgcomm, hfincond⟩ :=
    compatibleDenseAffineOpens W V q hq hdense
  haveI : AlgebraicGeometry.IsIntegral A := hAint
  haveI : AlgebraicGeometry.IsIntegral B := hBint
  haveI : IsDominant g := hgdom
  -- Factor the étale chart through the source coarse chart at `h t`.
  obtain ⟨U', j, u', φ, β, hju, hφu', hjopen, hβφ, hkeyβ, hmod, hpb⟩ :=
    flatProperAtlasChartFactor W hW U A jA hjA hdjA hAint aU haU (h t) (hgenT t)
  haveI : IsOpenImmersion j := hjopen
  haveI : AlgebraicGeometry.IsReduced U := etaleChartReducedOfIntegralSubstack W U aU haU
  have hred : AlgebraicGeometry.IsReduced U' := isReduced_of_isOpenImmersion j
  haveI : AlgebraicGeometry.IsReduced U' := hred
  -- A field point of `W` over the generic point, from the residue field at `h t`.
  let rW : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of ↥(U.residueField (h t))))) W.W.toStack :=
    (HodgeAtoms.schemeStackMap (U.fromSpecResidueField (h t))).vcomp aU
  have hgenW : closure {StackPoints.ofScheme rW (IsLocalRing.closedPoint ↥(U.residueField (h t)))} = Set.univ := by
    show closure {StackPoints.ofScheme ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map (U.fromSpecResidueField (h t)))).vcomp aU) (IsLocalRing.closedPoint ↥(U.residueField (h t)))} = Set.univ
    have hpt := StackPoints.ofScheme_precomp aU (U.fromSpecResidueField (h t))
      (IsLocalRing.closedPoint ↥(U.residueField (h t)))
    have hpt2 : (U.fromSpecResidueField (h t))
        (IsLocalRing.closedPoint ↥(U.residueField (h t))) = h t :=
      Scheme.fromSpecResidueField_apply _ _
    rw [hpt, hpt2]
    exact hgenT t
  obtain ⟨α, hαeq, hαalg⟩ := flatProperAtlasResidueAlgebraicOfChart W U A jA hjA hdjA
    hAint aU haU (h t) U' j u' φ hju hφu' hred hmod ↥(U.residueField (h t)) rW hgenW
  -- The field point of `V` lifts to the target coarse chart through `jB`.
  let cV := selectedCoarseDenseAffineOpen X V
  let πV := cV.2.1.left
  let v0 := (rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F)))
      from ⟨⟨𝟙 _⟩⟩)
  obtain ⟨βV, hβV⟩ := Pseudofunctor.exists_eq_ofPresheafMap (rV.vcomp πV)
  have hmV : Pseudofunctor.StrongTrans.Modification (rV.vcomp πV)
      (Pseudofunctor.ofPresheafMap βV) :=
    hβV.symm ▸ Pseudofunctor.StrongTrans.Modification.id _
  have hβVapp : βV.app (op (Spec (CommRingCat.of F))) (𝟙 _) =
      pt cV.1.left.obj
        ((πV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj v0) := by
    have h1 := Pseudofunctor.ofPresheaf.eq_of_hom (P := cV.1.left.obj)
      ((hmV.app (.mk (op (Spec (CommRingCat.of F))))).toNatTrans.app
        (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F)))
          from ⟨⟨𝟙 _⟩⟩))
    exact (h1.trans
      (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj βV _)).symm
  have hβVeq : βV = yonedaEquiv.symm (pt cV.1.left.obj
      ((πV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj v0)) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_apply, hβVapp]
  have htgenV : IsGenericPoint (StackPoints.ofObj v0 (IsLocalRing.closedPoint F))
      Set.univ := hgen
  have hgenMV : IsGenericPoint
      (Points.map (yonedaEquiv.symm (pt cV.1.left.obj
        ((πV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj v0)))
        (schemePoint (Spec (CommRingCat.of F)) (IsLocalRing.closedPoint F))) Set.univ :=
    coarseSpace_point_generic_of_obj (V.W.toStackOver X) hV.1 hV.2.1 hV.2.2
      cV.1.left πV cV.2.2.2.2.2.2.2.1 v0 (IsLocalRing.closedPoint F) htgenV
  have haV : ∀ s : Spec (CommRingCat.of F),
      IsGenericPoint (Points.map βV (schemePoint _ s)) Set.univ := by
    intro s
    have hs : s = IsLocalRing.closedPoint F := Subsingleton.elim _ _
    subst hs
    rw [hβVeq]
    exact hgenMV
  obtain ⟨φF, hφFfac, hφFpt⟩ := presheafOpenImmersion_lift_generic jB hjB βV haV
  have hφF : φF (IsLocalRing.closedPoint F) = genericPoint B := hφFpt _
  have hφFmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φF ≫ jB))) := by
    rw [hφFfac]
    exact ⟨hmV⟩
  -- The two evaluations of the function field of `B` at `t` agree.
  have hevals := flatProperAtlasFibreEvaluationsAgree W V q hW hV F rV hgen U aU haU
    R T e h hh t A B g f jA jB hjA hdjA hjB hdjB hπf hgcomm U' j u' φ hju hφu' β
    hβφ hkeyβ hpb φF hφF hφFmod (hgenT t)
  -- Ring homomorphisms of the tower.
  let τ : ↥B.functionField →+* ↥A.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom
  let σ : ↥B.functionField →+*
      ↥((Spec (CommRingCat.of F)).residueField (second t)) :=
    (((Spec (CommRingCat.of F)).residueFieldCongr
        (show second t = IsLocalRing.closedPoint F from Subsingleton.elim _ _)).inv.hom.comp
      ((φF.residueFieldMap (IsLocalRing.closedPoint F)).hom.comp
        ((B.residueFieldCongr hφF).inv.hom.comp
          (Stacks.AlgebraicGeometry.genericResidueEquiv B).toRingHom)))
  let ΦB : ↥B.functionField →+* ↥(T.residueField t) :=
    ((h.residueFieldMap t).hom.comp α).comp τ
  have hΦB : ∀ c : ↥B.functionField, ΦB c =
      (second.residueFieldMap t).hom (σ c) := by
    intro c
    have h1 := hevals c
    rw [← hαeq] at h1
    exact h1
  -- Finiteness and the algebraicity tower `B ⟶ A ⟶ U ⟶ T`.
  letI : Algebra ↥B.functionField ↥A.functionField := τ.toAlgebra
  haveI : FiniteDimensional ↥B.functionField ↥A.functionField := hfincond hdim
  haveI : Module.Finite ↥B.functionField ↥A.functionField := inferInstance
  haveI : Algebra.IsAlgebraic ↥B.functionField ↥A.functionField :=
    Algebra.IsAlgebraic.of_finite _ _
  letI : Algebra ↥A.functionField ↥(U.residueField (h t)) := α.toAlgebra
  haveI : Algebra.IsAlgebraic ↥A.functionField ↥(U.residueField (h t)) := hαalg
  letI : Algebra ↥B.functionField ↥(U.residueField (h t)) := (α.comp τ).toAlgebra
  haveI : IsScalarTower ↥B.functionField ↥A.functionField ↥(U.residueField (h t)) :=
    ⟨fun c y z => by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_mul, mul_assoc]⟩
  haveI : Algebra.IsAlgebraic ↥B.functionField ↥(U.residueField (h t)) :=
    Algebra.IsAlgebraic.trans ↥B.functionField ↥A.functionField ↥(U.residueField (h t))
  letI : Algebra ↥B.functionField ↥(T.residueField t) := ΦB.toAlgebra
  let Φ : ↥(U.residueField (h t)) →ₐ[↥B.functionField] ↥(T.residueField t) :=
    { toRingHom := (h.residueFieldMap t).hom
      commutes' := fun c => by
        show (h.residueFieldMap t).hom (α (τ c)) = ΦB c
        rfl }
  have hΦinj : Function.Injective Φ := (h.residueFieldMap t).hom.injective
  have hBx : IsAlgebraic ↥B.functionField x := Algebra.IsAlgebraic.isAlgebraic x
  have hBres : IsAlgebraic ↥B.functionField ((h.residueFieldMap t).hom x) :=
    (isAlgebraic_algHom_iff Φ hΦinj).mpr hBx
  obtain ⟨p, hp0, hp⟩ := hBres
  letI : Algebra ↥((Spec (CommRingCat.of F)).residueField (second t))
      ↥(T.residueField t) := (second.residueFieldMap t).hom.toAlgebra
  refine ⟨p.map σ, ?_, ?_⟩
  · have h2 := (Polynomial.map_injective σ σ.injective).ne_iff.mpr hp0
    simpa using h2
  · have hcomp : (second.residueFieldMap t).hom.comp σ = ΦB :=
      RingHom.ext fun c => (hΦB c).symm
    calc Polynomial.aeval ((h.residueFieldMap t).hom x) (p.map σ)
        = Polynomial.eval₂ ΦB ((h.residueFieldMap t).hom x) p := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_map]
          simp only [RingHom.algebraMap_toAlgebra]
          rw [hcomp]
      _ = 0 := by
          simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hp

end HodgeAtoms.Stack
