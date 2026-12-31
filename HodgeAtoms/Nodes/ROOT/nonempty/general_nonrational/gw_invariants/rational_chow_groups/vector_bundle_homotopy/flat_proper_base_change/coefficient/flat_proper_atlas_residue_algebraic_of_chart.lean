module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.coarse_generic_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineFactorization
import StacksFrontier.AlgebraicGeometry.Etale.ElementaryNeighborhood.FlatnessAlongFibre
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The residue field at a point of an étale chart over the generic point of
an integral closed substack is algebraic over the function field of a dense
coarse chart open through which the chart factors: the generic fibre of the
chart factorisation is locally quasi-finite over the function field, so its
residue field at a point over the chart point is finite over the function
field, and algebraicity descends along the residue-field map of the
pullback projection. Step of `flat_proper_atlas_fibre_generators_algebraic`. -/
@[blueprint "flat_proper_atlas_residue_algebraic_of_chart"]
theorem flatProperAtlasResidueAlgebraicOfChart {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S)
    (U A : Scheme.{u})
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) (hdjA : DenseRange (Points.map jA))
    (hA : AlgebraicGeometry.IsIntegral A)
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (u : U)
    (U' : Scheme.{u}) (j : U' ⟶ U) [IsOpenImmersion j] (u' : U') (φ : U' ⟶ A)
    (hju : j u' = u) (hφu' : φ u' = genericPoint A) (hred : AlgebraicGeometry.IsReduced U')
    (hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap j).vcomp aU).vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ jA))))
    (F : Type u) [Field F]
    (rW : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) W.W.toStack)
    (hgenW : closure {StackPoints.ofScheme rW (IsLocalRing.closedPoint F)} = Set.univ) :
    ∃ α : ↥A.functionField →+* ↥(U.residueField u),
      α = (((U.residueFieldCongr hju).hom.hom).comp (asIso (j.residueFieldMap u')).inv.hom).comp
          ((φ.residueFieldMap u').hom.comp ((A.residueFieldCongr hφu').inv.hom.comp
            (Stacks.AlgebraicGeometry.genericResidueEquiv A).toRingHom)) ∧
      letI := α.toAlgebra;
      Algebra.IsAlgebraic A.functionField (U.residueField u) := by
  classical
  haveI : AlgebraicGeometry.IsIntegral A := hA
  haveI : AlgebraicGeometry.IsReduced U' := hred
  obtain ⟨hredP, hLQF, -⟩ :=
    coarseGenericChart_geometry S W F rW hgenW U' A φ hred hA jA hjA hdjA
      ((schemeStackMap j).vcomp aU)
      (compositionRepresentableEtale _ _
        (schemeStackMap_openImmersion_representableEtale j) haU) hco
  let P : Scheme.{u} := Limits.pullback φ (A.fromSpecStalk (genericPoint A))
  haveI : LocallyQuasiFinite (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A))) := hLQF
  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback (f := φ)
    (g := A.fromSpecStalk (genericPoint A)) u' (IsLocalRing.closedPoint A.functionField)
    (by rw [hφu']; exact (Scheme.fromSpecStalk_closedPoint).symm)
  have hφfst : φ (Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A)) p) =
      genericPoint A := (congrArg φ hp1).trans hφu'
  have hpt : φ (Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A)) p) =
      (A.fromSpecStalk (genericPoint A))
        (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A)) p) :=
    congrArg (fun (k : P ⟶ A) => k p) Limits.pullback.condition
  have h2 : (A.fromSpecStalk (genericPoint A))
        (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A)) p) = genericPoint A :=
    hpt.symm.trans hφfst
  haveI : IsIso ((A.fromSpecStalk (genericPoint A)).residueFieldMap
      (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A)) p)) := by
    rw [hp2]
    exact Stacks.AlgebraicGeometry.ElementaryEtaleFlatness.fromSpecStalk_residueFieldMap_closedPoint_isIso
      A (genericPoint A)
  let θ : ↥A.functionField ≃+*
      ↥((Spec (A.presheaf.stalk (genericPoint A))).residueField
        (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A)) p)) :=
    (Stacks.AlgebraicGeometry.genericResidueEquiv A).trans
      ((A.residueFieldCongr h2).symm.commRingCatIsoToRingEquiv.trans
        (asIso ((A.fromSpecStalk (genericPoint A)).residueFieldMap
          (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A)) p))).commRingCatIsoToRingEquiv)
  let τP : ↥A.functionField →+* ↥(P.residueField p) :=
    (((Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A))).residueFieldMap p).hom.comp
      θ.toRingHom)
  letI : Algebra A.functionField (P.residueField p) := τP.toAlgebra
  letI : Algebra ((Spec (A.presheaf.stalk (genericPoint A))).residueField
      (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A)) p)) (P.residueField p) :=
    ((Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A))).residueFieldMap p).hom.toAlgebra
  haveI := Scheme.Hom.finite_residueField
    (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A))) p
  haveI : Module.Finite A.functionField (P.residueField p) :=
    Module.Finite.of_surjective (σ := θ.symm.toRingHom)
      { toFun := id
        map_add' := fun x y => rfl
        map_smul' := fun c m => by
          simp [τP, Algebra.smul_def, RingHom.algebraMap_toAlgebra] }
      Function.surjective_id
  haveI : Algebra.IsAlgebraic A.functionField (P.residueField p) :=
    Algebra.IsAlgebraic.of_finite _ _
  let α' : ↥A.functionField →+* ↥(U'.residueField u') :=
    (φ.residueFieldMap u').hom.comp ((A.residueFieldCongr hφu').inv.hom.comp
      (Stacks.AlgebraicGeometry.genericResidueEquiv A).toRingHom)
  letI : Algebra A.functionField (U'.residueField u') := α'.toAlgebra
  have hΦ : ∀ c : ↥A.functionField,
      ((Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A))).residueFieldMap p).hom
          ((U'.residueFieldCongr hp1).inv.hom (α' c)) = τP c := by
    intro c
    have ecomp1 := congr($(Scheme.residueFieldMap_comp
      (Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A))) φ p)
      ((A.residueFieldCongr hφfst).inv.hom ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c)))
    have econd := congr($(Scheme.Hom.residueFieldMap_congr Limits.pullback.condition p)
      ((A.residueFieldCongr hφfst).inv.hom ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c)))
    have ecomp2 := congr($(Scheme.residueFieldMap_comp
      (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A)))
      (A.fromSpecStalk (genericPoint A)) p)
      ((A.residueFieldCongr hpt).hom
        ((A.residueFieldCongr hφfst).inv.hom ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c))))
    simp only [CommRingCat.comp_apply] at ecomp1 econd ecomp2
    have htransport : (U'.residueFieldCongr hp1).inv.hom (α' c) =
        (φ.residueFieldMap
          (Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A)) p)).hom
          ((A.residueFieldCongr hφfst).inv.hom
            ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c)) := by
      have h := Stacks.AlgebraicGeometry.residueFieldCongr_hom_residueFieldMap φ hp1 hφfst hφu'
        ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c)
      exact (congrArg (U'.residueFieldCongr hp1).inv.hom h.symm).trans
        (CategoryTheory.Iso.hom_inv_id_apply (U'.residueFieldCongr hp1)
          ((φ.residueFieldMap
            (Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A)) p)).hom
            ((A.residueFieldCongr hφfst).inv.hom
              ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c))))
    have hcongriso : (A.residueFieldCongr h2).inv =
        (A.residueFieldCongr hφfst).inv ≫ (A.residueFieldCongr hpt).hom := by
      simp only [AlgebraicGeometry.Scheme.residueFieldCongr_inv,
        AlgebraicGeometry.Scheme.residueFieldCongr_trans_hom]
    have hcongr : (A.residueFieldCongr hpt).hom
        ((A.residueFieldCongr hφfst).inv.hom ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c)) =
        (A.residueFieldCongr h2).inv.hom ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c) := by
      rw [hcongriso]
      simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    calc ((Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A))).residueFieldMap p).hom
          ((U'.residueFieldCongr hp1).inv.hom (α' c))
        = ((Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A))).residueFieldMap p).hom
          ((φ.residueFieldMap
            (Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A)) p)).hom
            ((A.residueFieldCongr hφfst).inv.hom
              ((Stacks.AlgebraicGeometry.genericResidueEquiv A) c))) := congrArg _ htransport
      _ = τP c := by
          rw [← ecomp1]
          exact econd.trans ((CommRingCat.comp_apply _ _ _).trans
            (ecomp2.trans (congrArg (fun z =>
              ((Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A))).residueFieldMap p).hom
                (((A.fromSpecStalk (genericPoint A)).residueFieldMap
                  (Limits.pullback.snd φ (A.fromSpecStalk (genericPoint A)) p)).hom z)) hcongr)))
  let Φ : ↥(U'.residueField u') →ₐ[A.functionField] ↥(P.residueField p) :=
    { toRingHom := ((Limits.pullback.fst φ
        (A.fromSpecStalk (genericPoint A))).residueFieldMap p).hom.comp
        (U'.residueFieldCongr hp1).inv.hom
      commutes' := fun c => by
        simp only [RingHom.algebraMap_toAlgebra]
        exact hΦ c }
  have hΦinj : Function.Injective Φ :=
    (((Limits.pullback.fst φ (A.fromSpecStalk (genericPoint A))).residueFieldMap p).hom.comp
      (U'.residueFieldCongr hp1).inv.hom).injective
  have hα' : ∀ z : ↥(U'.residueField u'), IsAlgebraic A.functionField z :=
    fun z => (isAlgebraic_algHom_iff Φ hΦinj).mp (Algebra.IsAlgebraic.isAlgebraic (Φ z))
  let α : ↥A.functionField →+* ↥(U.residueField u) :=
    (((U.residueFieldCongr hju).hom.hom).comp (asIso (j.residueFieldMap u')).inv.hom).comp α'
  letI : Algebra A.functionField (U.residueField u) := α.toAlgebra
  let Ψ : ↥(U'.residueField u') →ₐ[A.functionField] ↥(U.residueField u) :=
    { toRingHom := (((U.residueFieldCongr hju).hom.hom).comp (asIso (j.residueFieldMap u')).inv.hom)
      commutes' := fun c => by
        simp only [RingHom.algebraMap_toAlgebra, α, RingHom.comp_assoc]
        rfl }
  have hΨinj : Function.Injective Ψ :=
    ((((U.residueFieldCongr hju).hom.hom).comp (asIso (j.residueFieldMap u')).inv.hom)).injective
  refine ⟨α, rfl, ⟨fun x => ?_⟩⟩
  have hx : Ψ (((asIso (j.residueFieldMap u')).hom.hom.comp
      (U.residueFieldCongr hju).inv.hom) x) = x :=
    (congrArg (U.residueFieldCongr hju).hom.hom
      (CategoryTheory.Iso.hom_inv_id_apply (asIso (j.residueFieldMap u'))
        ((U.residueFieldCongr hju).inv.hom x))).trans
      (CategoryTheory.Iso.inv_hom_id_apply (U.residueFieldCongr hju) x)
  rw [← hx]
  exact (isAlgebraic_algHom_iff Ψ hΨinj).mpr (hα' _)

end HodgeAtoms.Stack
