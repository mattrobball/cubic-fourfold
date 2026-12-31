module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.def.chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Minted sub-step of `genericChartPullbackFiniteGenericCommon`: the
two generic field points of `V` (the chart generic point and `rV`)
have a common field `Lf` with ring homs from the residue field at the
generic point of `U_V` and from `F`, over which the two induced
objects of `V` are isomorphic. Route: both points are generic in
`|V|` (`hgenU`, `hgen`), hence equal since `|V|` is quasi-sober
(`stackPoints_quasiSober`); `pointedEtaleChartRefinementCommonFieldPoint`
gives a common field scheme `L` with the isomorphism over `L`; take
`Lf` to be the residue field of `Spec K` at its unique point, where
`L ≅ Spec K`, with `a` the residue-field map of `L ⟶ U_V` and `b` the
ring hom of `L ⟶ Spec F` transported along the isomorphism.
Searched common field generic point stack points: the refinement
lemma exists but no packaged form with field-type homs `a`, `b`, so
it is proved here. BRIDGED via `stackPoints_generic_eq_qs_base` (the two generic
points are equal) and `pointedEtaleChartRefinementCommonFieldPoint`
(common field scheme with the isomorphism over it), transported to
the residue field of `L` at a point via `Scheme.Hom.residueFieldMap`
for `a` and via `ΓSpecIso`/`appTop` for `b`. -/
@[blueprint "generic_chart_pullback_finite_generic_common_field"]
theorem genericChartPullbackFiniteGenericCommonField {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V) (hUVne : Nonempty U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ) :
    ∃ (Lf : Type u) (_ : Field Lf)
      (a : U_V.residueField (genericPoint U_V) →+* Lf) (b : F →+* Lf),
      Nonempty ((aV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a) ≫
              U_V.fromSpecResidueField (genericPoint U_V)))) ≅
        (rV.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom b))))) := by
  classical
  have hX : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X) :=
    closedSubstack_inherits_stack_properties X V
  have heq : StackPoints.ofScheme aV (genericPoint U_V) =
      StackPoints.ofScheme rV (IsLocalRing.closedPoint F) :=
    stackPoints_generic_eq_qs_base (V.W.toStackOver X) hX _ _ hgenU hgen
  obtain ⟨L, hL, iU, jV, hiU, hjV, ⟨eL⟩⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint aV rV (genericPoint U_V)
      (IsLocalRing.closedPoint F) heq
  obtain ⟨Kl, hKl, ⟨eiso⟩⟩ := hL
  haveI : Field ↥Kl := hKl.toField
  obtain ⟨l0⟩ : Nonempty L := by
    obtain ⟨pt⟩ : Nonempty ↥(Spec Kl) := inferInstance
    exact ⟨eiso.inv pt⟩
  let aCat : U_V.residueField (genericPoint U_V) ⟶ L.residueField l0 :=
    (U_V.residueFieldCongr (hiU l0).symm).hom ≫ iU.residueFieldMap l0
  let a : U_V.residueField (genericPoint U_V) →+* ↥(L.residueField l0) := aCat.hom
  have hmU : Spec.map (CommRingCat.ofHom a) ≫
        U_V.fromSpecResidueField (genericPoint U_V) =
      L.fromSpecResidueField l0 ≫ iU := by
    have haCat : CommRingCat.ofHom a = aCat := rfl
    rw [haCat]
    change Spec.map ((U_V.residueFieldCongr (hiU l0).symm).hom ≫
        iU.residueFieldMap l0) ≫ _ = _
    rw [Spec.map_comp, Category.assoc,
      Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  let mV : Spec (CommRingCat.of ↥(L.residueField l0)) ⟶ Spec (CommRingCat.of F) :=
    L.fromSpecResidueField l0 ≫ jV
  let bCat : CommRingCat.of F ⟶ L.residueField l0 :=
    (Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ mV.appTop ≫
      (Scheme.ΓSpecIso (L.residueField l0)).hom
  let b : F →+* ↥(L.residueField l0) := bCat.hom
  have hmV : Spec.map (CommRingCat.ofHom b) = mV := by
    have hbCat : CommRingCat.ofHom b = bCat := rfl
    have hto : mV = (Spec (CommRingCat.of ↥(L.residueField l0))).toSpecΓ ≫
        Spec.map ((Scheme.ΓSpecIso (CommRingCat.of F)).inv ≫ mV.appTop) := by
      rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
        ← SpecMap_ΓSpecIso_hom, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
        Spec.map_id, Category.comp_id]
    rw [hbCat, hto, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp]
    congr 1
  have natIso : ∀ {W : Scheme.{u}}
      (r : StackInGroupoids.Hom (schemeStack W) V.W.toStack)
      (f : Spec (CommRingCat.of ↥(L.residueField l0)) ⟶ L) (σ : L ⟶ W),
      (r.app ⟨op (Spec (CommRingCat.of ↥(L.residueField l0)))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (f ≫ σ))) ≅
        (V.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk σ))) := by
    intro W r f σ
    have hobj : ((schemeStack W).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk σ)) = ULift.up (Discrete.mk (f ≫ σ)) := by
      change ULift.up (Discrete.mk (f ≫ σ)) = ULift.up (Discrete.mk (f ≫ σ))
      rfl
    exact eqToIso (congrArg
        (r.app ⟨op (Spec (CommRingCat.of ↥(L.residueField l0)))⟩).toFunctor.obj
        hobj.symm) ≪≫ (Cat.Hom.toNatIso (r.naturality f.op.toLoc)).app _
  refine ⟨↥(L.residueField l0), inferInstance, a, b, ⟨?_⟩⟩
  have eU : (aV.app ⟨op (Spec (CommRingCat.of ↥(L.residueField l0)))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom a) ≫
          U_V.fromSpecResidueField (genericPoint U_V)))) ≅
      (V.W.toStack.toSchPseudofunctor.map
        (L.fromSpecResidueField l0).op.toLoc).toFunctor.obj
        ((aV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU))) := by
    rw [hmU]
    exact natIso aV (L.fromSpecResidueField l0) iU
  have eF : (rV.app ⟨op (Spec (CommRingCat.of ↥(L.residueField l0)))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (Spec.map (CommRingCat.ofHom b)))) ≅
      (V.W.toStack.toSchPseudofunctor.map
        (L.fromSpecResidueField l0).op.toLoc).toFunctor.obj
        ((rV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jV))) := by
    rw [hmV]
    exact natIso rV (L.fromSpecResidueField l0) jV
  exact eU ≪≫
    (V.W.toStack.toSchPseudofunctor.map
      (L.fromSpecResidueField l0).op.toLoc).toFunctor.mapIso eL ≪≫ eF.symm

end HodgeAtoms.Stack
