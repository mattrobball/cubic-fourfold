module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.stacks_086U_decent_dense_open_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_chart_point_generic_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_preimage_generic_point_of_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_fibre_finite_of_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.finite_function_field_of_finite_generic_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_point_map_scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A point of the finite source chart over the generic target chart point
witnesses finiteness of the induced extension of coarse function fields.
Pull back the source chart to K(B), then use the open immersion jA to
represent the preimage of its coarse open. This preimage is still finite
over K(B). At the chosen point its projection to A is generic. -/
@[blueprint "coarse_chart_finite_dimensional_function_field"]
theorem coarseChartFiniteDimensionalFunctionField {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sV : U_V ⟶ B) (g : A ⟶ B)
    (hUW : AlgebraicGeometry.IsReduced U_W) (hUV : AlgebraicGeometry.IsIntegral U_V) (hUVne : Nonempty U_V)
    (hA : AlgebraicGeometry.IsIntegral A) (hB : AlgebraicGeometry.IsIntegral B)
    (hdh : IsDominant h) (hdsV : IsDominant sV) (hdg : IsDominant g)
    (hfinite : IsFinite h)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjAdense : DenseRange (Points.map jA))
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (hposV : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback sV (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra)))
    (hgenU : closure {StackPoints.ofScheme aV (genericPoint U_V)} = Set.univ)
    (x : U_W) (hx : h.base x = genericPoint U_V) :
    (letI : Algebra B.functionField A.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      FiniteDimensional B.functionField A.functionField) := by
  classical
  letI := hA
  letI := hB
  letI := hUV
  letI := hdg
  letI := hdsV
  letI := hfinite
  let MW := (selectedCoarseDenseAffineOpen S W).1.left
  let MV := (selectedCoarseDenseAffineOpen X V).1.left
  let πW : StackInGroupoids.Hom W.W.toStack (ofAlgSpace MW) :=
    (selectedCoarseDenseAffineOpen S W).2.1.left
  let πV : StackInGroupoids.Hom V.W.toStack (ofAlgSpace MV) :=
    (selectedCoarseDenseAffineOpen X V).2.1.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver S).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace MW)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let γ := f.left.hom
  let t := h ≫ sV
  let i := B.fromSpecStalk (genericPoint B)
  let P : Scheme.{u} := pullback t i
  let l : P ⟶ U_W := pullback.fst t i
  let p : P ⟶ Spec B.functionField := pullback.snd t i
  let e := pullbackRightPullbackFstIso sV i h
  have hfQ : IsFinite (pullback.snd sV i) :=
    genericFibreFiniteOfEtaleChart V B hB jB hjB U_V hUV aV sV haV hcoarseV
  letI := hfQ
  have hp : IsFinite p := by
    haveI : IsFinite (pullback.snd h (pullback.fst sV i)) := inferInstance
    have he : e.inv ≫ pullback.snd h (pullback.fst sV i) ≫ pullback.snd sV i = p :=
      pullbackRightPullbackFstIso_inv_snd_snd sV i h
    rw [← he]
    infer_instance
  letI := hp
  have htx : t x = genericPoint B := by
    change sV (h x) = genericPoint B
    rw [show h x = genericPoint U_V from hx]
    exact sV.genericPoint_eq_of_isDominant
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := t) (g := i)
    x (IsLocalRing.closedPoint B.functionField) (htx.trans Scheme.fromSpecStalk_closedPoint.symm)
  let aP : StackInGroupoids.Hom (schemeStack P) W.W.toStack :=
    (HodgeAtoms.schemeStackMap l).vcomp aW
  obtain ⟨β, hβ⟩ := Pseudofunctor.exists_eq_ofPresheafMap (aP.vcomp πW)
  let R : Scheme.{u} := hjA.rep.pullback β
  let r : R ⟶ P := hjA.rep.snd β
  let a : R ⟶ A := hjA.rep.fst' β
  have hr : IsOpenImmersion r := hjA.property_snd β
  letI := hr
  have hrep : yoneda.map a ≫ jA = yoneda.map r ≫ β := by
    simpa only [a, r, hjA.rep.map_fst' β] using hjA.rep.w β
  have hβpoints (y : P) :
      coarseOpenPointMap πW (StackPoints.ofScheme aP y) = Points.map β (schemePoint P y) := by
    obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap MW
    apply e.injective
    rw [he πW _, stackPointsMap_ofScheme_comp aP πW]
    let m : StackInGroupoids.Hom (schemeStack P) (schemeStack P) :=
      HodgeAtoms.schemeStackMap (𝟙 P)
    let k : StackInGroupoids.Hom (schemeStack P) (ofAlgSpace MW) := ofPresheafHom β
    have hm₀ : Pseudofunctor.StrongTrans.Modification
        (m.vcomp k) k := by
      dsimp only [m]
      rw [HodgeAtoms.schemeStackMap_def]
      have h₀ : yoneda.map (𝟙 P) ≫ β = β :=
        (congrArg (fun n : yoneda.obj P ⟶ yoneda.obj P => n ≫ β) (yoneda.map_id P)).trans
          (Category.id_comp β)
      dsimp only [k]
      exact h₀ ▸ (Pseudofunctor.ofPresheafMapComp (yoneda.map (𝟙 P)) β).inv.as
    have hm : Pseudofunctor.StrongTrans.Modification
        (m.vcomp k) (aP.vcomp πW) := hβ.symm ▸ hm₀
    rw [← StackPoints.ofScheme_eq_of_modification hm y,
      ← stackPointsMap_ofScheme_comp m k]
    have hv := coarseOpenPointMap_schemeStackMap_ofPresheafHom β (𝟙 P) y
    have hid : (𝟙 P : P ⟶ P) y = y := rfl
    exact (he k _).symm.trans
      (congrArg e (hv.trans (congrArg (fun z : P => Points.map β (schemePoint P z)) hid)))
  have hchart : StackPoints.ofScheme aP w = StackPoints.ofScheme aW x := by
    have he : StackPoints.ofScheme aP w = StackPoints.ofScheme aW (l w) := by
      dsimp only [aP]
      rw [HodgeAtoms.schemeStackMap_def]
      exact StackPoints.ofScheme_precomp aW l w
    exact he.trans (congrArg (StackPoints.ofScheme aW) hw)
  have hclosure := coarseChartPointGenericClosure W V q hdense U_W U_V A B h sV g
    hUW hUV hUVne hA hB hdh hdsV hdg hfinite f jA jB hπf hjA hjB hjAdense hgcomm
    aW aV haV hcart hcoarseV hposV hgenU x hx
  have hmem := coarseOpenPreimageGenericPointOfClosure W V q hdense U_W U_V A B h sV g
    hUW hUV hUVne hA hB hdh hdsV hdg hfinite f jA jB hπf hjA hjB hjAdense hgcomm
    aW aV haV hcart hcoarseV hposV hgenU x hx hclosure
  have hwRange : w ∈ Set.range r := by
    rw [← chartPreimage_eq_sndRange jA hjA.rep β]
    change Points.map β (schemePoint P w) ∈ Set.range (Points.map jA)
    rw [← hβpoints, hchart]
    erw [coarseOpenPointPreimage_eq_preimage (F := W.W.toStack) πW jA] at hmem
    exact hmem
  obtain ⟨z, hz⟩ := hwRange
  have haPt (y : R) : Points.map jA (schemePoint A (a y)) =
      Points.map β (schemePoint P (r y)) := by
    simpa only [pointsMap_comp, schemePoint_map] using
      congrArg (fun N => Points.map N (schemePoint R y)) hrep
  have haGeneric : a z = genericPoint A := by
    obtain ⟨e', he'⟩ := pointsAgreement_coarseOpenPointMap MW
    obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (W.W.toStackOver S)
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.1
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1 MW πW
      (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.2.1
    have hstk (y : StackPoints W.W.toStack) : stackPointsMap πW y = ec y := by
      refine StackPoints.ind (fun u => ?_) y
      change stackPointsMap πW (Quot.mk _ ⟨u.S, u.isSpecOfField, u.x⟩) =
        ec (Quot.mk _ ⟨u.S, u.isSpecOfField, u.x⟩)
      rw [stackPointsMap_mk, hec u]
    have himage : Points.map jA (schemePoint A (a z)) =
        e'.symm (ec (StackPoints.ofScheme aW x)) := by
      apply e'.injective
      rw [haPt, hz, ← hβpoints, hchart, e'.apply_symm_apply, he' πW, hstk] <;> rfl
    have hGen : IsGenericPoint (e'.symm (ec (StackPoints.ofScheme aW x))) Set.univ := by
      have H : IsGenericPoint (StackPoints.ofScheme aW x) Set.univ := hclosure
      let E : StackPoints W.W.toStack ≃ₜ Points MW.obj := ec.trans e'.symm
      have hImage : E '' (Set.univ : Set (StackPoints W.W.toStack)) = Set.univ :=
        Set.image_univ.trans E.surjective.range_eq
      have hE : closure (E '' (Set.univ : Set (StackPoints W.W.toStack))) = Set.univ :=
        (congrArg closure hImage).trans closure_univ
      exact hE ▸ H.image E.continuous
    have hopen := isOpenEmbedding_pointsMap_of_presheaf_isOpenImmersion jA hjA
    have hsp' := hGen.specializes (Set.mem_univ (Points.map jA (schemePoint A (genericPoint A))))
    rw [← himage] at hsp'
    have hsp : a z ⤳ genericPoint A := hopen.isInducing.specializes_iff.mp hsp'
    exact (hsp.antisymm (genericPoint_specializes _)).eq
  have hrfin : IsFinite (r ≫ p) := by
    have hsub : Subsingleton ↥(Spec B.functionField) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum B.functionField))
    have hsingle : p ⁻¹' {IsLocalRing.closedPoint B.functionField} = Set.univ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ, iff_true]
      exact hsub.elim _ _
    have hPfin : (Set.univ : Set P).Finite :=
      hsingle ▸ p.finite_preimage_singleton (IsLocalRing.closedPoint B.functionField)
    have hRfin : (Set.univ : Set R).Finite := by
      simpa only [Set.preimage_univ] using hPfin.preimage r.isOpenEmbedding.injective.injOn
    haveI : QuasiCompact (r ≫ p) :=
      ⟨fun O _ _ => (hRfin.subset (Set.subset_univ _)).isCompact⟩
    exact IsFinite.of_locallyQuasiFinite (r ≫ p)
  letI := hrfin
  have hβcomm : β ≫ γ = yoneda.map (l ≫ h ≫ sV) ≫ jB := by
    let u := HodgeAtoms.schemeStackMap l
    let v := HodgeAtoms.schemeStackMap h
    let φ := ofPresheafHom γ
    let ψ := ofPresheafHom (yoneda.map sV ≫ jB)
    obtain ⟨mπ⟩ := hπf
    obtain ⟨mc⟩ := hcart.twoCell
    obtain ⟨mV⟩ := hcoarseV
    have hstart : Pseudofunctor.StrongTrans.Modification
        (ofPresheafHom (β ≫ γ)) ((aP.vcomp πW).vcomp φ) :=
      hβ.symm ▸ (Pseudofunctor.ofPresheafMapComp β γ).hom.as
    have h₁ : Pseudofunctor.StrongTrans.Modification
        ((aP.vcomp πW).vcomp φ) (aP.vcomp (q.left.vcomp πV)) :=
      (Pseudofunctor.StrongTrans.associator aP πW φ).hom.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft aP ⟨mπ⟩).as)
    have h₂ : Pseudofunctor.StrongTrans.Modification
        (aP.vcomp (q.left.vcomp πV)) ((u.vcomp (aW.vcomp q.left)).vcomp πV) :=
      (Pseudofunctor.StrongTrans.associator aP q.left πV).inv.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerRight
          (Pseudofunctor.StrongTrans.associator u aW q.left).hom πV).as)
    have h₃ : Pseudofunctor.StrongTrans.Modification
        ((u.vcomp (aW.vcomp q.left)).vcomp πV) ((u.vcomp (v.vcomp aV)).vcomp πV) :=
      (Pseudofunctor.StrongTrans.whiskerRight
        (Pseudofunctor.StrongTrans.whiskerLeft u mc.hom) πV).as
    have h₄ : Pseudofunctor.StrongTrans.Modification
        ((u.vcomp (v.vcomp aV)).vcomp πV) (u.vcomp (v.vcomp (aV.vcomp πV))) :=
      (Pseudofunctor.StrongTrans.associator u (v.vcomp aV) πV).hom.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft u
          (Pseudofunctor.StrongTrans.associator v aV πV).hom).as)
    have h₅ : Pseudofunctor.StrongTrans.Modification
        (u.vcomp (v.vcomp (aV.vcomp πV))) (u.vcomp (v.vcomp ψ)) :=
      (Pseudofunctor.StrongTrans.whiskerLeft u
        (Pseudofunctor.StrongTrans.whiskerLeft v ⟨mV⟩)).as
    have h₆ : Pseudofunctor.StrongTrans.Modification
        (u.vcomp (v.vcomp ψ)) (ofPresheafHom (yoneda.map (l ≫ h ≫ sV) ≫ jB)) := by
      dsimp only [u, v, ψ]
      rw [HodgeAtoms.schemeStackMap_def, HodgeAtoms.schemeStackMap_def,
        Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      exact ((Pseudofunctor.StrongTrans.whiskerLeft
        (ofPresheafHom (yoneda.map l))
        (Pseudofunctor.ofPresheafMapComp (yoneda.map h) (yoneda.map sV ≫ jB)).inv).as).vcomp
        (Pseudofunctor.ofPresheafMapComp (yoneda.map l)
          (yoneda.map h ≫ yoneda.map sV ≫ jB)).inv.as
    exact Pseudofunctor.eq_of_ofPresheafMap_modification
      (hstart.vcomp (h₁.vcomp (h₂.vcomp (h₃.vcomp (h₄.vcomp (h₅.vcomp h₆))))))
  have hcomm : a ≫ g = (r ≫ p) ≫ i := by
    have hjBmono : Mono jB :=
      MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
        (MorphismProperty.relative_monotone (fun _ _ k hk => by
          haveI : IsOpenImmersion k := hk
          exact inferInstance) _ hjB)
    letI := hjBmono
    apply yoneda.map_injective
    apply (cancel_mono jB).mp
    rw [Functor.map_comp, Category.assoc, hgcomm, ← Category.assoc, hrep, Category.assoc, hβcomm,
      ← Category.assoc, ← Functor.map_comp]
    have heq : r ≫ l ≫ h ≫ sV = (r ≫ p) ≫ i := by
      have he : l ≫ t = p ≫ i := pullback.condition
      change r ≫ (l ≫ t) = (r ≫ p) ≫ i
      rw [he, Category.assoc]
    exact congrArg (fun k => yoneda.map k ≫ jB) heq
  exact finiteDimensional_functionField_of_finite_generic_lift g (r ≫ p) a z haGeneric hcomm

end HodgeAtoms.Stack
