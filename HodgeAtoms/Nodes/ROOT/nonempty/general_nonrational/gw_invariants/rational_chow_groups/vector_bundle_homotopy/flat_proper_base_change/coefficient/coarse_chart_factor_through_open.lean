module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_point_map_scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Coarse factorisation of the restricted `W`-chart through the coarse
open `A`, compatible with `g`: given restricted charts forming a
2-Cartesian square over `q`, the coarse compatibility
`π_W ≫ f ≅ q ≫ π_V`, the presheaf open immersions `jA`, `jB` with
`jA` of dense range on points, the identity
`yoneda.map g ≫ jB = jA ≫ f`, the coarse factorisation of the restricted
`V`-chart through `jB` via `sV'`, every coarse point of the restricted
`W`-chart lying in the image of `jA` (the conclusion of
`finiteCoarseShrinkOpens_exists`), and a point of the restricted
`W`-chart whose stack point is generic in `|W|` (`hgenW`, supplied in the
intended application by `restrictedChartGenericPoint_exists`), the
factorisation through the representable open immersion `jA` of
`chartRegularRep_openRestriction_factorThrough` gives
`sW : ΩW ⟶ A` with `aW'` coarse-equivalent to `sW` followed by `jA`; it is
dominant since the point of `hgenW` maps to the generic coarse point and
`jA` is a dense open immersion, and
`h' ≫ sV' = sW ≫ g` as scheme maps by faithfulness of `yoneda` and
monicity of the open immersion `jB`, transporting the two coarse
factorisations and `hπf` around the 2-Cartesian square and using `hgcomm`.
Step of `genericFiberCoarseLiftChart_exists`. -/
@[blueprint "coarse_chart_factor_through_open"]
theorem coarseChartFactorThroughOpen_exists {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (U_W U_V A B : Scheme.{u})
    (h : U_W ⟶ U_V) (sV : U_V ⟶ B) (g : A ⟶ B)
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶
      (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (hjAdense : DenseRange (Points.map jA))
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (ΩW : U_W.Opens) (ΩV : U_V.Opens) (h' : ΩW.toScheme ⟶ ΩV.toScheme)
    (hfact : ΩW.ι ≫ h = h' ≫ ΩV.ι)
    (sV' : ΩV.toScheme ⟶ B) (hsV' : sV' = ΩV.ι ≫ sV)
    (aW' : StackInGroupoids.Hom (schemeStack ΩW.toScheme) W.W.toStack)
    (aV' : StackInGroupoids.Hom (schemeStack ΩV.toScheme) V.W.toStack)
    (hcart' : IsTwoCartesian aW' (HodgeAtoms.schemeStackMap h') q.left aV')
    (hcoarseV' : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV'.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV' ≫ jB))))
    (hland : ∀ y : ΩW.toScheme,
      StackPoints.ofScheme aW' y ∈
        coarseOpenPointPreimage (M := (selectedCoarseDenseAffineOpen S W).1.left.obj)
          (selectedCoarseDenseAffineOpen S W).2.1.left jA)
    (hgenW : ∃ y : ΩW.toScheme,
      closure {StackPoints.ofScheme aW' y} = Set.univ) :
    ∃ sW : ΩW.toScheme ⟶ A,
      IsDominant sW ∧ h' ≫ sV' = sW ≫ g ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aW'.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) := by
  classical
  let P := ΩW.toScheme
  let aP : StackInGroupoids.Hom (schemeStack P) W.W.toStack := aW'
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
  have hrSurj : Function.Surjective r := by
    intro y
    have hm := hland y
    have h : y ∈ Set.range r := by
      rw [← chartPreimage_eq_sndRange jA hjA.rep β]
      change Points.map β (schemePoint P y) ∈ Set.range (Points.map jA)
      rw [← hβpoints]
      erw [coarseOpenPointPreimage_eq_preimage (F := W.W.toStack) πW jA] at hm
      exact hm
    exact h
  haveI : IsIso r := (isIso_iff_isOpenImmersion_and_surjective r).2 ⟨hr, ⟨hrSurj⟩⟩
  let sW := inv r ≫ a
  have hWfactor : yoneda.map sW ≫ jA = β := by
    change yoneda.map (inv r ≫ a) ≫ jA = β
    calc
      yoneda.map (inv r ≫ a) ≫ jA = yoneda.map (inv r) ≫ (yoneda.map a ≫ jA) := by
        rw [Functor.map_comp, Category.assoc]
      _ = yoneda.map (inv r ≫ r) ≫ β := by
        rw [hrep, Functor.map_comp, Category.assoc]
      _ = β := by
        rw [IsIso.inv_hom_id]
        exact (congrArg (fun n : yoneda.obj P ⟶ yoneda.obj P => n ≫ β)
          (yoneda.map_id P)).trans (Category.id_comp β)
  have hWdom : IsDominant sW := by
    obtain ⟨y, hclosure⟩ := hgenW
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
    have himage : Points.map jA (schemePoint A (sW y)) =
        e'.symm (ec (StackPoints.ofScheme aP y)) := by
      apply e'.injective
      have hf : Points.map jA (schemePoint A (sW y)) =
          Points.map β (schemePoint P y) := by
        have H := congrArg (fun N => Points.map N (schemePoint P y)) hWfactor
        simpa only [pointsMap_comp, schemePoint_map] using H
      rw [hf, ← hβpoints, e'.apply_symm_apply, he' πW, hstk] <;> rfl
    have hGen : IsGenericPoint (e'.symm (ec (StackPoints.ofScheme aP y))) Set.univ := by
      have H : IsGenericPoint (StackPoints.ofScheme aP y) Set.univ := hclosure
      let E : StackPoints W.W.toStack ≃ₜ Points MW.obj := ec.trans e'.symm
      have hImage : E '' (Set.univ : Set (StackPoints W.W.toStack)) = Set.univ :=
        Set.image_univ.trans E.surjective.range_eq
      have hE : closure (E '' (Set.univ : Set (StackPoints W.W.toStack))) = Set.univ :=
        (congrArg closure hImage).trans closure_univ
      exact hE ▸ H.image E.continuous
    refine ⟨dense_iff_inter_open.mpr ?_⟩
    intro O hO hne
    obtain ⟨t, ht⟩ := hne
    let Ω : A.Opens := ⟨O, hO⟩
    let jΩ := yoneda.map Ω.ι
    have hiΩ : (@IsOpenImmersion).presheaf jΩ :=
      MorphismProperty.relative_map (F := yoneda)
        (inferInstanceAs (IsOpenImmersion Ω.ι))
    have hjΩ : (@IsOpenImmersion).presheaf (jΩ ≫ jA) :=
      MorphismProperty.comp_mem _ _ _ hiΩ hjA
    have he : (Set.univ ∩ Set.range (Points.map (jΩ ≫ jA))).Nonempty := by
      let tΩ : Ω.toScheme := ⟨t, ht⟩
      exact ⟨Points.map (jΩ ≫ jA) (schemePoint Ω.toScheme tΩ),
        Set.mem_univ _, Set.mem_range_self _⟩
    obtain ⟨w, hw⟩ := (hGen.mem_open_set_iff (presheafOpen_range_isOpen _ hjΩ)).mpr he
    have hpre : sW y ∈ Set.range (hiΩ.rep.snd (𝟙 (yoneda.obj A))) := by
      rw [← chartPreimage_eq_sndRange jΩ hiΩ.rep (𝟙 (yoneda.obj A))]
      change Points.map (𝟙 (yoneda.obj A)) (schemePoint A (sW y)) ∈ Set.range (Points.map jΩ)
      rw [pointsMap_id]
      rw [← himage, pointsMap_comp] at hw
      exact ⟨w, (pointsMap_injective_of_presheaf_isOpenImmersion hjA) hw⟩
    obtain ⟨w', hw'⟩ := hpre
    let x := hiΩ.rep.fst' (𝟙 (yoneda.obj A)) w'
    have hc : hiΩ.rep.fst' (𝟙 (yoneda.obj A)) ≫ Ω.ι =
        hiΩ.rep.snd (𝟙 (yoneda.obj A)) := by
      apply yoneda.map_injective
      simpa only [Functor.map_comp, hiΩ.rep.map_fst', Category.comp_id] using
        hiΩ.rep.w (𝟙 (yoneda.obj A))
    have hx : Ω.ι x = sW y :=
      (congrArg (fun k => k w') hc).trans hw'
    exact ⟨sW y, hx ▸ x.property, Set.mem_range_self y⟩
  have hβcomm : β ≫ γ = yoneda.map (h' ≫ sV') ≫ jB := by
    let v := HodgeAtoms.schemeStackMap h'
    let φ := ofPresheafHom γ
    let ψ := ofPresheafHom (yoneda.map sV' ≫ jB)
    obtain ⟨mπ⟩ := hπf
    obtain ⟨mc⟩ := hcart'.twoCell
    obtain ⟨mV⟩ := hcoarseV'
    have hstart : Pseudofunctor.StrongTrans.Modification
        (ofPresheafHom (β ≫ γ)) ((aP.vcomp πW).vcomp φ) :=
      hβ.symm ▸ (Pseudofunctor.ofPresheafMapComp β γ).hom.as
    have h₁ : Pseudofunctor.StrongTrans.Modification
        ((aP.vcomp πW).vcomp φ) (aP.vcomp (q.left.vcomp πV)) :=
      (Pseudofunctor.StrongTrans.associator aP πW φ).hom.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft aP ⟨mπ⟩).as)
    have h₂ : Pseudofunctor.StrongTrans.Modification
        (aP.vcomp (q.left.vcomp πV)) (v.vcomp (aV'.vcomp πV)) :=
      (Pseudofunctor.StrongTrans.associator aP q.left πV).inv.as.vcomp
        (((Pseudofunctor.StrongTrans.whiskerRight mc.hom πV).as).vcomp
          (Pseudofunctor.StrongTrans.associator v aV' πV).hom.as)
    have h₃ : Pseudofunctor.StrongTrans.Modification
        (v.vcomp (aV'.vcomp πV)) (v.vcomp ψ) :=
      (Pseudofunctor.StrongTrans.whiskerLeft v ⟨mV⟩).as
    have h₄ : Pseudofunctor.StrongTrans.Modification
        (v.vcomp ψ) (ofPresheafHom (yoneda.map (h' ≫ sV') ≫ jB)) := by
      dsimp only [v, ψ]
      rw [HodgeAtoms.schemeStackMap_def, Functor.map_comp, Category.assoc]
      exact (Pseudofunctor.ofPresheafMapComp (yoneda.map h') (yoneda.map sV' ≫ jB)).inv.as
    exact Pseudofunctor.eq_of_ofPresheafMap_modification
      (hstart.vcomp (h₁.vcomp (h₂.vcomp (h₃.vcomp h₄))))
  have hcomm : h' ≫ sV' = sW ≫ g := by
    haveI : Mono jB :=
      MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
        (MorphismProperty.relative_monotone (fun _ _ k hk => by
          haveI : IsOpenImmersion k := hk
          exact inferInstance) _ hjB)
    apply yoneda.map_injective
    apply (cancel_mono jB).mp
    calc
      yoneda.map (h' ≫ sV') ≫ jB = β ≫ γ := hβcomm.symm
      _ = yoneda.map sW ≫ (jA ≫ γ) := by rw [← Category.assoc, hWfactor]
      _ = yoneda.map (sW ≫ g) ≫ jB := by
        rw [← hgcomm]
        simp only [Functor.map_comp, Category.assoc]
  refine ⟨sW, hWdom, hcomm, ⟨?_⟩⟩
  have hβ' : aP.vcomp πW = ofPresheafHom (yoneda.map sW ≫ jA) :=
    hβ.trans (congrArg (fun L => ofPresheafHom L) hWfactor.symm)
  exact (hβ'.symm ▸ Pseudofunctor.StrongTrans.Modification.id _)

end HodgeAtoms.Stack
