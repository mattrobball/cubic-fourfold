module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_generic_point_image_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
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

/-- Coarse factorisation of a Cartesian chart pullback: the coarse
point of the pullback chart lies in the dense open `A` (its image
under `f` lies in the image of `B` by the Cartesian square and the
coarse compatibilities, and the inverse image of `B` under `f` is
contained in `A` on points), so the coarse map factors through the
open immersion `jA`, giving `sW : P ⟶ A` with `h ≫ sV = sW ≫ g` by
faithfulness of `yoneda` and monicity of `jB`. It is dominant: a
point of `P` over a point of `U_V` mapping to the generic point of
`B` lifts the generic stack point of `W` (which maps to the generic
stack point of `V`) through the Cartesian square, so its coarse
point is the generic point of the coarse space of `W`, which lies in
the dense open `A`. Step of `genericFibrePullbackChart`. -/
@[blueprint "stack_generic_fiber_pullback_coarse"]
theorem genericFibrePullbackCoarseFactor {K : Type u} [Field K]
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
    (A B : Scheme.{u}) [IsIntegral A] [IsIntegral B] (g : A ⟶ B) [IsDominant g]
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶ (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjAopen : (@IsOpenImmersion).presheaf jA) (hjAdense : DenseRange (Points.map jA))
    (hjBopen : (@IsOpenImmersion).presheaf jB) (hjBdense : DenseRange (Points.map jB))
    (hsq : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (hmodq : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hpre : (Points.map f.left.hom) ⁻¹' Set.range (Points.map jB) ⊆
      Set.range (Points.map jA))
    (U_V : Scheme.{u}) [IsReduced U_V]
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (haVet : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (sV : U_V ⟶ B) [IsDominant sV]
    (hmodV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB))))
    (P : Scheme.{u}) (h : P ⟶ U_V)
    (aW : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV) :
    ∃ sW : P ⟶ A,
      IsDominant sW ∧ h ≫ sV = sW ≫ g ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (aW.vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sW ≫ jA))) := by
  classical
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
  obtain ⟨β, hβ⟩ := Pseudofunctor.exists_eq_ofPresheafMap (aW.vcomp πW)
  let R : Scheme.{u} := hjAopen.rep.pullback β
  let r : R ⟶ P := hjAopen.rep.snd β
  let a : R ⟶ A := hjAopen.rep.fst' β
  have hr : IsOpenImmersion r := hjAopen.property_snd β
  letI := hr
  have hrep : yoneda.map a ≫ jA = yoneda.map r ≫ β := by
    simpa only [a, r, hjAopen.rep.map_fst' β] using hjAopen.rep.w β
  have hβpoints (y : P) :
      coarseOpenPointMap πW (StackPoints.ofScheme aW y) = Points.map β (schemePoint P y) := by
    obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap MW
    apply e.injective
    rw [he πW _, stackPointsMap_ofScheme_comp aW πW]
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
        (m.vcomp k) (aW.vcomp πW) := hβ.symm ▸ hm₀
    rw [← StackPoints.ofScheme_eq_of_modification hm y,
      ← stackPointsMap_ofScheme_comp m k]
    have hv := coarseOpenPointMap_schemeStackMap_ofPresheafHom β (𝟙 P) y
    have hid : (𝟙 P : P ⟶ P) y = y := rfl
    exact (he k _).symm.trans
      (congrArg e (hv.trans (congrArg (fun z : P => Points.map β (schemePoint P z)) hid)))
  have hβcomm : β ≫ γ = yoneda.map (h ≫ sV) ≫ jB := by
    let v := HodgeAtoms.schemeStackMap h
    let φ := ofPresheafHom γ
    let ψ := ofPresheafHom (yoneda.map sV ≫ jB)
    obtain ⟨mπ⟩ := hmodq
    obtain ⟨mc⟩ := hcart.twoCell
    obtain ⟨mV⟩ := hmodV
    have hstart : Pseudofunctor.StrongTrans.Modification
        (ofPresheafHom (β ≫ γ)) ((aW.vcomp πW).vcomp φ) :=
      hβ.symm ▸ (Pseudofunctor.ofPresheafMapComp β γ).hom.as
    have h₁ : Pseudofunctor.StrongTrans.Modification
        ((aW.vcomp πW).vcomp φ) (aW.vcomp (q.left.vcomp πV)) :=
      (Pseudofunctor.StrongTrans.associator aW πW φ).hom.as.vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft aW ⟨mπ⟩).as)
    have h₂ : Pseudofunctor.StrongTrans.Modification
        (aW.vcomp (q.left.vcomp πV)) (v.vcomp (aV.vcomp πV)) :=
      (Pseudofunctor.StrongTrans.associator aW q.left πV).inv.as.vcomp
        (((Pseudofunctor.StrongTrans.whiskerRight mc.hom πV).as).vcomp
          (Pseudofunctor.StrongTrans.associator v aV πV).hom.as)
    have h₃ : Pseudofunctor.StrongTrans.Modification
        (v.vcomp (aV.vcomp πV)) (v.vcomp ψ) :=
      (Pseudofunctor.StrongTrans.whiskerLeft v ⟨mV⟩).as
    have h₄ : Pseudofunctor.StrongTrans.Modification
        (v.vcomp ψ) (ofPresheafHom (yoneda.map (h ≫ sV) ≫ jB)) := by
      dsimp only [v, ψ]
      rw [HodgeAtoms.schemeStackMap_def, Functor.map_comp, Category.assoc]
      exact (Pseudofunctor.ofPresheafMapComp (yoneda.map h) (yoneda.map sV ≫ jB)).inv.as
    exact Pseudofunctor.eq_of_ofPresheafMap_modification
      (hstart.vcomp (h₁.vcomp (h₂.vcomp (h₃.vcomp h₄))))
  have hrSurj : Function.Surjective r := by
    intro y
    have hmem : Points.map γ (Points.map β (schemePoint P y)) ∈
        Set.range (Points.map jB) := by
      rw [← pointsMap_comp, hβcomm, pointsMap_comp, schemePoint_map]
      exact Set.mem_range_self _
    have hmemA : Points.map β (schemePoint P y) ∈ Set.range (Points.map jA) :=
      hpre hmem
    have h : y ∈ Set.range r := by
      rw [← chartPreimage_eq_sndRange jA hjAopen.rep β]
      change Points.map β (schemePoint P y) ∈ Set.range (Points.map jA)
      exact hmemA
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
  have hgenW : ∃ y : P, closure {StackPoints.ofScheme aW y} = Set.univ := by
    haveI : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
    haveI : QuasiSober (StackPoints W.W.toStack) :=
      stackPoints_quasiSober (W.W.toStackOver S)
        ⟨(selectedCoarseDenseAffineOpen S W).2.2.2.2.1,
          (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.1,
          (selectedCoarseDenseAffineOpen S W).2.2.2.2.2.2.1⟩
    have hneP : Nonempty P := by
      haveI : IsDominant sV := inferInstance
      haveI : Nonempty B := ⟨genericPoint B⟩
      obtain ⟨u⟩ := sV.denseRange.nonempty
      letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology _
      have hclosed := genericChartPullbackGenericPointImageClosed W V q hq
      have huniv : closure {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} =
          Set.univ := hdense.closure_eq
      rw [hclosed.closure_eq] at huniv
      have hmem : StackPoints.ofScheme aV u ∈
          {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
        rw [huniv]
        exact Set.mem_univ _
      obtain ⟨a, ha⟩ := hmem
      set rW : StackInGroupoids.Hom (schemeStack a.S) V.W.toStack :=
        pointTrans V.W.toStack.toSchPseudofunctor a.S
          ((q.left.app ⟨op a.S⟩).toFunctor.obj a.x) with hrW
      obtain ⟨y0⟩ : Nonempty a.S := by
        obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
        letI := hK.toField
        exact ⟨e.inv (IsLocalRing.closedPoint K)⟩
      have hrw : StackPoints.ofScheme rW y0 =
          (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) := by
        rw [StackPoints.ofScheme_eq_ofObj, hrW, StackPoints.ofObj_eq_quot_mk,
          ← StackPoints.mk_eq_quot_mk]
        refine StackPoints.sound (StackPoints.rel_iff.mpr ⟨Spec (a.S.residueField y0),
          ⟨a.S.residueField y0, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
          a.S.fromSpecResidueField y0, ⟨?_⟩⟩)
        let F := V.W.toStack.toSchPseudofunctor
        let eId : ∀ {T : Scheme.{u}} (z : F.obj ⟨op T⟩),
            (F.map (𝟙 T).op.toLoc).toFunctor.obj z ≅ z := fun z =>
          ⟨(Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).hom.app z,
            (Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).inv.app z, by simp, by simp⟩
        exact (eId _).trans
          ((F.map (a.S.fromSpecResidueField y0).op.toLoc).toFunctor.mapIso (eId _))
      have hEq : StackPoints.ofScheme aV u = StackPoints.ofScheme rW y0 := by
        rw [hrw]
        exact ha
      obtain ⟨L, _hL, iU, jW, hiU, _hjW, ⟨hisoV⟩⟩ :=
        pointedEtaleChartRefinementCommonFieldPoint aV rW u y0 hEq
      obtain ⟨⟨_h1, _h2, _h3, apex, fst, snd, comm, hequiv⟩, hapex, hf, hs⟩ := hcart
      subst hapex
      have hfst : fst = aW := eq_of_heq hf
      subst hfst
      have hsnd : snd = HodgeAtoms.schemeStackMap h := eq_of_heq hs
      subst hsnd
      set wL : W.W.toStack.toSchPseudofunctor.obj ⟨op L⟩ :=
        (W.W.toStack.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj a.x with hwL
      have hrWobj : (rW.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jW)) =
          (V.W.toStack.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj
            ((q.left.app ⟨op a.S⟩).toFunctor.obj a.x) := rfl
      rw [hrWobj] at hisoV
      have hiso : (q.left.app ⟨op L⟩).toFunctor.obj wL ≅
          (aV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU)) :=
        (q.left.naturalityObjIso jW.op.toLoc a.x).trans hisoV.symm
      have hess := (hequiv (op L)).essSurj
      obtain ⟨pL, ⟨e⟩⟩ := hess.mem_essImage
        { fst := wL
          snd := ULift.up (Discrete.mk iU)
          iso := hiso }
      set ℓ : L ⟶ P := pL.down.as with hℓdef
      obtain ⟨l0⟩ : Nonempty L := by
        obtain ⟨K, hK, ⟨eL⟩⟩ := _hL
        letI := hK.toField
        exact ⟨eL.inv (IsLocalRing.closedPoint K)⟩
      exact ⟨ℓ l0⟩
    obtain ⟨y0⟩ := hneP
    have haWEt := isRepresentableWith_etale_of_twoCartesian h q.left aW aV haVet hcart
    have hopen : IsOpen (Set.range (StackPoints.ofScheme aW)) := by
      simpa only [Set.image_univ] using etaleChart_isOpenMap aW haWEt Set.univ isOpen_univ
    have hη : genericPoint (StackPoints W.W.toStack) ∈
        Set.range (StackPoints.ofScheme aW) :=
      (genericPoint_specializes (StackPoints.ofScheme aW y0)).mem_open hopen ⟨y0, rfl⟩
    obtain ⟨z, hz⟩ := hη
    refine ⟨z, ?_⟩
    rw [hz]
    exact genericPoint_closure _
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
        e'.symm (ec (StackPoints.ofScheme aW y)) := by
      apply e'.injective
      have hf : Points.map jA (schemePoint A (sW y)) =
          Points.map β (schemePoint P y) := by
        have H := congrArg (fun N => Points.map N (schemePoint P y)) hWfactor
        simpa only [pointsMap_comp, schemePoint_map] using H
      rw [hf, ← hβpoints, e'.apply_symm_apply, he' πW, hstk] <;> rfl
    have hGen : IsGenericPoint (e'.symm (ec (StackPoints.ofScheme aW y))) Set.univ := by
      have H : IsGenericPoint (StackPoints.ofScheme aW y) Set.univ := hclosure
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
      MorphismProperty.comp_mem _ _ _ hiΩ hjAopen
    have he : (Set.univ ∩ Set.range (Points.map (jΩ ≫ jA))).Nonempty := by
      let tΩ : Ω.toScheme := ⟨t, ht⟩
      exact ⟨Points.map (jΩ ≫ jA) (schemePoint Ω.toScheme tΩ),
        Set.mem_univ _, Set.mem_range_self _⟩
    obtain ⟨w, hw⟩ := (hGen.mem_open_set_iff (presheafOpen_range_isOpen _ hjΩ)).mpr he
    have hpre' : sW y ∈ Set.range (hiΩ.rep.snd (𝟙 (yoneda.obj A))) := by
      rw [← chartPreimage_eq_sndRange jΩ hiΩ.rep (𝟙 (yoneda.obj A))]
      change Points.map (𝟙 (yoneda.obj A)) (schemePoint A (sW y)) ∈ Set.range (Points.map jΩ)
      rw [pointsMap_id]
      rw [← himage, pointsMap_comp] at hw
      exact ⟨w, (pointsMap_injective_of_presheaf_isOpenImmersion hjAopen) hw⟩
    obtain ⟨w', hw'⟩ := hpre'
    let x := hiΩ.rep.fst' (𝟙 (yoneda.obj A)) w'
    have hc : hiΩ.rep.fst' (𝟙 (yoneda.obj A)) ≫ Ω.ι =
        hiΩ.rep.snd (𝟙 (yoneda.obj A)) := by
      apply yoneda.map_injective
      simpa only [Functor.map_comp, hiΩ.rep.map_fst', Category.comp_id] using
        hiΩ.rep.w (𝟙 (yoneda.obj A))
    have hx : Ω.ι x = sW y :=
      (congrArg (fun k => k w') hc).trans hw'
    exact ⟨sW y, hx ▸ x.property, Set.mem_range_self y⟩
  have hcomm : h ≫ sV = sW ≫ g := by
    haveI : Mono jB :=
      MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
        (MorphismProperty.relative_monotone (fun _ _ k hk => by
          haveI : IsOpenImmersion k := hk
          exact inferInstance) _ hjBopen)
    apply yoneda.map_injective
    apply (cancel_mono jB).mp
    calc
      yoneda.map (h ≫ sV) ≫ jB = β ≫ γ := hβcomm.symm
      _ = yoneda.map sW ≫ (jA ≫ γ) := by rw [← Category.assoc, hWfactor]
      _ = yoneda.map (sW ≫ g) ≫ jB := by
        rw [← hsq]
        simp only [Functor.map_comp, Category.assoc]
  refine ⟨sW, hWdom, hcomm, ⟨?_⟩⟩
  have hβ' : aW.vcomp πW = ofPresheafHom (yoneda.map sW ≫ jA) :=
    hβ.trans (congrArg (fun L => ofPresheafHom L) hWfactor.symm)
  exact (hβ'.symm ▸ Pseudofunctor.StrongTrans.Modification.id _)

end HodgeAtoms.Stack
