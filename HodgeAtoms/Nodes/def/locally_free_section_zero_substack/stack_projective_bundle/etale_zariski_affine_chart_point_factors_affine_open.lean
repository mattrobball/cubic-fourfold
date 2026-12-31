module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction_site_functor
public import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.points.map

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Through every point of every chart of the small étale site of a scheme
there is an affine chart factoring through the chart of an affine open. -/
@[blueprint "etale_zariski_affine_chart_point_factors_affine_open"]
theorem etaleZariskiPointChartFactorsAffineOpen (P : Scheme.{u})
    (V : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
    (x : Points V.V.obj) :
    ∃ (Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
      (f : Z ⟶ V) (W : P.Opens),
      IsAffineEtaleObject Z ∧ IsAffineOpen W ∧
      Nonempty (Z ⟶ (zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
        (((schemeEtaleComparisonFunctor P).obj
          (Scheme.Etale.mk (𝟙 P))).object.v)
        (((schemeEtaleComparisonFunctor P).obj
          (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj W) ∧
      ∃ y : Points Z.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x := by
  have hspec : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ : Field K := hK.toField
    let e' : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun a b => ?_⟩, ⟨e'.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e' a, ← Scheme.hom_inv_apply e' b,
      Subsingleton.elim (e'.hom a) (e'.hom b)]
  have hgen : ∀ {T : Scheme.{u}} {b b' : FieldPoint (yoneda.obj T)},
      Relation.EqvGen (@Points.Rel (yoneda.obj T)) b b' →
        ∀ (g : b.S ⟶ T), g = b.x → ∀ (g' : b'.S ⟶ T), g' = b'.x →
          ∀ (s : b.S) (s' : b'.S), g s = g' s' := by
    intro T b b' h
    induction h with
    | rel u v huv =>
        obtain ⟨L, hL, i, j, hEq⟩ := huv
        obtain ⟨l⟩ := (hspec hL).2
        intro g hg g' hg' s s'
        subst hg
        subst hg'
        change i ≫ u.x = j ≫ v.x at hEq
        have hl : (i ≫ u.x) l = (j ≫ v.x) l := congrArg (fun φ : L ⟶ T => φ l) hEq
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hl
        have hs : i l = s := @Subsingleton.elim _ (hspec u.isSpecOfField).1 _ _
        have hs' : j l = s' := @Subsingleton.elim _ (hspec v.isSpecOfField).1 _ _
        rw [← hs, ← hs']
        exact hl
    | refl u =>
        intro g hg g' hg' s s'
        subst hg
        subst hg'
        rw [@Subsingleton.elim _ (hspec u.isSpecOfField).1 s s']
    | symm u v _ ih =>
        intro g hg g' hg' s' s
        exact (ih g' hg' g hg s s').symm
    | trans u v w _ _ ih1 ih2 =>
        intro g hg g'' hg'' s s''
        obtain ⟨s'⟩ := (hspec v.isSpecOfField).2
        exact (ih1 g hg (v.x : v.S ⟶ T) rfl s s').trans
          (ih2 (v.x : v.S ⟶ T) rfl g'' hg'' s' s'')
  have hchar : ∀ {T : Scheme.{u}} (y : Points (yoneda.obj T)), ∃ t : T,
      ∀ (b : FieldPoint (yoneda.obj T)), Points.mk b = y →
        ∀ (g : b.S ⟶ T), g = b.x → ∀ s : b.S, g s = t := by
    intro T y
    induction y using Points.ind with
    | mk b0 =>
        obtain ⟨s0⟩ := (hspec b0.isSpecOfField).2
        let ax : b0.S ⟶ T := b0.x
        exact ⟨ax s0, fun b hb g hg s => hgen (Points.eqvGen_of_mk_eq hb) g hg ax rfl s s0⟩
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack P).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶
        (show ULift (Discrete _) from N).down))
  obtain ⟨S0, a, ha⟩ := V.V.property.exists_etaleAtlas
  obtain ⟨i, y, hy⟩ := exists_affineCover_point_lift ha x
  let Si : Scheme.{u} := S0.affineCover.X i
  let c : Si ⟶ S0 := S0.affineCover.f i
  let φc : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj Si ⟶ V.V :=
    ObjectProperty.homMk (yoneda.map c ≫ a)
  have hpre_c : MorphismProperty.presheaf @Etale (yoneda.map c ≫ a) := by
    have hc : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun _ _ hf hg => by
        have := hf
        have := hg
        infer_instance⟩
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance) ha.etale
  have hφc : IsEtaleSpaceHom φc :=
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _ hpre_c)
  let av : V.V.obj ⟶ yoneda.obj P := homOfStrongTrans V.v
  let fP : Si ⟶ P := yonedaEquiv ((yoneda.map c ≫ a) ≫ av)
  have hfP : yoneda.map fP = (yoneda.map c ≫ a) ≫ av := by
    exact yonedaEquiv.symm_apply_apply _
  obtain ⟨tSi, htSi⟩ := hchar y
  obtain ⟨pP, hpP⟩ := hchar (Points.map av x)
  have hfP_t : fP tSi = pP := by
    obtain ⟨b, hb⟩ := Points.exists_rep y
    obtain ⟨sb⟩ := (hspec b.isSpecOfField).2
    have hb' : Points.mk ⟨b.S, b.isSpecOfField, b.x ≫ fP⟩ = Points.map av x := by
      have hmk : Points.mk ⟨b.S, b.isSpecOfField, b.x ≫ fP⟩ =
          Points.map (yoneda.map fP) y := by
        rw [← hb, Points.map_mk]
        rfl
      rw [hmk, hfP, pointsMap_comp, hy]
    have h1 : ((b.x : b.S ⟶ Si) ≫ fP) sb = pP := hpP _ hb' _ rfl sb
    rw [← htSi b hb _ rfl sb, ← Scheme.Hom.comp_apply]
    exact h1
  obtain ⟨W, hWaff, hpW, -⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
      (TopologicalSpace.Opens.mem_top pP)
  have htpre : tSi ∈ fP ⁻¹ᵁ W := by
    change fP tSi ∈ W
    rw [hfP_t]
    exact hpW
  obtain ⟨Aopen, hAaff, htSiA, hAle⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp Si.isBasis_affineOpens
      (U := fP ⁻¹ᵁ W) htpre
  let AS : Scheme.{u} := Scheme.Opens.toScheme Aopen
  let WS : Scheme.{u} := Scheme.Opens.toScheme W
  let fA : AS ⟶ P := (Scheme.Opens.ι Aopen) ≫ fP
  have hrange : Set.range ⇑fA ⊆ Set.range ⇑(Scheme.Opens.ι W) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨fA s, hAle s.2⟩, rfl⟩
  let hAW : AS ⟶ WS := IsOpenImmersion.lift (Scheme.Opens.ι W) fA hrange
  have hAW_fac : hAW ≫ (Scheme.Opens.ι W) = fA := IsOpenImmersion.lift_fac _ _ _
  let φA : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj AS ⟶ V.V :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map (Scheme.Opens.ι Aopen) ≫ φc
  have hφA_hom : φA.hom = yoneda.map (Scheme.Opens.ι Aopen) ≫ yoneda.map c ≫ a := by
    rfl
  have hpre_A : MorphismProperty.presheaf @Etale φA.hom := by
    rw [hφA_hom]
    have hc : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      ⟨fun _ _ hf hg => by
        have := hf
        have := hg
        infer_instance⟩
    have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (P := @Etale.{u}) (F := yoneda)
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance)
      (MorphismProperty.comp_mem _ _ _
        (MorphismProperty.relative_map (P := @Etale) (F := yoneda) inferInstance)
        ha.etale)
  have hφA : IsEtaleSpaceHom φA :=
    (isEtaleSpaceHom_iff _).2 (isRepresentableEtale_of_presheaf _ hpre_A)
  let Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor :=
    { V := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj AS
      v := (CategoryTheory.Pseudofunctor.ofPresheafMap φA.hom ≫
        (V.v : (ofAlgSpace V.V).toSchPseudofunctor ⟶
          (schemeStack P).toSchPseudofunctor) :
          (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj AS)).toSchPseudofunctor ⟶
            (schemeStack P).toSchPseudofunctor)
      isEtale := compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).1 hφA) V.isEtale }
  let fhom : Z ⟶ V := (⟨φA, Iso.refl _⟩ : EtaleSiteHom Z V)
  let CW : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor :=
    (zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
      (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object.v)
      (((schemeEtaleComparisonFunctor P).obj
        (Scheme.Etale.mk (𝟙 P))).object.isEtale)).obj W
  let φg : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj AS ⟶ CW.V :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map hAW
  have hφg_hom : φg.hom = yoneda.map hAW := by
    rfl
  have hCWv : CW.v = (ofPresheafHom (yoneda.map (Scheme.Opens.ι W))).vcomp
      (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object.v) :=
    zariskiRestrictionObj_v ((schemeStack P).toSchPseudofunctor) P
      (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object.v)
      (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object.isEtale) W
  let ghom : Z ⟶ CW := EtaleSiteHom.ofComponents φg (fun T x => eqToIso (by
    have hmorph : av.app T (φA.hom.app T x) = x ≫ fA := by
      have h2 : (yoneda.map fP).app T ((yoneda.map (Scheme.Opens.ι Aopen)).app T x) =
          av.app T (a.app T ((yoneda.map c).app T
            ((yoneda.map (Scheme.Opens.ι Aopen)).app T x))) := by
        have h3 := ConcreteCategory.congr_hom (congrArg (fun ψ => ψ.app T) hfP)
          ((yoneda.map (Scheme.Opens.ι Aopen)).app T x)
        simpa only [NatTrans.comp_app_apply] using h3
      rw [hφA_hom]
      show av.app T (a.app T ((yoneda.map c).app T
        ((yoneda.map (Scheme.Opens.ι Aopen)).app T x))) = x ≫ fA
      rw [← h2]
      show (x ≫ (Scheme.Opens.ι Aopen)) ≫ fP = x ≫ fA
      exact Category.assoc _ _ _
    have hobj : (Z.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)) =
        ULift.up (Discrete.mk (x ≫ fA)) :=
      congrArg (fun y : T.unop ⟶ P => ULift.up (Discrete.mk y)) hmorph
    have hmorph2 : ((CW.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (φg.hom.app T x)))).down.as = x ≫ fA := by
      rw [hCWv, schemeEtaleComparisonFunctor_id_obj_v]
      let xm : T.unop ⟶ AS := x
      show ((xm ≫ hAW) ≫ (Scheme.Opens.ι W)) = xm ≫ fA
      rw [Category.assoc, hAW_fac]
    have hobj2 : (CW.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (φg.hom.app T x))) =
        ULift.up (Discrete.mk (x ≫ fA)) :=
      congrArg (fun y : T.unop ⟶ P => ULift.up (Discrete.mk y)) hmorph2
    rw [hobj, hobj2])) (fun _ _ => (hsub _ _ _).elim _ _)
  obtain ⟨b, hb⟩ := Points.exists_rep y
  let bA : b.S ⟶ AS := IsOpenImmersion.lift (Scheme.Opens.ι Aopen) (b.x : b.S ⟶ Si) (by
    rintro _ ⟨s, rfl⟩
    exact ⟨⟨tSi, htSiA⟩, (htSi b hb _ rfl s).symm⟩)
  have hbA_fac : bA ≫ (Scheme.Opens.ι Aopen) = (b.x : b.S ⟶ Si) := IsOpenImmersion.lift_fac _ _ _
  let yZ : Points Z.V.obj := Points.mk ⟨b.S, b.isSpecOfField, bA⟩
  have hpoint : Points.map (EtaleSiteHom.φ fhom).hom yZ = x := by
    show Points.map φA.hom yZ = x
    have hmapι : Points.map (yoneda.map (Scheme.Opens.ι Aopen)) yZ = Points.mk b := by
      show Points.map (yoneda.map (Scheme.Opens.ι Aopen)) (Points.mk ⟨b.S, b.isSpecOfField, bA⟩) =
        Points.mk b
      rw [Points.map_mk]
      congr 1
      show (⟨b.S, b.isSpecOfField, bA ≫ (Scheme.Opens.ι Aopen)⟩ : FieldPoint (yoneda.obj Si)) = b
      rw [hbA_fac]
    calc Points.map φA.hom yZ
        = Points.map (yoneda.map c ≫ a)
            (Points.map (yoneda.map (Scheme.Opens.ι Aopen)) yZ) := by
          rw [hφA_hom]
          exact pointsMap_comp _ _ _
      _ = Points.map (yoneda.map c ≫ a) (Points.mk b) := by rw [hmapι]
      _ = x := by rw [hb]; exact hy
  exact ⟨Z, fhom, W, ⟨AS, hAaff, ⟨Iso.refl _⟩⟩, hWaff, ⟨ghom⟩, yZ, hpoint⟩

end HodgeAtoms.SchemeEtaleZariski
