module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_bijective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.two_fibre_product_snd_closed_of_scheme_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- In the coarse-pair setting, the dense open domain of a representative of a rational
section of `O_W` contains the coarse point preimage of some nonempty affine open of `V`:
shrinking the chart `V` to a nonempty affine open `U` whose points in `|W|` (over `j(U)`)
all lie in the domain of the representative. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_shrink"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeShrink {B : Scheme.{u}}
    (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (hd : DenseRange (Points.map j)) [IsIntegral V]
    (r : rationalSectionRepresentative W.W.toStack
      (SheafOfModules.unit (structureSheaf W.W.toStack.toSchPseudofunctor))) :
    ∃ (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
      (i : U.1 ⟶ V) (_ : IsOpenImmersion i),
      coarseOpenPointPreimage (M := M.obj) π (yoneda.map i ≫ j) ⊆ r.1.1 := by
  classical
  have hsurj : ∀ (T : Scheme.{u}) (p : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = p := by
    intro T p
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e : fp.S ≅ Spec (CommRingCat.of K) := e
    let s0 : fp.S := e.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace M)) :=
    dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)
  let f := Classical.choose (stackPoints_map_continuous π)
  have hf := Classical.choose_spec (stackPoints_map_continuous π)
  have hBij := coarseMap_pointsBijective_overBase (W.W.toStackOver X) hDM hSep hFT M π hc
  have hClosed : @IsClosedMap _ _
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology (ofAlgSpace M)) f := by
    have hsch : ∀ (U : Scheme.{u})
        (u : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace M)),
        @IsClosedMap _ _
          (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π u))
          (dmFiniteTypeProperStacks.pointsTopology (schemeStack U))
          (Classical.choose (stackPoints_map_continuous
            (X := twoFibreProductStack π u) (Y := schemeStack U)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π u))) := fun U u =>
      coarseMap_universallyClosed (W.W.toStackOver X) hDM hSep hFT M π hc U u
    let target : StackInGroupoids.{u} := ofAlgSpace M
    have hclosed := twoFibreProductSnd_isClosedMap_of_scheme
      (X := W.W.toStack) (Z := target) (T := target)
      (algebraicSpace_isArtinStack M) π (𝟙 target) hsch
    let fst : StackInGroupoids.Hom (twoFibreProductStack π (𝟙 target)) W.W.toStack :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π (𝟙 target)
    let snd : StackInGroupoids.Hom (twoFibreProductStack π (𝟙 target)) target :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π (𝟙 target)
    let fstMap := Classical.choose (stackPoints_map_continuous fst)
    have hfstMap_spec := Classical.choose_spec (stackPoints_map_continuous fst)
    let sndMap := Classical.choose (stackPoints_map_continuous snd)
    have hsndMap_spec := Classical.choose_spec (stackPoints_map_continuous snd)
    have hfst_surj : Function.Surjective fstMap := by
      intro q
      induction q using Quot.ind with
      | _ a =>
        rcases a with ⟨S, hS, x⟩
        let w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} π (𝟙 target)).obj ⟨op S⟩ :=
          ⟨x, (π.app ⟨op S⟩).toFunctor.obj x, Iso.refl _⟩
        refine ⟨Quot.mk _ ⟨S, hS, w⟩, ?_⟩
        exact hfstMap_spec.2 ⟨S, hS, w⟩
    have hcompat : ∀ z, f (fstMap z) = sndMap z := by
      intro z
      induction z using Quot.ind with
      | _ a =>
        rcases a with ⟨S, hS, w⟩
        have h1 : fstMap (Quot.mk _ ⟨S, hS, w⟩) =
            (Quot.mk _ ⟨S, hS, w.fst⟩ : StackPoints W.W.toStack) :=
          hfstMap_spec.2 ⟨S, hS, w⟩
        have h2 : f (Quot.mk _ ⟨S, hS, w.fst⟩ : StackPoints W.W.toStack) =
            Quot.mk _ ⟨S, hS, (π.app ⟨op S⟩).toFunctor.obj w.fst⟩ :=
          hf.2 ⟨S, hS, w.fst⟩
        have h3 : sndMap (Quot.mk _ ⟨S, hS, w⟩) = Quot.mk _ ⟨S, hS, w.snd⟩ :=
          hsndMap_spec.2 ⟨S, hS, w⟩
        have h4 : (Quot.mk _ ⟨S, hS, (π.app ⟨op S⟩).toFunctor.obj w.fst⟩ :
            StackPoints target) = Quot.mk _ ⟨S, hS, w.snd⟩ := by
          refine Quot.sound ⟨S, hS, 𝟙 S, 𝟙 S, ⟨?_⟩⟩
          exact (target.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso w.iso
        exact (congrArg f h1).trans (h2.trans (h4.trans h3.symm))
    intro s hs
    have hs' : @IsClosed _
        (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π (𝟙 target)))
        (fstMap ⁻¹' s) :=
      @IsClosed.preimage _ _
        (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack π (𝟙 target)))
        (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
        fstMap hfstMap_spec.1 s hs
    have himg : (f '' s : Set (dmFiniteTypeProperStacks.points target)) =
        sndMap '' (fstMap ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨z, rfl⟩ := hfst_surj x
        exact ⟨z, hx, (hcompat z).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨fstMap z, hz, hcompat z⟩
    exact (congrArg (@IsClosed _ (dmFiniteTypeProperStacks.pointsTopology target)) himg).mpr
      (hclosed _ hs')
  let eW : dmFiniteTypeProperStacks.points W.W.toStack ≃ₜ
      dmFiniteTypeProperStacks.points (ofAlgSpace M) :=
    Equiv.toHomeomorphOfContinuousClosed (Equiv.ofBijective f hBij) hf.1 hClosed
  let eA := Classical.choose (points_space_agreement_homeomorph M)
  have heA := Classical.choose_spec (points_space_agreement_homeomorph M)
  let H : dmFiniteTypeProperStacks.points W.W.toStack ≃ₜ Points M.obj :=
    eW.trans eA.symm
  have hHapply : ∀ q, H q = eA.symm (f q) := fun q => rfl
  have hH : ∀ q, H q = coarseOpenPointMap π q := by
    intro q
    rw [hHapply]
    change StackPoints W.W.toStack at q
    refine StackPoints.ind ?_ q
    intro a
    rcases a with ⟨S, hS, x⟩
    let aF : StackFieldPoint W.W.toStack.toSchPseudofunctor :=
      ⟨S, hS, x⟩
    let aM : FieldPoint M.obj :=
      ⟨S, hS, pt M.obj ((π.app ⟨op S⟩).toFunctor.obj x)⟩
    have hF : f (StackPoints.mk aF) = eA (Points.mk aM) := by
      calc
        f (StackPoints.mk aF) = f (Quot.mk _ aF) := by
          rw [StackPoints.mk_eq_quot_mk]
        _ = eA (Points.mk aM) := by
          rw [heA aM]
          exact hf.2 aF
    apply eA.injective
    calc
      eA (eA.symm (f (StackPoints.mk aF))) = f (StackPoints.mk aF) :=
        eA.apply_symm_apply _
      _ = eA (Points.mk aM) := hF
      _ = eA (coarseOpenPointMap π (StackPoints.mk aF)) := by
        congr 1
  have hAopen : IsOpen r.1.1 := r.1.2.1
  have hHAopen : IsOpen (H '' r.1.1) := H.isOpen_image.mpr hAopen
  have hRangeOpen : IsOpen (Set.range (Points.map j)) :=
    presheafOpen_range_isOpen j hj
  have hInter : ((H '' r.1.1) ∩ Set.range (Points.map j)).Nonempty := by
    obtain ⟨v⟩ := hV.2.1
    obtain ⟨w0, -⟩ := H.surjective (Points.map j (schemePoint V v))
    haveI : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) := ⟨w0⟩
    have hHAne : (H '' r.1.1).Nonempty := r.1.2.2.nonempty.image H
    exact Dense.inter_open_nonempty hd _ hHAopen hHAne
  obtain ⟨m0, hmHA, hmR⟩ := hInter
  obtain ⟨p0, hp0⟩ := hmR
  obtain ⟨v0, hv0⟩ := hsurj V p0
  have hSopen : IsOpen ((Points.map j) ⁻¹' (H '' r.1.1)) :=
    (pointsMap_continuous j).isOpen_preimage _ hHAopen
  have hv0S : v0 ∈ schemePoint V ⁻¹' ((Points.map j) ⁻¹' (H '' r.1.1)) := by
    show Points.map j (schemePoint V v0) ∈ H '' r.1.1
    rw [hv0, hp0]
    exact hmHA
  have hpreopen : IsOpen (schemePoint V ⁻¹' ((Points.map j) ⁻¹' (H '' r.1.1))) := by
    have h := isOpen_iSup_iff.mp hSopen V
    have h' := isOpen_iSup_iff.mp h (𝟙 (yoneda.obj V))
    rw [isOpen_coinduced] at h'
    simpa only [pointsMap_id] using h'
  let W0 : V.Opens :=
    ⟨schemePoint V ⁻¹' ((Points.map j) ⁻¹' (H '' r.1.1)), hpreopen⟩
  obtain ⟨W1, hW1aff, hv0W1, hW1sub⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (x := v0) (U := W0) hv0S
  refine ⟨⟨W1.toScheme, hW1aff, ⟨⟨v0, hv0W1⟩⟩⟩, W1.ι, inferInstance, ?_⟩
  intro w hw
  change coarseOpenPointMap π w ∈ Set.range (Points.map (yoneda.map W1.ι ≫ j)) at hw
  obtain ⟨p, hp⟩ := hw
  obtain ⟨u, hu⟩ := hsurj W1.toScheme p
  have h1 : Points.map j (schemePoint V (W1.ι u)) = coarseOpenPointMap π w := by
    rw [← hp, pointsMap_comp, ← hu, schemePoint_map]
  have huW : W1.ι u ∈ W0 := hW1sub u.2
  have huS : Points.map j (schemePoint V (W1.ι u)) ∈ H '' r.1.1 := huW
  obtain ⟨a, haA, haH⟩ := huS
  have haw : a = w := H.injective (by rw [haH, hH w, h1])
  exact haw ▸ haA

end HodgeAtoms.Stack
