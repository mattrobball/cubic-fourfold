module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import Mathlib.AlgebraicGeometry.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A point of an étale atlas of `W` over the generic point of `|W|`, mapped to `U`
compatibly with the coarse morphism, is the generic point of `U`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective.regular_germ.generic_point_agreement_of_agreement.generic_point_image"]
theorem coarsePairSectionToRationalGerm_genericPointAgreement_genericPointImage
    {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i] [AlgebraicGeometry.IsIntegral U.1]
    (A₁ : Scheme.{u}) (p₁ : StackInGroupoids.Hom (schemeStack A₁) W.W.toStack) (z₁ : A₁)
    (hη : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₁ p₁ z₁) Set.univ)
    (ψ : A₁ ⟶ U.1)
    (hcompat : yoneda.map ψ ≫ (yoneda.map i ≫ j) =
      homOfStrongTrans (X := yoneda.obj A₁) (Y := M.obj) (p₁.vcomp π)) :
    ψ z₁ = genericPoint ↥U.1 := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  have hjU : (@IsOpenImmersion).presheaf (yoneda.map i ≫ j) :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion i)) hj
  have hgen : ∀ (T : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack T) W.W.toStack) (t : T),
      coarseOpenPointMap π (StackPoints.ofScheme p t) =
        Points.map (homOfStrongTrans (X := yoneda.obj T) (Y := M.obj) (p.vcomp π))
          (schemePoint T t) := by
    intro T p t
    show coarseOpenPointMap π (StackPoints.ofObj
        ((p.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) t) = _
    rw [StackPoints.ofObj]
    show StackPoints.lift _ _ (StackPoints.mk _) = _
    rw [StackPoints.lift_mk, schemePoint_eq, Points.map_mk]
    refine congrArg (fun x => Points.mk
      ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩, x⟩) ?_
    show Pseudofunctor.ofPresheaf.objEquiv _
        ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj
            ((p.app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))) =
      Pseudofunctor.ofPresheaf.objEquiv _
        (((p.vcomp π).app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (T.residueField t) ⟶ T)) from
            ⟨⟨T.fromSpecResidueField t⟩⟩))
    apply Pseudofunctor.ofPresheaf.eq_of_hom
    exact ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.map
        ((Cat.Hom.toNatIso (p.naturality (T.fromSpecResidueField t).op.toLoc)).inv.app
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) ≫
      eqToHom (congrArg (fun y => ((π.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
          ((p.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj y)))
        (congrArg ULift.up (congrArg Discrete.mk (by simp))))
  have hcompatPt : coarseOpenPointMap π
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₁ p₁ z₁) =
      Points.map (yoneda.map i ≫ j) (schemePoint U.1 (ψ z₁)) := by
    show coarseOpenPointMap π (StackPoints.ofScheme p₁ z₁) = _
    rw [hgen A₁ p₁ z₁, ← hcompat]
    rw [pointsMap_comp, schemePoint_map]
  have hsurj : ∀ m : Points M.obj, ∃ w : dmFiniteTypeProperStacks.points W.W.toStack,
      coarseOpenPointMap π w = m := by
    intro m
    obtain ⟨a, rfl⟩ := Points.exists_rep m
    obtain ⟨k, hk, ⟨e⟩⟩ := a.isSpecOfField
    letI : Field k := hk.toField
    let φ : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ a.S :=
      Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) ≫ e.inv
    obtain ⟨x, hx⟩ := hc.2.exists_obj (AlgebraicClosure k) (M.obj.map φ.op a.x)
    refine ⟨StackPoints.mk ⟨Spec (CommRingCat.of (AlgebraicClosure k)),
      ⟨CommRingCat.of (AlgebraicClosure k), Field.toIsField _, ⟨Iso.refl _⟩⟩, x⟩, ?_⟩
    rw [show coarseOpenPointMap π (StackPoints.mk
        ⟨Spec (CommRingCat.of (AlgebraicClosure k)),
          ⟨CommRingCat.of (AlgebraicClosure k), Field.toIsField _, ⟨Iso.refl _⟩⟩, x⟩) =
        Points.mk ⟨Spec (CommRingCat.of (AlgebraicClosure k)),
          ⟨CommRingCat.of (AlgebraicClosure k), Field.toIsField _, ⟨Iso.refl _⟩⟩,
          pt M.obj ((π.app ⟨op (Spec (CommRingCat.of (AlgebraicClosure k)))⟩).toFunctor.obj x)⟩ from
      rfl, hx]
    exact points_mk_eq_iff.mpr ⟨Spec (CommRingCat.of (AlgebraicClosure k)),
      ⟨CommRingCat.of (AlgebraicClosure k), Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, φ, by simp⟩
  by_contra hy
  have hgenU : IsGenericPoint (genericPoint ↥U.1) Set.univ :=
    IsIrreducible.isGenericPoint_genericPoint (IrreducibleSpace.isIrreducible_univ _) isClosed_univ
  have hO'ne : genericPoint ↥U.1 ∈ (closure {ψ z₁})ᶜ := by
    intro hmem
    have hspec : (ψ z₁) ⤳ genericPoint ↥U.1 := specializes_iff_mem_closure.mpr hmem
    exact hy (((genericPoint_specializes (ψ z₁)).antisymm hspec).eq).symm
  have hTMopen : IsOpen ((fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) ''
      (closure {ψ z₁})ᶜ) := by
    have hopenmap : IsOpenMap
        (fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) := by
      intro O hO
      rw [isOpen_iSup_iff]
      intro W
      rw [isOpen_iSup_iff]
      intro u
      rw [isOpen_coinduced]
      have hset : (fun y : W => Points.map u (schemePoint W y)) ⁻¹'
            ((fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) '' O) =
          hjU.rep.snd u '' (hjU.rep.fst' u ⁻¹' O) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨v, hv, hEq⟩
          obtain ⟨L, hL, i₀, j₀, he⟩ := (points_mk_eq_iff (X := M.obj)
            (a := ⟨Spec (U.1.residueField v),
              ⟨U.1.residueField v, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              (yoneda.map i ≫ j).app _ (U.1.fromSpecResidueField v)⟩)
            (b := ⟨Spec (W.residueField y),
              ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              u.app _ (W.fromSpecResidueField y)⟩)).1 (by
            simpa only [schemePoint_eq, Points.map_mk] using hEq)
          have hEq' : (yoneda.map i ≫ j).app (op L) (i₀ ≫ U.1.fromSpecResidueField v) =
              u.app (op L) (j₀ ≫ W.fromSpecResidueField y) := by
            calc (yoneda.map i ≫ j).app (op L) (i₀ ≫ U.1.fromSpecResidueField v)
                = (yoneda.map i ≫ j).app (op L)
                    ((yoneda.obj U.1).map i₀.op (U.1.fromSpecResidueField v)) := by simp
              _ = M.obj.map i₀.op ((yoneda.map i ≫ j).app _ (U.1.fromSpecResidueField v)) :=
                  (yoneda.map i ≫ j).naturality_apply i₀.op _
              _ = M.obj.map j₀.op (u.app _ (W.fromSpecResidueField y)) := he
              _ = u.app (op L) ((yoneda.obj W).map j₀.op (W.fromSpecResidueField y)) :=
                  (u.naturality_apply j₀.op _).symm
              _ = u.app (op L) (j₀ ≫ W.fromSpecResidueField y) := by simp
          have hnat : yoneda.map (i₀ ≫ U.1.fromSpecResidueField v) ≫ (yoneda.map i ≫ j) =
              yoneda.map (j₀ ≫ W.fromSpecResidueField y) ≫ u := by
            apply yonedaEquiv.injective
            rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
              yonedaEquiv_yoneda_map]
            exact hEq'
          let ℓ : L ⟶ hjU.rep.pullback u :=
            hjU.rep.lift' (i₀ ≫ U.1.fromSpecResidueField v) (j₀ ≫ W.fromSpecResidueField y) hnat
          let pt : L := Classical.choice (isSpecOfField_subsingleton hL).2
          refine ⟨ℓ pt, ?_, ?_⟩
          · rw [← Scheme.Hom.comp_apply ℓ (hjU.rep.fst' u),
              hjU.rep.lift'_fst (i₀ ≫ U.1.fromSpecResidueField v)
                (j₀ ≫ W.fromSpecResidueField y) hnat]
            show U.1.fromSpecResidueField v (i₀ pt) ∈ O
            rw [Scheme.fromSpecResidueField_apply]
            exact hv
          · rw [← Scheme.Hom.comp_apply ℓ (hjU.rep.snd u),
              hjU.rep.lift'_snd (i₀ ≫ U.1.fromSpecResidueField v)
                (j₀ ≫ W.fromSpecResidueField y) hnat]
            exact Scheme.fromSpecResidueField_apply y (j₀ pt)
        · rintro ⟨r, hr, rfl⟩
          refine ⟨hjU.rep.fst' u r, hr, ?_⟩
          have hw : yoneda.map (hjU.rep.fst' u) ≫ (yoneda.map i ≫ j) =
              yoneda.map (hjU.rep.snd u) ≫ u := by
            simpa [hjU.rep.map_fst' u] using hjU.rep.w u
          calc Points.map (yoneda.map i ≫ j) (schemePoint U.1 (hjU.rep.fst' u r))
              = Points.map (yoneda.map (hjU.rep.fst' u) ≫ (yoneda.map i ≫ j))
                  (schemePoint (hjU.rep.pullback u) r) :=
                (by rw [pointsMap_comp, schemePoint_map] :
                  Points.map (yoneda.map (hjU.rep.fst' u) ≫ (yoneda.map i ≫ j))
                      (schemePoint (hjU.rep.pullback u) r) =
                    Points.map (yoneda.map i ≫ j)
                      (schemePoint U.1 (hjU.rep.fst' u r))).symm
            _ = Points.map (yoneda.map (hjU.rep.snd u) ≫ u)
                  (schemePoint (hjU.rep.pullback u) r) := by
                rw [hw]
            _ = Points.map u (schemePoint W (hjU.rep.snd u r)) := by
                rw [pointsMap_comp, schemePoint_map]
      rw [hset]
      haveI : IsOpenImmersion (hjU.rep.snd u) := hjU.property_snd u
      exact (hjU.rep.snd u).isOpenMap _ (hO.preimage (hjU.rep.fst' u).continuous)
    exact hopenmap _ (isOpen_compl_iff.mpr isClosed_closure)
  have hSopen : IsOpen ((coarseOpenPointMap π) ⁻¹'
      ((fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) ''
        (closure {ψ z₁})ᶜ)) := by
    rw [StackPoints.isOpen_iff_ofScheme]
    intro T p
    have hcont : Continuous
        (fun t : T => Points.map (homOfStrongTrans (X := yoneda.obj T) (Y := M.obj)
          (p.vcomp π)) (schemePoint T t)) := by
      rw [continuous_def]
      intro s hs
      simp only [isOpen_iSup_iff, isOpen_coinduced] at hs
      exact hs T _
    have hpre : (StackPoints.ofScheme p) ⁻¹' ((coarseOpenPointMap π) ⁻¹'
        ((fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) ''
          (closure {ψ z₁})ᶜ)) =
      (fun t : T => Points.map (homOfStrongTrans (X := yoneda.obj T) (Y := M.obj)
          (p.vcomp π)) (schemePoint T t)) ⁻¹'
        ((fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) ''
          (closure {ψ z₁})ᶜ) := by
      ext t
      simp only [Set.mem_preimage, hgen T p t]
    rw [hpre]
    exact hcont.isOpen_preimage _ hTMopen
  have hηS : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₁ p₁ z₁ ∈
      (coarseOpenPointMap π) ⁻¹'
        ((fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) ''
          (closure {ψ z₁})ᶜ) := by
    by_contra hnot
    have hsub : closure {dmFiniteTypeProperStacks.pointOfScheme W.W.toStack A₁ p₁ z₁} ⊆
        ((coarseOpenPointMap π) ⁻¹'
          ((fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) ''
            (closure {ψ z₁})ᶜ))ᶜ :=
      closure_minimal (Set.singleton_subset_iff.mpr hnot) (isClosed_compl_iff.mpr hSopen)
    rw [hη.def] at hsub
    obtain ⟨w, hw⟩ := hsurj (Points.map (yoneda.map i ≫ j)
      (schemePoint U.1 (genericPoint ↥U.1)))
    have hwS : coarseOpenPointMap π w ∈
        ((fun v : U.1 => Points.map (yoneda.map i ≫ j) (schemePoint U.1 v)) ''
          (closure {ψ z₁})ᶜ) :=
      hw.symm ▸ ⟨genericPoint ↥U.1, hO'ne, rfl⟩
    exact hsub (Set.mem_univ w) hwS
  obtain ⟨v, hvO', hv⟩ := hηS
  have hveq : Points.map (yoneda.map i ≫ j) (schemePoint U.1 v) =
      Points.map (yoneda.map i ≫ j) (schemePoint U.1 (ψ z₁)) := hv.trans hcompatPt
  have hvy : v = ψ z₁ :=
    schemePoint_injective U.1 (pointsMap_injective_of_presheaf_isOpenImmersion hjU hveq)
  exact (hvy ▸ hvO') (subset_closure (Set.mem_singleton (ψ z₁)))

end HodgeAtoms.Stack
