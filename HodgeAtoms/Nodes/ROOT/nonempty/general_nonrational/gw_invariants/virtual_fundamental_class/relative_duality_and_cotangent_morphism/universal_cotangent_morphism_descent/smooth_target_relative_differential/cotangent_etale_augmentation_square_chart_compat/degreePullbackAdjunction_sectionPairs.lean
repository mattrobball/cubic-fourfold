module

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialDegreePullbackFunctor.api
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.pullbackFunctorCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.adjunctionOfRepresentables

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The level adjunction between inverse image and restriction along base change, with its
value on representables given by the canonical section pair over the base-changed chart. -/
theorem degreePullbackAdjunction_sectionPairs
    {D E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : D ⟶ E)
    (j : SemiSimplexCategoryᵒᵖ) :
    let KD := etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor
    let KE := etaleTopology (ofAlgSpace (E.obj j)).toSchPseudofunctor
    let P := degreePullbackFunctor b j
    let l := inducedEtaleRingedToposMorphism (ofPresheafHom (b.app j).hom)
      (algebraicSpace_isDeligneMumford (E.obj j)) (algebraicSpace_isDeligneMumford (D.obj j))
    ∃ (_ : P.IsContinuous KE KD),
      ∃ adj : l.geometric.L ⊣ P.sheafPushforwardContinuous (Type (u + 1)) KE KD,
        ∀ V, ∃ q : (sectionPairPresheaf (X := ofAlgSpace (E.obj j)) (X' := ofAlgSpace (D.obj j))
            (ofPresheafHom (b.app j).hom) V (algebraicSpace_isDeligneMumford (E.obj j))
            (algebraicSpace_isDeligneMumford (D.obj j))).obj (op (P.obj V)),
          HEq q.1.hom (CategoryTheory.Limits.pullback.snd (b.app j).hom
            ((degreeInclusion E j).obj V).obj.hom.hom) ∧
          (∀ s : globalFunctions V.V.obj,
            ((adj.homEquiv _ _ ((sheafCompose KD (forget CommRingCat.{u + 1})).map
              l.structureMap)).hom.app (op V))
                ((toSheafify KE (HodgeAtoms.Stack.structurePresheaf
                  (ofAlgSpace (E.obj j)).toSchPseudofunctor)).app (op V) s) =
            (toSheafify KD (HodgeAtoms.Stack.structurePresheaf
              (ofAlgSpace (D.obj j)).toSchPseudofunctor)).app (op (P.obj V))
                (globalFunctionsMap q.1.hom s)) ∧
          (∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
              (t : (sectionPairPresheaf (X := ofAlgSpace (E.obj j)) (X' := ofAlgSpace (D.obj j))
                (ofPresheafHom (b.app j).hom) V (algebraicSpace_isDeligneMumford (E.obj j))
                (algebraicSpace_isDeligneMumford (D.obj j))).obj (op W)),
            ∃ g : W ⟶ P.obj V, (sectionPairPresheaf (X := ofAlgSpace (E.obj j))
              (X' := ofAlgSpace (D.obj j)) (ofPresheafHom (b.app j).hom) V
              (algebraicSpace_isDeligneMumford (E.obj j))
              (algebraicSpace_isDeligneMumford (D.obj j))).map g.op q = t) ∧
          ∀ (X : Sheaf KE (Type (u + 1))) (z : X.obj.obj (op V)),
            (adj.unit.app X).hom.app (op V) z =
              (l.geometric.L.map (((sheafificationAdjunction KE (Type (u + 1))).homEquiv
                (yoneda.obj V) X).symm (yonedaEquiv.symm z))).hom.app (op (P.obj V))
                (by exact ((sectionPairsToEtaleInverseImage (X := ofAlgSpace (E.obj j))
                  (X' := ofAlgSpace (D.obj j)) (algebraicSpace_isDeligneMumford (E.obj j))
                  (algebraicSpace_isDeligneMumford (D.obj j)) (ofPresheafHom (b.app j).hom)
                  V).hom.app (op (P.obj V)) q)) := by
  intro KD KE P l
  let hD := algebraicSpace_isDeligneMumford (D.obj j)
  let hE := algebraicSpace_isDeligneMumford (E.obj j)
  let g := ofPresheafHom (b.app j).hom
  let pairToPullback : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor),
      (sectionPairPresheaf g V hE hD).obj (op W) → (W ⟶ P.obj V) := by
    intro V W s
    have hcomm : homOfStrongTrans W.v ≫ (b.app j).hom =
        s.1.hom ≫ homOfStrongTrans V.v := by
      have h := homOfStrongTrans_functorial.2.2 s.2
      change homOfStrongTrans (ofPresheafHom s.1.hom ≫ V.v) =
        homOfStrongTrans (W.v ≫ g) at h
      rw [homOfStrongTrans_functorial.2.1, homOfStrongTrans_functorial.2.1] at h
      exact h.symm
    have hcomm' : homOfStrongTrans W.v ≫ (b.app j).hom =
        s.1.hom ≫ ((degreeInclusion E j).obj V).obj.hom.hom := by
      rw [degreeInclusion_obj_structure]
      exact hcomm
    let hspace : (P.obj V).V.obj =
        (pullbackSpace b ((degreeInclusion E j).obj V)).obj :=
      congrArg (fun Z : AlgSpace.{u} => Z.obj) (degreePullbackFunctor_obj_space b j V)
    let phiMap : W.V ⟶ (P.obj V).V := ObjectProperty.homMk
      (CategoryTheory.Limits.pullback.lift (homOfStrongTrans W.v) s.1.hom hcomm' ≫
        eqToHom hspace.symm)
    have hphi : @Iso ((ofAlgSpace W.V).toSchPseudofunctor ⟶
        (ofAlgSpace (D.obj j)).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace W.V).toSchPseudofunctor)
          (G := (ofAlgSpace (D.obj j)).toSchPseudofunctor))
        W.v ((ofPresheafHom phiMap.hom).vcomp (P.obj V).v) := by
      have hlift : HEq phiMap.hom
          (CategoryTheory.Limits.pullback.lift (homOfStrongTrans W.v) s.1.hom hcomm') := by
        exact CategoryTheory.comp_eqToHom_heq _ hspace.symm
      have hfst := degreePullbackFunctor_obj_structure b j V
      have hcomp : HEq (phiMap.hom ≫ homOfStrongTrans (P.obj V).v)
          ((CategoryTheory.Limits.pullback.lift (homOfStrongTrans W.v) s.1.hom hcomm') ≫
            CategoryTheory.Limits.pullback.fst (b.app j).hom
              ((degreeInclusion E j).obj V).obj.hom.hom) := by
        exact CategoryTheory.heq_comp rfl hspace rfl hlift hfst
      have hmap : phiMap.hom ≫ homOfStrongTrans (P.obj V).v = homOfStrongTrans W.v :=
        eq_of_heq (hcomp.trans (heq_of_eq
          (CategoryTheory.Limits.pullback.lift_fst (homOfStrongTrans W.v) s.1.hom hcomm')))
      have htrans : homOfStrongTrans W.v = homOfStrongTrans
          ((ofPresheafHom phiMap.hom).vcomp (P.obj V).v) := by
        change homOfStrongTrans W.v = homOfStrongTrans
          (ofPresheafHom phiMap.hom ≫ (P.obj V).v)
        rw [homOfStrongTrans_functorial.2.1]
        exact hmap.symm
      apply eqToIso
      apply strongTrans_ofPresheaf_ext
      rintro ⟨T⟩ ⟨⟨x⟩⟩
      have h := congrArg (fun v => v.app T x) htrans
      simpa only [homOfStrongTrans_app, Pseudofunctor.ofPresheaf.objEquiv,
        Equiv.coe_fn_mk] using h
    exact ⟨phiMap, hphi⟩
  let pairFromPullback : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor),
      (W ⟶ P.obj V) → (sectionPairPresheaf g V hE hD).obj (op W) := by
    intro V W k
    let hspace : (P.obj V).V.obj =
        (pullbackSpace b ((degreeInclusion E j).obj V)).obj :=
      congrArg (fun Z : AlgSpace.{u} => Z.obj) (degreePullbackFunctor_obj_space b j V)
    let htarget : ((degreeInclusion E j).obj V).obj.left.obj = V.V.obj :=
      congrArg (fun Z : AlgSpace.{u} => Z.obj) (degreeInclusion_obj_space j V)
    let projection : (P.obj V).V ⟶ V.V := ObjectProperty.homMk
      (eqToHom hspace ≫ CategoryTheory.Limits.pullback.snd
        (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom ≫ eqToHom htarget)
    have hmap : (k.φ ≫ projection).hom ≫ homOfStrongTrans V.v =
        homOfStrongTrans W.v ≫ (b.app j).hom := by
      have hk := homOfStrongTrans_functorial.2.2 k.iso
      change homOfStrongTrans W.v = homOfStrongTrans
        (ofPresheafHom k.φ.hom ≫ (P.obj V).v) at hk
      rw [homOfStrongTrans_functorial.2.1] at hk
      have hproj : HEq projection.hom (eqToHom hspace ≫
          CategoryTheory.Limits.pullback.snd (b.app j).hom
            ((degreeInclusion E j).obj V).obj.hom.hom) := by
        change HEq (eqToHom hspace ≫ CategoryTheory.Limits.pullback.snd
          (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom ≫ eqToHom htarget) _
        simpa only [Category.assoc] using
          (CategoryTheory.comp_eqToHom_heq
            (eqToHom hspace ≫ CategoryTheory.Limits.pullback.snd
              (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom) htarget)
      have hv : HEq (homOfStrongTrans V.v)
          ((degreeInclusion E j).obj V).obj.hom.hom :=
        heq_of_eq (degreeInclusion_obj_structure j V).symm
      have hleft : HEq ((k.φ ≫ projection).hom ≫ homOfStrongTrans V.v)
          (((k.φ.hom ≫ eqToHom hspace) ≫ CategoryTheory.Limits.pullback.snd
            (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom) ≫
              ((degreeInclusion E j).obj V).obj.hom.hom) := by
        apply CategoryTheory.heq_comp rfl htarget.symm rfl
        · have hi : HEq (k.φ.hom ≫ projection.hom)
              (k.φ.hom ≫ (eqToHom hspace ≫ CategoryTheory.Limits.pullback.snd
                (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom)) :=
            CategoryTheory.heq_comp rfl rfl htarget.symm HEq.rfl hproj
          simpa only [Category.assoc, ObjectProperty.FullSubcategory.comp_hom,
            InducedCategory.comp_hom, Functor.id_obj] using hi
        · exact hv
      have hfst := degreePullbackFunctor_obj_structure b j V
      have hfirst : HEq (homOfStrongTrans W.v)
          ((k.φ.hom ≫ eqToHom hspace) ≫ CategoryTheory.Limits.pullback.fst
            (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom) := by
        apply (heq_of_eq hk).trans
        apply CategoryTheory.heq_comp rfl hspace rfl
        · exact (CategoryTheory.comp_eqToHom_heq k.φ.hom hspace).symm
        · exact hfst
      have hcondition :
          (((k.φ.hom ≫ eqToHom hspace) ≫ CategoryTheory.Limits.pullback.snd
            (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom) ≫
              ((degreeInclusion E j).obj V).obj.hom.hom) =
          (((k.φ.hom ≫ eqToHom hspace) ≫ CategoryTheory.Limits.pullback.fst
            (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom) ≫ (b.app j).hom) := by
        simpa only [Category.assoc] using congrArg ((k.φ.hom ≫ eqToHom hspace) ≫ ·)
          (CategoryTheory.Limits.pullback.condition
            (f := (b.app j).hom)
            (g := ((degreeInclusion E j).obj V).obj.hom.hom)).symm
      have hright : HEq (homOfStrongTrans W.v ≫ (b.app j).hom)
          (((k.φ.hom ≫ eqToHom hspace) ≫ CategoryTheory.Limits.pullback.fst
            (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom) ≫ (b.app j).hom) :=
        CategoryTheory.heq_comp rfl rfl rfl hfirst HEq.rfl
      exact eq_of_heq (hleft.trans ((heq_of_eq hcondition).trans hright.symm))
    refine ⟨k.φ ≫ projection, ?_⟩
    have htrans : homOfStrongTrans ((ofPresheafHom (k.φ ≫ projection).hom).vcomp V.v) =
        homOfStrongTrans (W.v.vcomp g) := by
      change homOfStrongTrans (ofPresheafHom (k.φ ≫ projection).hom ≫ V.v) =
        homOfStrongTrans (W.v ≫ g)
      rw [homOfStrongTrans_functorial.2.1, homOfStrongTrans_functorial.2.1]
      exact hmap
    apply eqToIso
    apply strongTrans_ofPresheaf_ext
    rintro ⟨T⟩ ⟨⟨x⟩⟩
    have h := congrArg (fun v => v.app T x) htrans
    simpa only [homOfStrongTrans_app, Pseudofunctor.ofPresheaf.objEquiv,
      Equiv.coe_fn_mk] using h
  have pairExt : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (a₁ a₂ : (sectionPairPresheaf g V hE hD).obj (op W)), a₁.1 = a₂.1 → a₁ = a₂ := by
    intro V W
    rintro ⟨map₁, η₁⟩ ⟨map₂, η₂⟩ h
    dsimp at h
    subst map₂
    congr 1
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact Subsingleton.elim _ _
  have siteMapExt : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (k₁ k₂ : W ⟶ P.obj V), k₁.φ = k₂.φ → k₁ = k₂ := by
    intro V W
    rintro ⟨map₁, η₁⟩ ⟨map₂, η₂⟩ h
    dsimp at h
    subst map₂
    congr 1
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    exact Subsingleton.elim _ _
  let pairEquiv : ∀ (V : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor),
      (sectionPairPresheaf g V hE hD).obj (op W) ≃ (W ⟶ P.obj V) := by
    intro V W
    refine ⟨pairToPullback V W, pairFromPullback V W, ?_, ?_⟩
    · intro s
      have hfirst : (pairFromPullback V W (pairToPullback V W s)).1 = s.1 := by
        apply ObjectProperty.hom_ext
        simp only [pairFromPullback, pairToPullback,
          ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
          Category.assoc, CategoryTheory.eqToHom_refl, Category.comp_id]
        simp only [← Category.assoc, CategoryTheory.eqToHom_trans,
          CategoryTheory.eqToHom_refl, Category.comp_id,
          CategoryTheory.Limits.pullback.lift_snd]
      exact pairExt V W _ _ hfirst
    · intro k
      have hfirst : (pairToPullback V W (pairFromPullback V W k)).φ = k.φ := by
        let hspace : (P.obj V).V.obj =
            (pullbackSpace b ((degreeInclusion E j).obj V)).obj :=
          congrArg (fun Z : AlgSpace.{u} => Z.obj) (degreePullbackFunctor_obj_space b j V)
        have hk := homOfStrongTrans_functorial.2.2 k.iso
        change homOfStrongTrans W.v = homOfStrongTrans
          (ofPresheafHom k.φ.hom ≫ (P.obj V).v) at hk
        rw [homOfStrongTrans_functorial.2.1] at hk
        have hfst := degreePullbackFunctor_obj_structure b j V
        have hf : homOfStrongTrans W.v =
            (k.φ.hom ≫ eqToHom hspace) ≫ CategoryTheory.Limits.pullback.fst
              (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom := by
          apply eq_of_heq
          apply (heq_of_eq hk).trans
          exact CategoryTheory.heq_comp rfl hspace rfl
            (CategoryTheory.comp_eqToHom_heq k.φ.hom hspace).symm hfst
        apply ObjectProperty.hom_ext
        apply (CategoryTheory.cancel_mono (eqToHom hspace)).mp
        apply CategoryTheory.Limits.pullback.hom_ext
        · simp only [pairToPullback, pairFromPullback, ObjectProperty.FullSubcategory.comp_hom,
            ObjectProperty.homMk_hom, ← Category.assoc,
            CategoryTheory.eqToHom_refl, Category.comp_id]
          simp only [Category.assoc, CategoryTheory.eqToHom_trans_assoc,
            CategoryTheory.eqToHom_refl, Category.id_comp]
          change CategoryTheory.Limits.pullback.lift (homOfStrongTrans W.v) _ _ ≫
            CategoryTheory.Limits.pullback.fst (b.app j).hom
              ((degreeInclusion E j).obj V).obj.hom.hom = _
          rw [CategoryTheory.Limits.pullback.lift_fst]
          change homOfStrongTrans W.v = k.φ.hom ≫ eqToHom hspace ≫
            CategoryTheory.Limits.pullback.fst (b.app j).hom
              ((degreeInclusion E j).obj V).obj.hom.hom
          exact hf.trans (Category.assoc _ _ _)
        · simp only [pairToPullback, pairFromPullback, ObjectProperty.FullSubcategory.comp_hom,
            ObjectProperty.homMk_hom, ← Category.assoc,
            CategoryTheory.eqToHom_refl, Category.comp_id]
          simp only [Category.assoc, CategoryTheory.eqToHom_trans_assoc,
            CategoryTheory.eqToHom_refl, Category.id_comp]
          change CategoryTheory.Limits.pullback.lift (homOfStrongTrans W.v) _ _ ≫
            CategoryTheory.Limits.pullback.snd (b.app j).hom
              ((degreeInclusion E j).obj V).obj.hom.hom = _
          rw [CategoryTheory.Limits.pullback.lift_snd]
          change (k.φ.hom ≫ eqToHom hspace) ≫ CategoryTheory.Limits.pullback.snd
              (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom =
            k.φ.hom ≫ eqToHom hspace ≫ CategoryTheory.Limits.pullback.snd
              (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom
          exact Category.assoc _ _ _
      exact siteMapExt V W _ _ hfirst
  have pairFromPullback_natural : ∀
      (V : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor)
      {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor}
      (r : W' ⟶ W) (k : W ⟶ P.obj V),
      (sectionPairPresheaf g V hE hD).map r.op (pairFromPullback V W k) =
        pairFromPullback V W' (r ≫ k) := by
    intro V W W' r k
    apply pairExt V W'
    rw [sectionPairPresheaf_map_fst]
    simp only [pairFromPullback, EtaleSiteHom.comp_φ, Category.assoc]
  have pairFromPullback_postcomp : ∀
      {V V' : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor}
      (a : V ⟶ V')
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor)
      (k : W ⟶ P.obj V),
      (((sectionPairFunctor g hE hD).map a).hom.app (op W))
        (pairFromPullback V W k) = pairFromPullback V' W (k ≫ P.map a) := by
    intro V V' a W k
    apply pairExt V' W
    rw [sectionPairFunctor_map_fst]
    let projection (Z : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor) :
        (P.obj Z).V ⟶ Z.V := ObjectProperty.homMk
      (eqToHom (congrArg (fun T : AlgSpace.{u} => T.obj) (degreePullbackFunctor_obj_space b j Z)) ≫
        CategoryTheory.Limits.pullback.snd (b.app j).hom
          ((degreeInclusion E j).obj Z).obj.hom.hom ≫
        eqToHom (congrArg (fun T : AlgSpace.{u} => T.obj) (degreeInclusion_obj_space j Z)))
    have hprojection : projection V ≫ a.φ = (P.map a).φ ≫ projection V' := by
      have hproj (Z : AlgebraicSpaceEtaleObject (ofAlgSpace (E.obj j)).toSchPseudofunctor) :
          HEq (projection Z).hom (CategoryTheory.Limits.pullback.snd (b.app j).hom
            ((degreeInclusion E j).obj Z).obj.hom.hom) := by
        let hs := congrArg (fun T : AlgSpace.{u} => T.obj) (degreePullbackFunctor_obj_space b j Z)
        let ht := congrArg (fun T : AlgSpace.{u} => T.obj) (degreeInclusion_obj_space j Z)
        change HEq (eqToHom hs ≫ CategoryTheory.Limits.pullback.snd (b.app j).hom
          ((degreeInclusion E j).obj Z).obj.hom.hom ≫ eqToHom ht) _
        exact (heq_of_eq (Category.assoc _ _ _).symm).trans
          ((CategoryTheory.comp_eqToHom_heq _ ht).trans (CategoryTheory.eqToHom_comp_heq _ hs))
      have hs := pullbackFunctor_map_left_snd b ((degreeInclusion E j).map a)
      have hl := CategoryTheory.heq_comp
        (congrArg (fun T : AlgSpace.{u} => T.obj) (degreePullbackFunctor_obj_space b j V))
        (congrArg (fun T : AlgSpace.{u} => T.obj) (degreeInclusion_obj_space j V)).symm
        (congrArg (fun T : AlgSpace.{u} => T.obj) (degreeInclusion_obj_space j V')).symm
        (hproj V) (degreeInclusion_map_presheaf j a).symm
      have hr := CategoryTheory.heq_comp
        (congrArg (fun T : AlgSpace.{u} => T.obj) (degreePullbackFunctor_obj_space b j V))
        (congrArg (fun T : AlgSpace.{u} => T.obj) (degreePullbackFunctor_obj_space b j V'))
        (congrArg (fun T : AlgSpace.{u} => T.obj) (degreeInclusion_obj_space j V')).symm
        (degreePullbackFunctor_map_presheaf b j a) (hproj V')
      apply ObjectProperty.hom_ext
      change (projection V).hom ≫ a.φ.hom = (P.map a).φ.hom ≫ (projection V').hom
      exact eq_of_heq (hl.trans ((heq_of_eq hs.symm).trans hr.symm))
    have h := congrArg (fun z => k.φ ≫ z) hprojection
    simpa only [pairFromPullback, EtaleSiteHom.comp_φ, Category.assoc, projection] using h
  let ePairPresheaf : (P ⋙ yoneda) ≅
      (sectionPairFunctor g hE hD ⋙
        sheafToPresheaf (etaleTopology (ofAlgSpace (D.obj j)).toSchPseudofunctor)
          (Type (u + 1))) := by
    refine NatIso.ofComponents (fun V => NatIso.ofComponents
      (fun W => ((pairEquiv V W.unop).symm).toIso) ?_) ?_
    · intro W W' r
      ext k
      exact (pairFromPullback_natural V r.unop k).symm
    · intro V V' a
      ext W k
      exact (pairFromPullback_postcomp a W.unop k).symm
  let Q := sectionPairFunctor g hE hD
  let RD := sheafToPresheaf KD (Type (u + 1))
  obtain ⟨hPairNat, hPairValue⟩ := sectionPairRingEvaluation g hE hD
  let ePair : Q ≅ yoneda ⋙ presheafToSheaf KE (Type (u + 1)) ⋙ l.geometric.L := by
    refine NatIso.ofComponents (fun V => ?_) ?_
    · letI := relativeCechSquareAugmentation_sectionPairs_isIso hE hD g V
      exact asIso (sectionPairsToEtaleInverseImage hE hD g V)
    · intro V V' a
      exact hPairNat a
  let e : P ⋙ yoneda ≅ yoneda ⋙ presheafToSheaf KE (Type (u + 1)) ⋙ l.geometric.L ⋙ RD :=
    ePairPresheaf ≪≫ Functor.isoWhiskerRight ePair RD
  obtain ⟨cont, adj, eval⟩ := adjunctionOfRepresentables KE KD P l.geometric.adj e
  refine ⟨cont, adj, ?_⟩
  intro V
  let q := pairFromPullback V (P.obj V) (𝟙 _)
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · let hs := congrArg (fun T : AlgSpace.{u} => T.obj) (degreePullbackFunctor_obj_space b j V)
    let ht := congrArg (fun T : AlgSpace.{u} => T.obj) (degreeInclusion_obj_space j V)
    change HEq (𝟙 (P.obj V).V.obj ≫ eqToHom hs ≫ CategoryTheory.Limits.pullback.snd
      (b.app j).hom ((degreeInclusion E j).obj V).obj.hom.hom ≫ eqToHom ht) _
    rw [Category.id_comp, ← Category.assoc]
    exact (CategoryTheory.comp_eqToHom_heq _ ht).trans (CategoryTheory.eqToHom_comp_heq _ hs)
  · intro s
    let z := (toSheafify KE (HodgeAtoms.Stack.structurePresheaf
      (ofAlgSpace (E.obj j)).toSchPseudofunctor)).app (op V) s
    let pt := (sectionPairsToEtaleInverseImage hE hD g V).hom.app (op (P.obj V)) q
    let UE := sheafCompose KE (forget CommRingCat.{u+1})
    let UD := sheafCompose KD (forget CommRingCat.{u+1})
    let A := structureSheafCommRing (ofAlgSpace (E.obj j)).toSchPseudofunctor
    let B := structureSheafCommRing (ofAlgSpace (D.obj j)).toSchPseudofunctor
    have he := eval (X := UE.obj A) (H := UD.obj B) (UD.map l.structureMap) V z
    have hpt : (e.hom.app V).app (op (P.obj V)) (𝟙 (P.obj V)) = pt := by
      exact Eq.refl pt
    rw [hpt] at he
    refine he.trans ?_
    refine (pulledBackRingSections_eval (V := V) (U := P.obj V) (A := A) (A' := B)
      l.geometric l.structureMap pt z).trans ?_
    exact hPairValue V (P.obj V) q s
  · intro W t
    refine ⟨pairToPullback V W t, ?_⟩
    refine (pairFromPullback_natural V (pairToPullback V W t) (𝟙 _)).trans ?_
    rw [Category.comp_id]
    exact (pairEquiv V W).symm_apply_apply t
  · intro X z
    have h := eval (X := X) (H := l.geometric.L.obj X) (𝟙 _) V z
    rw [adj.homEquiv_id, Category.comp_id] at h
    exact h

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
