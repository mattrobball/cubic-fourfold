module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.ring_values
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.etale_ring.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

set_option backward.isDefEq.respectTransparency false in
private theorem markedChartPush {C D E : Type (u+1)} [SmallCategory C] [SmallCategory D]
    [SmallCategory E] {I : GrothendieckTopology C} {J : GrothendieckTopology D}
    {K : GrothendieckTopology E}
    {R : Sheaf I RingCat.{u+1}} {S : Sheaf J RingCat.{u+1}} {T : Sheaf K RingCat.{u+1}}
    (F : C ⥤ D) (G : D ⥤ E) (H : C ⥤ E) [F.IsContinuous I J] [G.IsContinuous J K]
    [H.IsContinuous I K] (a : F ⋙ G ≅ H)
    (m : R ⟶ (H.sheafPushforwardContinuous RingCat I K).obj T)
    (n : R ⟶ (F.sheafPushforwardContinuous RingCat I J).obj S)
    (p : S ⟶ (G.sheafPushforwardContinuous RingCat J K).obj T)
    (h : ∀ Q x, T.obj.map (a.hom.app Q).op (m.hom.app (op Q) x) =
      p.hom.app (op (F.obj Q)) (n.hom.app (op Q) x)) :
    ∃ d : SheafOfModules.pushforward.{u+1} m ≅
      SheafOfModules.pushforward p ⋙ SheafOfModules.pushforward n,
      ∀ M Q x, (d.hom.app M).val.app (op Q) x = M.val.map (a.hom.app Q).op x := by
  have : (F ⋙ G).IsContinuous I K := Functor.isContinuous_comp F G I J K
  refine ⟨SheafOfModules.pushforwardCongr₂ m a ?_ ≪≫
    (SheafOfModules.pushforwardComp n p).symm, ?_⟩
  · ext ⟨Q⟩ x
    exact h Q x
  · intro M Q x
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem markedSliceChartScalar {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) r)
    (V : AlgSpace.{u}) (l : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l' : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l)
    (e' : IsRepresentableWith (HoldsViaSome @Etale) l') :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,l,e⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l',e'⟩
    let F := etalePostcompFunctor (X := X) (Y := Y) r hg
    ∀ (j : F.obj W ≅ Z),
    let G := Over.post (X := W) F ⋙ Over.map j.hom
    ∀ (a : sliceChartFunctor hY W ⋙ G ≅ sliceChartFunctor hX Z),
    (∀ Q, HEq (a.hom.app Q).left.φ (𝟙 Q.V)) →
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    ∀ [G.IsContinuous ((etaleTopology Y.toSchPseudofunctor).over W)
      ((etaleTopology X.toSchPseudofunctor).over Z)] (σ : F.op ⋙ R.obj ≅ S.obj),
    (∀ (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (s : globalFunctions A.V.obj) (t : globalFunctions (F.obj A).V.obj), HEq s t →
      σ.inv.app (op A) ((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op A) s) =
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op (F.obj A)) t) →
    ∀ Q x, R.obj.map (a.hom.app Q).left.op
      ((normalChartSliceStructureIso hX Z).inv.hom.app (op Q) x) =
      σ.inv.app (op ((sliceChartFunctor hY W).obj Q).left)
        ((normalChartSliceStructureIso hY W).inv.hom.app (op Q) x) := by
  intro Z W F j G a ha R S hG σ hσ Q x
  let K := etaleTopology (ofAlgSpace V).toSchPseudofunctor
  have hs : Presheaf.IsSheaf K (structurePresheaf (ofAlgSpace V).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf (ofAlgSpace V))
  let i := (isoSheafify K hs).app (op Q)
  let s := i.inv x
  have hsx : i.hom s = x := ConcreteCategory.congr_hom i.inv_hom_id x
  have h := normalChartSliceStructureIso_inv_toSheafify hX Z Q s
  have h' := normalChartSliceStructureIso_inv_toSheafify hY W Q s
  have hh := hσ ((sliceChartFunctor hY W).obj Q).left s s HEq.rfl
  have hn := ConcreteCategory.congr_hom
    ((toSheafify (etaleTopology X.toSchPseudofunctor)
      (structurePresheaf X.toSchPseudofunctor)).naturality (a.hom.app Q).left.op) s
  have hf : (a.hom.app Q).left.φ = 𝟙 Q.V := eq_of_heq (ha Q)
  have hm : (structurePresheaf X.toSchPseudofunctor).map (a.hom.app Q).left.op s = s := by
    change globalFunctionsMap (a.hom.app Q).left.φ.hom s = s
    erw [hf]
    exact DFunLike.congr_fun (globalFunctionsMap_id _) s
  rw [← hsx]
  change R.obj.map (a.hom.app Q).left.op
    ((normalChartSliceStructureIso hX Z).inv.hom.app (op Q) (i.hom s)) =
      σ.inv.app (op ((sliceChartFunctor hY W).obj Q).left) ((normalChartSliceStructureIso hY W).inv.hom.app (op Q) (i.hom s))
  erw [h, h', hh]
  exact hn.symm.trans (congrArg ((toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).app (op _)) hm)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.markedSliceChartModules"]
theorem markedSliceChartModules {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (r : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) r)
    (V : AlgSpace.{u}) (l : (ofAlgSpace V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (l' : (ofAlgSpace V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (e : IsRepresentableWith (HoldsViaSome @Etale) l)
    (e' : IsRepresentableWith (HoldsViaSome @Etale) l') :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨V,l,e⟩
    let W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨V,l',e'⟩
    let F := etalePostcompFunctor (X := X) (Y := Y) r hg
    ∀ (j : F.obj W ≅ Z),
    let G := Over.post (X := W) F ⋙ Over.map j.hom
    ∀ (a : sliceChartFunctor hY W ⋙ G ≅ sliceChartFunctor hX Z),
    (∀ Q, HEq (a.hom.app Q).left.φ (𝟙 Q.V)) →
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    ∀ [G.IsContinuous ((etaleTopology Y.toSchPseudofunctor).over W)
      ((etaleTopology X.toSchPseudofunctor).over Z)] (σ : F.op ⋙ R.obj ≅ S.obj),
    (∀ (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (s : globalFunctions A.V.obj) (t : globalFunctions (F.obj A).V.obj), HEq s t →
      σ.inv.app (op A) ((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op A) s) =
      (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app (op (F.obj A)) t) →
    let aslice : G.op ⋙ (R.over Z).obj ≅ (S.over W).obj :=
      Functor.isoWhiskerLeft (Over.forget W).op σ
    let P := SheafOfModules.pushforward.{u+1} (F := G) (R := ringCatSheaf (R.over Z))
      (S := ringCatSheaf (S.over W)) ⟨Functor.whiskerRight aslice.inv (forget₂ CommRingCat RingCat.{u+1})⟩
    ∃ d : normalChartSliceModules hX Z ≅ P ⋙ normalChartSliceModules hY W,
      ∀ M Q x, (d.hom.app M).val.app (op Q) x = M.val.map (a.hom.app Q).op x := by
  intro Z W F j G a ha R S hG σ hσ aslice P
  let K := etaleTopology (ofAlgSpace V).toSchPseudofunctor
  let := sliceChartDense hX Z
  let := sliceChartDense hY W
  let u := (sheafCompose K (forget₂ CommRingCat RingCat.{u+1})).map (normalChartSliceStructureIso hX Z).inv
  let v := (sheafCompose K (forget₂ CommRingCat RingCat.{u+1})).map (normalChartSliceStructureIso hY W).inv
  let b : ringCatSheaf (S.over W) ⟶ (G.sheafPushforwardContinuous RingCat _ _).obj
      (ringCatSheaf (R.over Z)) := ⟨Functor.whiskerRight aslice.inv (forget₂ CommRingCat RingCat.{u+1})⟩
  exact markedChartPush (R := ringCatSheaf (structureSheafCommRing (ofAlgSpace V).toSchPseudofunctor))
    (S := ringCatSheaf (S.over W)) (T := ringCatSheaf (R.over Z)) (sliceChartFunctor hY W) G (sliceChartFunctor hX Z) a u v b
    (markedSliceChartScalar hX hY r hg V l l' e e' j a ha σ hσ)


set_option backward.isDefEq.respectTransparency false in
theorem markedEtaleRingInverse {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let K := sectionPairFunctor e.hom hX hY
    let J := etaleTopology X.toSchPseudofunctor
    let I := etaleTopology Y.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism e.hom hX hY
    ∀ [F.IsContinuous I J] (p₀ : ∀ A, (K.obj (F.obj A)).obj.obj (op A)),
    (∀ A, etalePostcompSectionPairToHom hX hY e.hom hg (p₀ A) = 𝟙 (F.obj A)) →
    ∀ (ε : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) I J),
      (∀ (M : Sheaf J (Type (u+1))) (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (x : M.obj.obj (op (F.obj A))),
        (ε.inv.app M).hom.app (op A) x =
          ((φ.geometric.adj.unit.app M).hom.app (op (F.obj A)) x).hom.app (op A) (p₀ A)) →
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := structureSheafCommRing Y.toSchPseudofunctor
    let V := sheafCompose J (forget CommRingCat.{u+1})
    ∀ (σ : F.op ⋙ R.obj ≅ S.obj), (∀ W z, φ.structureMap.hom.app W z =
      σ.hom.app W ((ε.hom.app (V.obj R)).hom.app W z)) →
    ∀ (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (s : globalFunctions A.V.obj)
      (t : globalFunctions (F.obj A).V.obj), HEq s t →
      σ.inv.app (op A) ((toSheafify I (structurePresheaf Y.toSchPseudofunctor)).app (op A) s) =
      (toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op (F.obj A)) t := by
  intro F K J I φ hF p₀ hp₀ ε hε R S V σ hσ A s t hst
  have hst : s = t := eq_of_heq hst
  subst t
  let y := (toSheafify J (structurePresheaf X.toSchPseudofunctor)).app (op (F.obj A)) s
  let z := (ε.inv.app (V.obj R)).hom.app (op A) y
  have hy : (ε.hom.app (V.obj R)).hom.app (op A) z = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg
      (fun m : (F.sheafPushforwardContinuous (Type (u+1)) I J).obj (V.obj R) ⟶
        (F.sheafPushforwardContinuous (Type (u+1)) I J).obj (V.obj R) => m.hom)
        (ε.inv_hom_id_app (V.obj R))) (op A)) y
  have H := hσ (op A) z
  rw [hy] at H
  have H' : φ.structureMap.hom.app (op A) z =
      (toSheafify I (structurePresheaf Y.toSchPseudofunctor)).app (op A) s := by
    obtain ⟨d,p,hp,hd,ht⟩ := markedEtalePointTranspose hX hY e hg
    have heq : p A = p₀ A := by
      obtain ⟨j,hj⟩ := markedEtalePairs hX hY e.hom hg
      apply ((j.app (F.obj A)).app (op A)).toEquiv.injective
      exact (hj _ _ _).trans ((hp A).trans ((hp₀ A).symm.trans (hj _ _ _).symm))
    let U := sheafCompose I (forget CommRingCat.{u+1})
    refine (markedGlobalEtaleTranspose hX hY e hg p₀ hp₀ ε hε (V.obj R) (U.obj S)
      (U.map φ.structureMap) A y).trans ?_
    rw [← heq]
    exact (hd (U.obj S) A ((φ.geometric.adj.homEquiv (V.obj R) (U.obj S)
      (U.map φ.structureMap)).hom.app (op (F.obj A)) y)).symm.trans (ht A s)
  rw [← H', H]
  exact ConcreteCategory.congr_hom (σ.app (op A)).hom_inv_id y
end HodgeAtoms.Stack
