module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.Iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data_public.comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_site_over_sheaf_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_site_over_sheaf_equiv.api
import StacksFrontier.CategoryTheory.Sites.SliceTopos.RelocalizationSheafTopoi
import StacksFrontier.CategoryTheory.Sites.Modules.Localization.RelocalizationBaseChange
import StacksFrontier.CategoryTheory.Sites.SliceTopos.OverPushforwardBeckChevalley

public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe w

/-- A forward map `p : h_V ⟶ G⁻¹ h_U` of sheafified representables (not assumed invertible)
induces, by the relocalization of Stacks 04IV transported along the slice-site equivalences,
a geometric morphism from the slice topos over `V` to the slice topos over `U` lying over `G`
by an invertible square for the slice projections, and carrying the tautological section at `U`
to the composite of the tautological section at `V` with the image of `p`. -/
@[blueprint "stacks_08F4_slice_geometric_lift"]
theorem stacks08F4SliceGeometricLift
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    (G : GeometricMorphism J K) (U : C) (V : D)
    (rU : GeometricMorphism J (J.over U)) (rV : GeometricMorphism K (K.over V))
    (eU : rU.L ≅ J.overPullback (Type w) U) (eV : rV.L ≅ K.overPullback (Type w) V)
    (tU : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      rU.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (htU : ∀ (B : Over U) x,
      ((tU ≫ eU.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom.app (op B)) x =
        ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op B.left) B.hom)
    (tV : ⊤_ (Sheaf (K.over V) (Type w)) ⟶
      rV.L.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))
    (htV : ∀ (B : Over V) x,
      ((tV ≫ eV.hom.app ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).hom.app (op B)) x =
        ((sheafificationAdjunction K (Type w)).unit.app (yoneda.obj V)).app (op B.left) B.hom)
    (p : (presheafToSheaf K (Type w)).obj (yoneda.obj V) ⟶
      G.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :
    ∃ (ψ : GeometricMorphism (J.over U) (K.over V))
      (square : GeometricMorphism.Iso (GeometricMorphism.comp rU ψ)
        (GeometricMorphism.comp G rV)),
      ψ.L.map tU ≫ square.alpha.hom.app
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
        terminal.from _ ≫ tV ≫ rV.L.map p := by
  obtain ⟨eqU, κU, hTopU, hsecU⟩ := sliceSiteOverSheafEquiv (J := J) U
  obtain ⟨eqV, κV, hTopV, hsecV⟩ := sliceSiteOverSheafEquiv (J := K) V
  -- The morphism of topoi underlying `G` and its relocalization at `p` (Stacks 04IV).
  let f : Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)) :=
    { pushforward := G.R
      inverseImage := G.L
      adj := G.adj
      preservesFiniteLimits := G.preservesFiniteLimits }
  let fp := f.sheafRelocalize p
  let sq := f.sheafRelocalizeInverseImageIso p
  have : PreservesFiniteLimits fp.inverseImage := fp.preservesFiniteLimits
  -- The geometric morphism between slice topoi, conjugated by the slice-site equivalences.
  let Lψ : Sheaf (J.over U) (Type w) ⥤ Sheaf (K.over V) (Type w) :=
    eqU.functor ⋙ fp.inverseImage ⋙ eqV.inverse
  let Rψ : Sheaf (K.over V) (Type w) ⥤ Sheaf (J.over U) (Type w) :=
    eqV.functor ⋙ fp.pushforward ⋙ eqU.inverse
  let hAdjψ : Lψ ⊣ Rψ := (eqU.toAdjunction.comp fp.adj).comp eqV.symm.toAdjunction
  let ψGeom : GeometricMorphism (J.over U) (K.over V) :=
    { L := Lψ
      R := Rψ
      adj := hAdjψ }
  -- Restriction followed by the slice-site equivalence is `toOver` of the chart sheaf.
  let γU : rU.L ⋙ eqU.functor ≅ toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
    Functor.isoWhiskerRight eU eqU.functor ≪≫ κU
  let γV : rV.L ⋙ eqV.functor ≅ toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) :=
    Functor.isoWhiskerRight eV eqV.functor ≪≫ κV
  let βV : toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj V)) ⋙ eqV.inverse ≅ rV.L :=
    Functor.isoWhiskerRight γV.symm eqV.inverse ≪≫
      Functor.associator rV.L eqV.functor eqV.inverse ≪≫
      Functor.isoWhiskerLeft rV.L eqV.unitIso.symm ≪≫ Functor.rightUnitor rV.L
  have hβ : ∀ Z : Sheaf K (Type w),
      eqV.functor.map (βV.hom.app Z) ≫ γV.hom.app Z =
        eqV.counitIso.hom.app
          ((toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).obj Z) := by
    intro Z
    simp only [βV, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.isoWhiskerLeft_hom,
      Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, Iso.symm_hom, Category.id_comp,
      Functor.map_comp, Equivalence.fun_inv_map, Category.assoc]
    simp
  -- The invertible square, on inverse images.
  let α : rU.L ⋙ Lψ ≅ G.L ⋙ rV.L :=
    (Functor.associator rU.L eqU.functor (fp.inverseImage ⋙ eqV.inverse)).symm ≪≫
      Functor.isoWhiskerRight γU (fp.inverseImage ⋙ eqV.inverse) ≪≫
      (Functor.associator _ fp.inverseImage eqV.inverse).symm ≪≫
      Functor.isoWhiskerRight sq.symm eqV.inverse ≪≫
      Functor.associator G.L _ eqV.inverse ≪≫
      Functor.isoWhiskerLeft G.L βV
  refine ⟨ψGeom, Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
    (f := GeometricMorphism.comp rU ψGeom) (g := GeometricMorphism.comp G rV) α, ?_⟩
  -- Maps into `toOver Vhat` are determined by their first projections.
  have hext : ∀ {T : Over ((presheafToSheaf K (Type w)).obj (yoneda.obj V))}
      {Z : Sheaf K (Type w)}
      (x y : T ⟶ (toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).obj Z),
      x.left ≫ CartesianMonoidalCategory.fst Z _ = y.left ≫ CartesianMonoidalCategory.fst Z _ →
        x = y := by
    intro T Z x y h
    apply ((forgetAdjToOver _).homEquiv _ _).symm.injective
    rw [forgetAdjToOver.homEquiv_symm, forgetAdjToOver.homEquiv_symm]
    exact h
  -- The first projection of the transported section at `U`, pushed along `f_p`.
  have hA : ∀ {T : Over ((presheafToSheaf K (Type w)).obj (yoneda.obj V))}
      {X : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))}
      (a : T ⟶ fp.inverseImage.obj X)
      (k : X ⟶ (toOver ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj
        ((presheafToSheaf J (Type w)).obj (yoneda.obj U))),
      k.left ≫ CartesianMonoidalCategory.fst _ _ = X.hom →
      (a ≫ fp.inverseImage.map k ≫
          sq.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).left ≫
        CartesianMonoidalCategory.fst _ _ = T.hom ≫ p := by
    intro T X a k hk
    have hsq : sq.inv.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
        (Over.pullback p).map ((f.inverseImageCompToOverIso
            ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).inv.app
              ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          (Stacks.CategoryTheory.toOverCompPullbackIso p).hom.app
            (G.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) := by
      rfl
    have hpb : fp.inverseImage.map k = (Over.pullback p).map ((Over.post G.L).map k) := rfl
    have h1 := Stacks.CategoryTheory.forget_map_toOverCompPullbackIso_hom_app p
      (G.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    simp only [Over.forget_map, forgetAdjToOver_counit_app] at h1
    have h3 := f.left_inverseImageCompToOverIso_inv_app_comp_fst
      ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
      ((presheafToSheaf J (Type w)).obj (yoneda.obj U))
    have h2 : ∀ {Y₁ Y₂ : Over (G.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))}
        (M : Y₁ ⟶ Y₂), ((Over.pullback p).map M).left ≫ pullback.fst Y₂.hom p =
          pullback.fst Y₁.hom p ≫ M.left := by
      intro Y₁ Y₂ M
      simp
    rw [hsq, hpb]
    simp only [Over.comp_left]
    erw [Category.assoc, Category.assoc, Category.assoc, h1, ← Category.assoc _ (pullback.fst _ p),
      h2, Category.assoc, h3, ← Category.assoc _ (pullback.fst _ p), h2, Category.assoc,
      ← G.L.map_comp, hk, pullback.condition]
    exact Over.w_assoc a p
  -- The first projection of the diagonal section at `V` followed by `p`.
  have hC : ∀ {T : Over ((presheafToSheaf K (Type w)).obj (yoneda.obj V))}
      (m : T ⟶ ⊤_ (Over ((presheafToSheaf K (Type w)).obj (yoneda.obj V)))),
      (m ≫ chartDiagonalSection V ≫
          (toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).map p).left ≫
        CartesianMonoidalCategory.fst _ _ = T.hom ≫ p := by
    intro T m
    have h1 := chartDiagonalSection_fst (J := K) V
    have h2 : ((toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).map p).left =
        p ▷ (presheafToSheaf K (Type w)).obj (yoneda.obj V) := rfl
    simp only [Over.comp_left, h2] at h1 ⊢
    erw [Category.assoc, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      reassoc_of% h1]
    exact Over.w_assoc m p
  have hU' := hsecU (tU ≫ eU.hom.app _) htU
  have hV' := hsecV (tV ≫ eV.hom.app _) htV
  change Lψ.map tU ≫ α.hom.app _ = _
  have hUγ : eqU.functor.map tU ≫ γU.hom.app _ = hTopU.hom ≫ chartDiagonalSection U := by
    rw [← hU', Iso.hom_inv_id_assoc]
    simp [γU]
  have hVγ : eqV.functor.map tV ≫ γV.hom.app _ = hTopV.hom ≫ chartDiagonalSection V := by
    rw [← hV', Iso.hom_inv_id_assoc]
    simp [γV]
  have hk : (hTopU.hom ≫ chartDiagonalSection U).left ≫ CartesianMonoidalCategory.fst _ _ =
      (eqU.functor.obj (⊤_ (Sheaf (J.over U) (Type w)))).hom := by
    have h1 := chartDiagonalSection_fst (J := J) U
    simp only [Over.comp_left] at h1 ⊢
    erw [Category.assoc, h1]
    exact Over.w hTopU.hom
  have hα' : Lψ.map tU ≫ α.hom.app _ =
      eqV.inverse.map (fp.inverseImage.map (eqU.functor.map tU ≫ γU.hom.app _) ≫ sq.inv.app _) ≫
        βV.hom.app _ := by
    simp only [α, Lψ, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Iso.symm_hom, Category.id_comp,
      Functor.comp_map, Functor.map_comp, Category.assoc]
    erw [Category.id_comp]
  have hL : eqV.functor.map (Lψ.map tU ≫ α.hom.app _) ≫ γV.hom.app _ =
      eqV.counitIso.hom.app _ ≫
        (fp.inverseImage.map (eqU.functor.map tU ≫ γU.hom.app _) ≫ sq.inv.app _) := by
    rw [hα', Functor.map_comp, Category.assoc, hβ]
    exact eqV.counitIso.hom.naturality _
  have hR : eqV.functor.map (terminal.from (Lψ.obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫ tV ≫ rV.L.map p) ≫ γV.hom.app _ =
      (eqV.functor.map (terminal.from (Lψ.obj (⊤_ (Sheaf (J.over U) (Type w))))) ≫ hTopV.hom) ≫ chartDiagonalSection V ≫
        (toOver ((presheafToSheaf K (Type w)).obj (yoneda.obj V))).map p := by
    have hnat := γV.hom.naturality p
    simp only [Functor.comp_map] at hnat
    simp only [Functor.map_comp, Category.assoc]
    rw [hnat, reassoc_of% hVγ]
  have hk' : (eqU.functor.map tU ≫ γU.hom.app _).left ≫ CartesianMonoidalCategory.fst _ _ =
      (eqU.functor.obj (⊤_ (Sheaf (J.over U) (Type w)))).hom := by
    rw [hUγ]
    exact hk
  have key : eqV.functor.map (Lψ.map tU ≫ α.hom.app _) ≫ γV.hom.app _ =
      eqV.functor.map (terminal.from (Lψ.obj (⊤_ (Sheaf (J.over U) (Type w)))) ≫ tV ≫ rV.L.map p) ≫ γV.hom.app _ := by
    apply hext
    rw [hL, hR]
    erw [hA _ _ hk', hC]
  exact eqV.functor.map_injective ((cancel_mono _).mp key)

end HodgeAtoms.Stack
