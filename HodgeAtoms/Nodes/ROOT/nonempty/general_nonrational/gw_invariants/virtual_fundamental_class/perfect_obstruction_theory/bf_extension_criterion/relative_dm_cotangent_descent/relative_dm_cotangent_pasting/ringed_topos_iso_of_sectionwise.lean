module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism on sheafified representables extends to a geometric isomorphism. -/
theorem geometricIso_of_representables {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f g : GeometricMorphism J K)
    (eRep : (yoneda ⋙ presheafToSheaf J (Type w) ⋙ f.L) ≅
      (yoneda ⋙ presheafToSheaf J (Type w) ⋙ g.L)) :
    ∃ α : GeometricMorphism.Iso f g, ∀ V : C,
      α.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V)) = eRep.hom.app V := by
  let F₁ := f
  let F₂ := g
  let S := presheafToSheaf J (Type w)
  have ha : ∃ a : F₁.L ≅ F₂.L, ∀ V : C, a.hom.app (S.obj (yoneda.obj V)) =
      eRep.hom.app V := by
    let G₁ := S ⋙ F₁.L
    let G₂ := S ⋙ F₂.L
    have : PreservesColimitsOfSize.{w, w} G₁ :=
      ((sheafificationAdjunction J (Type (w))).comp F₁.adj).leftAdjoint_preservesColimits
    have : PreservesColimitsOfSize.{w, w} G₂ :=
      ((sheafificationAdjunction J (Type (w))).comp F₂.adj).leftAdjoint_preservesColimits
    let P := Cᵒᵖ ⥤ Type (w)
    let Y : C ⥤ P := uliftYoneda.{w, w}
    let i : Y ≅ yoneda := uliftYonedaIsoYoneda.{w, w} (C := C)
    let i₁ := Functor.isoWhiskerRight i G₁
    let i₂ := Functor.isoWhiskerRight i G₂
    have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} i₁
    have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{0} i₂
    let γ : G₁ ≅ G₂ := G₁.leftKanExtensionUniqueOfIso i₁.inv eRep G₂ i₂.inv
    have hγhom : γ.hom = G₁.descOfIsLeftKanExtension i₁.inv G₂ (eRep.hom ≫ i₂.inv) :=
      Functor.leftKanExtensionUniqueOfIso_hom G₁ i₁.inv eRep G₂ i₂.inv
    have hγ (V : C) : γ.hom.app (yoneda.obj V) = eRep.hom.app V := by
      have hfac := G₁.descOfIsLeftKanExtension_fac_app i₁.inv G₂ (eRep.hom ≫ i₂.inv) V
      have hn := γ.hom.naturality (i.inv.app V)
      change i₁.inv.app V ≫ γ.hom.app (Y.obj V) =
        γ.hom.app (yoneda.obj V) ≫ i₂.inv.app V at hn
      have hc : γ.hom.app (yoneda.obj V) ≫ i₂.inv.app V =
          eRep.hom.app V ≫ i₂.inv.app V := hn.symm.trans (by
        rw [hγhom]
        exact hfac)
      have hpost (m : G₁.obj (yoneda.obj V) ⟶ G₂.obj (yoneda.obj V)) :
          (m ≫ i₂.inv.app V) ≫ i₂.hom.app V = m :=
        (Category.assoc m (i₂.inv.app V) (i₂.hom.app V)).trans
          ((congrArg (m ≫ ·) (Iso.inv_hom_id_app i₂ V)).trans (Category.comp_id m))
      exact (hpost (γ.hom.app (yoneda.obj V))).symm.trans
        ((congrArg (· ≫ i₂.hom.app V) hc).trans (hpost (eRep.hom.app V)))
    let Q := Sheaf J (Type (w))
    let Sh := Sheaf K (Type (w))
    let descent := Localization.fullyFaithfulWhiskeringLeft (C := P) (D := Q) S
      (GrothendieckTopology.W J (A := Type (w))) Sh
    let a : F₁.L ≅ F₂.L := descent.preimageIso γ
    have ha : Functor.whiskerLeft S a.hom = γ.hom := by
      change Functor.whiskerLeft S (descent.preimageIso γ).hom = γ.hom
      rw [Functor.FullyFaithful.preimageIso_hom descent γ]
      exact descent.map_preimage γ.hom
    exact ⟨a, fun V => (NatTrans.congr_app ha (yoneda.obj V)).trans (hγ V)⟩
  obtain ⟨a, ha⟩ := ha
  refine ⟨Sheaf.RingedToposMorphism.geometricIsoFromInverseImage a, ?_⟩
  intro V
  rw [(Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections a).1]
  exact ha V

set_option backward.isDefEq.respectTransparency false in
/-- A geometric isomorphism is ringed when it gives the same pullback of each
ring section at each generalized point of a sheafified representable. -/
theorem ringedIso_of_pulledBackSections {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    (f g : RingedToposMorphism A B) (α : GeometricMorphism.Iso f.geometric g.geometric)
    (hfunctions : ∀ (V : C) (W : D)
      (x : (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op W))
      (s : A.obj.obj (op V)),
      cotangentPulledBackRingSections g.geometric g.structureMap
        ((α.alpha.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).hom.app (op W) x) s =
      cotangentPulledBackRingSections f.geometric f.structureMap x s) :
    Nonempty (RingedToposMorphism.Iso f g) := by
  let c := (RingedToposMorphism.inverseImageTwoMorphismComparison α).hom.app A ≫ g.structureMap
  have hlocal : ∀ (V : C) (W : D)
      (x : (f.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op W))
      (s : A.obj.obj (op V)),
      c.hom.app (op W) (cotangentPulledBackRingSections f.geometric (𝟙 _) x s) =
      f.structureMap.hom.app (op W) (cotangentPulledBackRingSections f.geometric (𝟙 _) x s) := by
    intro V W x s
    exact (pulledBackRingSections_twoMorphism α g.structureMap x s).trans
      ((hfunctions V W x s).trans
        ((ringedInverseImage_sections_locally_pulledBack f.geometric A).2 f.structureMap x s))
  have hRing : c = f.structureMap := by
    apply InducedCategory.hom_ext
    apply NatTrans.ext
    funext W
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    obtain ⟨S, hS, hgen⟩ := (ringedInverseImage_sections_locally_pulledBack f.geometric A).1 W.unop y
    let T := (sheafCompose K (forget CommRingCat.{w})).obj B
    have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1 T.property).isSeparated S hS
    apply hsep.ext
    intro Z k hk
    obtain ⟨V, x, s, hs⟩ := hgen k hk
    refine (c.hom.naturality_apply k.op y).symm.trans ?_
    refine (?_ : c.hom.app (op Z) _ = f.structureMap.hom.app (op Z) _).trans
      (f.structureMap.hom.naturality_apply k.op y)
    rw [← hs]
    exact hlocal V Z x s
  exact ⟨⟨α, hRing⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a ring section back along a composite can be evaluated after
applying the second inverse image to the first evaluation map. -/
theorem ringedComposite_sectionEvaluation {C D E : Type w} [SmallCategory C]
    [SmallCategory D] [SmallCategory E] {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} {L : GrothendieckTopology E}
    {A : Sheaf J CommRingCat.{w}} {B : Sheaf K CommRingCat.{w}}
    {T : Sheaf L CommRingCat.{w}} (f : RingedToposMorphism A B)
    (g : RingedToposMorphism B T) (V : C) (W : E)
    (x : ((f.comp g).geometric.L.obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op W))
    (s : A.obj.obj (op V)) :
    let lv := ((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj V)
      ((sheafCompose J (forget CommRingCat.{w})).obj A)).symm (yonedaEquiv.symm s)
    cotangentPulledBackRingSections (f.comp g).geometric (f.comp g).structureMap x s =
      ((sheafCompose L (forget CommRingCat.{w})).map g.structureMap).hom.app (op W)
        ((g.geometric.L.map (f.geometric.L.map lv ≫
          (sheafCompose K (forget CommRingCat.{w})).map f.structureMap)).hom.app (op W) x) := by
  intro lv
  have h := pulledBackRingSections_eval (f.comp g).geometric (f.comp g).structureMap x s
  change ((f.comp g).geometric.L.map lv ≫
    (sheafCompose L (forget CommRingCat.{w})).map (f.comp g).structureMap).hom.app (op W) x = _ at h
  rw [← h, ringedComposite_underlyingStructureMap]
  change ((g.geometric.L.map (f.geometric.L.map lv) ≫
    (g.geometric.L.map ((sheafCompose K (forget CommRingCat.{w})).map f.structureMap) ≫
      (sheafCompose L (forget CommRingCat.{w})).map g.structureMap)).hom.app (op W)) x = _
  rw [← Category.assoc, ← Functor.map_comp]
  rfl

end HodgeAtoms.Stack
