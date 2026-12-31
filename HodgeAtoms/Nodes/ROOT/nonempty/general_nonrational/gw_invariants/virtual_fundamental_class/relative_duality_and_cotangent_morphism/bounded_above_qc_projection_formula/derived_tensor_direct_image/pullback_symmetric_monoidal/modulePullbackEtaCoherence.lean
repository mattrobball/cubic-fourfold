module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.adj_map_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.Concepts.monoidal_adjunction.left_adjoint_id_iso_unit
import HodgeAtoms.Nodes.Concepts.monoidal_adjunction.conjugate_iso_monoidal
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullbackComp_exists.monoidal.canonical.direct_image_comp_eps

public section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

universe w

namespace HodgeAtoms.Stack

/-- Inverting a lax-unit (`ε`) coherence at the monoidal unit gives the oplax-unit
(`η`) coherence: if `ε F ≫ α.app (𝟙_ A) = ε F'` then
`α.app (𝟙_ A) ≫ η F' = η F`. -/
private lemma eta_comp_eq_of_eps_eq
    {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    {F F' : A ⥤ B} [F.Monoidal] [F'.Monoidal] (α : F ⟶ F')
    (h : Functor.LaxMonoidal.ε F ≫ α.app (𝟙_ A) = Functor.LaxMonoidal.ε F') :
    α.app (𝟙_ A) ≫ Functor.OplaxMonoidal.η F' = Functor.OplaxMonoidal.η F := by
  have key : Functor.LaxMonoidal.ε F ≫ (α.app (𝟙_ A) ≫ Functor.OplaxMonoidal.η F') =
      Functor.LaxMonoidal.ε F ≫ Functor.OplaxMonoidal.η F := by
    rw [← Category.assoc, h]
    simp only [Functor.Monoidal.ε_η]
  have h2 := congrArg (fun u => Functor.OplaxMonoidal.η F ≫ u) key
  simp only [← Category.assoc, Functor.Monoidal.η_ε, Category.id_comp] at h2
  exact h2

private lemma homEquiv_comp_of_conjugate
    {A B : Type*} [Category* A] [Category* B]
    {F F' : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : F ⟶ F') (X : A) (Y : B) (h : F'.obj X ⟶ Y) :
    adj.homEquiv X Y (α.app X ≫ h) =
      adj'.homEquiv X Y h ≫ (conjugateEquiv adj' adj α).app Y := by
  rw [conjugateEquiv_apply_app, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    ← Category.assoc (adj'.unit.app X ≫ G'.map h)]
  erw [adj.unit.naturality (adj'.unit.app X ≫ G'.map h)]
  simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, ← G.map_comp]
  rw [α.naturality_assoc, F'.map_comp_assoc]
  erw [adj'.counit.naturality]
  simp only [Functor.id_obj, Functor.id_map, adj'.left_triangle_components_assoc]

/-- The composite-left-adjoint mate of a right-adjoint composition isomorphism that
carries the lax unit map of the composite right adjoint (`RG ⋙ RF`) to that of `RH`
carries the lax unit map of `H` to that of `F ⋙ G`, provided the oplax units of
`F`, `G` and `H` are the ones induced by their adjunctions. -/
private lemma leftAdjointCompIso_ε_of_right_ε
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C]
    {F : A ⥤ B} {RF : B ⥤ A} {G : B ⥤ C} {RG : C ⥤ B} {H : A ⥤ C} {RH : C ⥤ A}
    (adjF : F ⊣ RF) (adjG : G ⊣ RG) (adjH : H ⊣ RH)
    [RF.LaxMonoidal] [RG.LaxMonoidal] [RH.LaxMonoidal] [F.Monoidal] [G.Monoidal] [H.Monoidal]
    (hηF : Functor.OplaxMonoidal.η F =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ F adjF.leftAdjointOplaxMonoidal)
    (hηG : Functor.OplaxMonoidal.η G =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ G adjG.leftAdjointOplaxMonoidal)
    (hηH : Functor.OplaxMonoidal.η H =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ H adjH.leftAdjointOplaxMonoidal)
    (e : RG ⋙ RF ≅ RH)
    (he : Functor.LaxMonoidal.ε (RG ⋙ RF) ≫ e.hom.app (𝟙_ C) =
      Functor.LaxMonoidal.ε RH) :
    Functor.LaxMonoidal.ε H ≫
        (Adjunction.leftAdjointCompIso adjF adjG adjH e).inv.app (𝟙_ A) =
      Functor.LaxMonoidal.ε (F ⋙ G) := by
  have hηFG : Functor.OplaxMonoidal.η (F ⋙ G) =
      @Functor.OplaxMonoidal.η _ _ _ _ _ _ (F ⋙ G)
        (adjF.comp adjG).leftAdjointOplaxMonoidal :=
    Adjunction.comp_leftAdjointOplaxMonoidal_η adjF adjG hηF hηG
  have hη_eq : (Adjunction.leftAdjointCompIso adjF adjG adjH e).inv.app (𝟙_ A) ≫
        Functor.OplaxMonoidal.η (F ⋙ G) = Functor.OplaxMonoidal.η H := by
    apply (adjH.homEquiv (𝟙_ A) (𝟙_ C)).injective
    rw [homEquiv_comp_of_conjugate adjH (adjF.comp adjG)]
    have hconj : conjugateEquiv (adjF.comp adjG) adjH
        (Adjunction.leftAdjointCompIso adjF adjG adjH e).inv = e.hom :=
      Adjunction.conjugateEquiv_leftAdjointCompIso_inv adjF adjG adjH e
    rw [hconj, hηFG, hηH, Adjunction.leftAdjointOplaxMonoidal_η,
      Adjunction.leftAdjointOplaxMonoidal_η, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, he]
  have h1 := congrArg
    (fun u => Functor.LaxMonoidal.ε H ≫ u ≫ Functor.LaxMonoidal.ε (F ⋙ G)) hη_eq
  rw [Category.assoc, Functor.Monoidal.η_ε, Category.comp_id, ← Category.assoc,
    Functor.Monoidal.ε_η, Category.id_comp] at h1
  exact h1

private lemma directImageIdIso_ε_aux
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) :
    (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R)).ε ≫
      (moduleDirectImageIdIso R).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
    𝟙 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) := by
  have hAdj := ringedDirectImage_adjMap_laws.1 R
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change ((moduleDirectImageRingMap (RingedToposMorphism.id R)).hom.app V) r = r
  rw [moduleDirectImageRingMap_def, sheafCompose_map_hom, Functor.whiskerRight_app]
  have hV := congrArg (fun h => h.hom.app V r) hAdj
  simp only [sheafCompose_map_hom, Functor.whiskerRight_app,
    ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at hV
  exact hV

private lemma pullbackIdIso_ε_aux
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) :
    letI := modulePullbackMonoidal R R (RingedToposMorphism.id R)
    Functor.LaxMonoidal.ε (modulePullback R R (RingedToposMorphism.id R)) ≫
      (modulePullbackIdIso R).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
    𝟙 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) := by
  rw [modulePullbackIdIso]
  exact @Adjunction.leftAdjointIdIso_ε_of_right_ε _ _ _ _ _
    (modulePullbackDirectImageAdjunction R R (RingedToposMorphism.id R))
    (moduleDirectImageLaxMonoidal R R (RingedToposMorphism.id R))
    (modulePullbackMonoidal R R (RingedToposMorphism.id R))
    rfl (moduleDirectImageIdIso R) (directImageIdIso_ε_aux R)

private lemma directImageTwoIso_ε_aux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f') :
    (moduleDirectImageLaxMonoidal R S f').ε ≫
      (moduleDirectImageTwoIso a).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) =
    (moduleDirectImageLaxMonoidal R S f).ε := by
  have hAdj := ringedDirectImage_adjMap_laws.2.2 a
  have hAdjInv :
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f'.geometric).homEquiv R S
            f'.structureMap) ≫
        a.toGeometricIso.beta.inv.app ((sheafCompose K (forget CommRingCat.{w})).obj S) =
      (sheafCompose J (forget CommRingCat.{w})).map
          ((RingedToposMorphism.ringedInverseDirectAdjunction f.geometric).homEquiv R S
            f.structureMap) := by
    rw [← hAdj]
    erw [Category.assoc, a.toGeometricIso.beta.hom_inv_id_app, Category.comp_id]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change (a.toGeometricIso.beta.inv.app ((sheafCompose K (forget CommRingCat.{w})).obj S)).hom.app V
      ((moduleDirectImageRingMap f').hom.app V r) =
    (moduleDirectImageRingMap f).hom.app V r
  rw [moduleDirectImageRingMap_def, moduleDirectImageRingMap_def]
  exact ConcreteCategory.congr_hom (CC := fun X => X)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hAdjInv) V) r

private lemma pullbackTwoIso_ε_aux
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (a : RingedToposMorphism.Iso f f') :
    letI := modulePullbackMonoidal R S f
    letI := modulePullbackMonoidal R S f'
    ε (modulePullback R S f) ≫
      (modulePullbackTwoIso a).hom.app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
    ε (modulePullback R S f') := by
  rw [modulePullbackTwoIso_def]
  exact @Adjunction.conjugateIso_ε_of_right_ε _ _ _ _ _ _ _ _ _ _
    (modulePullbackDirectImageAdjunction R S f)
    (modulePullbackDirectImageAdjunction R S f')
    (moduleDirectImageLaxMonoidal R S f)
    (moduleDirectImageLaxMonoidal R S f')
    (modulePullbackMonoidal R S f)
    (modulePullbackMonoidal R S f')
    rfl rfl (moduleDirectImageTwoIso a) (directImageTwoIso_ε_aux a)

private lemma directImageCompIso_ε_aux
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    letI := moduleDirectImageLaxMonoidal S T g
    letI := moduleDirectImageLaxMonoidal R S f
    letI := moduleDirectImageLaxMonoidal R T (RingedToposMorphism.comp f g)
    ε (moduleDirectImage g ⋙ moduleDirectImage f) ≫
        (moduleDirectImageCompIso f g).hom.app
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf T))) =
      ε (moduleDirectImage (RingedToposMorphism.comp f g)) := by
  rw [Functor.LaxMonoidal.comp_ε, Category.assoc]
  exact CategoryTheory.Sheaf.moduleDirectImageCompIso_ε f g

private lemma pullbackCompIso_ε_aux
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    letI := modulePullbackMonoidal R T (RingedToposMorphism.comp f g)
    letI := modulePullbackMonoidal R S f
    letI := modulePullbackMonoidal S T g
    ε (modulePullback R T (RingedToposMorphism.comp f g)) ≫
        (modulePullbackCompIso f g).hom.app
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
      ε (modulePullback R S f ⋙ modulePullback S T g) := by
  rw [modulePullbackCompIso_def]
  letI := moduleDirectImageLaxMonoidal R S f
  letI := moduleDirectImageLaxMonoidal S T g
  letI := moduleDirectImageLaxMonoidal R T (RingedToposMorphism.comp f g)
  letI := modulePullbackMonoidal R S f
  letI := modulePullbackMonoidal S T g
  letI := modulePullbackMonoidal R T (RingedToposMorphism.comp f g)
  exact leftAdjointCompIso_ε_of_right_ε
    (modulePullbackDirectImageAdjunction R S f)
    (modulePullbackDirectImageAdjunction S T g)
    (modulePullbackDirectImageAdjunction R T (RingedToposMorphism.comp f g))
    rfl rfl rfl (moduleDirectImageCompIso f g) (directImageCompIso_ε_aux f g)

theorem modulePullbackIdIso_eta
    {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) :
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R R (RingedToposMorphism.id R)
    (CategoryTheory.Sheaf.modulePullbackIdIso R).hom.app
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) =
      Functor.OplaxMonoidal.η (modulePullback R R (RingedToposMorphism.id R)) := by
  letI := modulePullbackMonoidal R R (RingedToposMorphism.id R)
  have hη := eta_comp_eq_of_eps_eq (CategoryTheory.Sheaf.modulePullbackIdIso R).hom
    (pullbackIdIso_ε_aux R)
  have hidη : Functor.OplaxMonoidal.η (𝟭 (SheafOfModules.{w} (ringCatSheaf R))) =
      𝟙 (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) := rfl
  simp only [hidη, Category.comp_id] at hη
  exact hη

theorem modulePullbackTwoIso_eta
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {f f' : RingedToposMorphism R S} (e : RingedToposMorphism.Iso f f') :
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R S f
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R S f'
    (CategoryTheory.Sheaf.modulePullbackTwoIso e).hom.app
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) ≫
        Functor.OplaxMonoidal.η (modulePullback R S f') =
      Functor.OplaxMonoidal.η (modulePullback R S f) := by
  letI := modulePullbackMonoidal R S f
  letI := modulePullbackMonoidal R S f'
  exact eta_comp_eq_of_eps_eq (CategoryTheory.Sheaf.modulePullbackTwoIso e).hom
    (pullbackTwoIso_ε_aux e)

theorem modulePullbackCompIso_eta
    {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : RingedToposMorphism R S) (g : RingedToposMorphism S T) :
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R S f
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal R T (RingedToposMorphism.comp f g)
    letI := CategoryTheory.Sheaf.modulePullbackMonoidal S T g
    (CategoryTheory.Sheaf.modulePullbackCompIso f g).hom.app
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) ≫
        ((modulePullback S T g).map
            (Functor.OplaxMonoidal.η (modulePullback R S f)) ≫
          Functor.OplaxMonoidal.η (modulePullback S T g)) =
      Functor.OplaxMonoidal.η (modulePullback R T (RingedToposMorphism.comp f g)) := by
  letI := modulePullbackMonoidal R S f
  letI := modulePullbackMonoidal S T g
  letI := modulePullbackMonoidal R T (RingedToposMorphism.comp f g)
  have hη := eta_comp_eq_of_eps_eq (CategoryTheory.Sheaf.modulePullbackCompIso f g).hom
    (pullbackCompIso_ε_aux f g)
  have hcompη : Functor.OplaxMonoidal.η
        (modulePullback R S f ⋙ modulePullback S T g) =
      (modulePullback S T g).map (Functor.OplaxMonoidal.η (modulePullback R S f)) ≫
        Functor.OplaxMonoidal.η (modulePullback S T g) :=
    Functor.OplaxMonoidal.comp_η (modulePullback R S f) (modulePullback S T g)
  rw [hcompη] at hη
  exact hη

end HodgeAtoms.Stack
