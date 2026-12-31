module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.restrict.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict.api
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackObjUnitIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

/-- Restricting the canonical structure-sheaf frame along a morphism of affine schemes gives the
canonical structure-sheaf frame of the composite. -/
theorem lineFrameRestrict_structureSheafFrame {B B' : Type u} [CommRing B] [CommRing B']
    {C : Scheme.{u}} (g : Spec (CommRingCat.of B') ⟶ Spec (CommRingCat.of B))
    (k : Spec (CommRingCat.of B) ⟶ C) :
    lineFrameRestrict g k (structureSheafFrame k) = structureSheafFrame (g ≫ k) := by
  have hk : structureSheafFrame k = pullbackObjUnitIso k ≪≫ unitIsoTildeULift B := by
    rw [structureSheafFrame_eq, unitIsoTildeULift_eq]; rfl
  have hgk : structureSheafFrame (g ≫ k) = pullbackObjUnitIso (g ≫ k) ≪≫ unitIsoTildeULift B' := by
    rw [structureSheafFrame_eq, unitIsoTildeULift_eq]; rfl
  refine (lineFrameRestrict_eq_frame g k (structureSheafFrame k)).trans ?_
  rw [hk, hgk]
  congr 1
  rw [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  ext1
  exact (congrArg Iso.hom (pullbackFrameRestrict_eq g k (pullbackObjUnitIso k))).trans
    (Scheme.Modules.pullbackObjUnitIso_comp g k)

/-- Restricting a target frame along an affine morphism commutes with the pullback-composition
and congruence identifications along a factorization `a = j ≫ ι`. -/
theorem targetFrameRestrict_pullbackComp_congr {V C : Scheme.{u}} (ι : V ⟶ C)
    {B B' : CommRingCat.{u}} (u : Spec B' ⟶ Spec B) (j : Spec B ⟶ V) (a : Spec B ⟶ C)
    (e : a = j ≫ ι) (e' : u ≫ a = (u ≫ j) ≫ ι) (M : C.Modules)
    (ℓ : (pullback a).obj M ≅ tilde (ModuleCat.of B B)) :
    (pullbackComp (u ≫ j) ι).app M ≪≫ (Scheme.Modules.pullbackCongr e'.symm).app M ≪≫
        targetFrameRestrict u a ℓ =
      targetFrameRestrict u j
        ((pullbackComp j ι).app M ≪≫ (Scheme.Modules.pullbackCongr e.symm).app M ≪≫ ℓ) := by
  subst e
  ext1
  rw [targetFrameRestrict_eq, targetFrameRestrict_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc]
  congr 2

/-- Restricting the affine chart differential of `y` along a smaller affine open `Spec φ` gives the
affine chart differential of `φ y`. -/
theorem affineChartDifferential_restrict {P S : Scheme.{u}} (p : P ⟶ S)
    {B B' : CommRingCat.{u}} (φ : B →+* B')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
    (j : Spec B ⟶ P) [IsOpenImmersion j] (y : B)
    (hU : (Spec.map (CommRingCat.ofHom φ) ≫ j) ''ᵁ ⊤ ≤ j ''ᵁ ⊤) :
    (relativeDifferentialSheaf p).presheaf.map (homOfLE hU).op (affineChartDifferential p j y) =
      affineChartDifferential p (Spec.map (CommRingCat.ofHom φ) ≫ j) (φ y) := by
  let u : Spec B' ⟶ Spec B := Spec.map (CommRingCat.ofHom φ)
  have hsec : P.presheaf.map (homOfLE hU).op (affineChartSection j y) =
      affineChartSection (u ≫ j) (φ y) := by
    have hcomp : P.presheaf.map (homOfLE hU).op ≫ ((u ≫ j).appIso ⊤).hom =
        (j.appIso ⊤).hom ≫ u.appTop := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
      exact (Scheme.Hom.appLE_comp_appLE u j (j ''ᵁ ⊤) ⊤ ⊤ (j.preimage_image_eq ⊤).ge
        u.preimage_top.ge).symm
    have hmor : (Scheme.ΓSpecIso B).inv ≫ (j.appIso ⊤).inv ≫ P.presheaf.map (homOfLE hU).op =
        CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso B').inv ≫ ((u ≫ j).appIso ⊤).inv := by
      rw [← cancel_mono ((u ≫ j).appIso ⊤).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hcomp, Iso.inv_hom_id_assoc]
      exact (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)).symm
    rw [affineChartSection_eq, affineChartSection_eq]
    exact congrArg (fun f : B ⟶ Γ(P, (u ≫ j) ''ᵁ ⊤) => f y) hmor
  let α := InducedCategory.Hom.hom
    (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      (Scheme.sheaf _) (Scheme.sheaf _)).symm ⟨p.c⟩)
  have hd := ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' α).postcomp
    ((PresheafOfModules.sheafificationAdjunction (𝟙 P.ringCatSheaf.obj)).unit.app _)).d_map
      (homOfLE hU).op (affineChartSection j y)
  rw [affineChartDifferential_eq, affineChartDifferential_eq, ← hsec]
  exact hd.symm

/-- A frame sending a local section `w` over an affine open `j` to `1` restricts along an affine
open immersion `u` to a frame sending the restriction of `w` to `1`. -/
theorem isFrameOfSection_restrict {P : Scheme.{u}} {M : P.Modules}
    {B B' : CommRingCat.{u}} (j : Spec B ⟶ P) [IsOpenImmersion j]
    (u : Spec B' ⟶ Spec B) [IsOpenImmersion u]
    (t : (pullback j).obj M ≅ tilde (ModuleCat.of B B))
    (w : Γ(M, j ''ᵁ ⊤)) (hU : (u ≫ j) ''ᵁ ⊤ ≤ j ''ᵁ ⊤)
    (w' : Γ(M, (u ≫ j) ''ᵁ ⊤)) (hw : M.presheaf.map (homOfLE hU).op w = w')
    (ht : IsFrameOfSection j t w) :
    IsFrameOfSection (u ≫ j) (targetFrameRestrict u j t) w' := by
  rw [isFrameOfSection_iff] at ht ⊢
  rw [← hw, Scheme.Hom.pullbackSectionsLE_map (u ≫ j) M (j ''ᵁ ⊤) ⊤
    (((u ≫ j).preimage_image_eq ⊤).ge.trans ((TopologicalSpace.Opens.map (u ≫ j).base).map (homOfLE hU)).le)
    (homOfLE hU) ((u ≫ j).preimage_image_eq ⊤).ge w]
  rw [targetFrameRestrict_eq, affineSelfFrame_eq]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have hstep1 : ((pullbackComp u j).inv.app M ≫ (pullback u).map t.hom).app ⊤
      ((u ≫ j).pullbackSectionsLE M (j ''ᵁ ⊤) ⊤
        (u.preimage_top.ge.trans (Set.preimage_mono (j.preimage_image_eq ⊤).ge)) w) =
      u.pullbackSectionsLE (tilde (ModuleCat.of B B)) ⊤ ⊤ u.preimage_top.ge
        (tilde.toOpen (ModuleCat.of B B) ⊤ (1 : B)) := by
    rw [Scheme.Hom.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE j M (j ''ᵁ ⊤) u ⊤
      (j.preimage_image_eq ⊤).ge t.hom u.preimage_top.ge w, ht]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hstep1
  have hstep2 : ((pullback u).map (tildeSelf (R := B)).hom).app ⊤
      (u.pullbackSectionsLE (tilde (ModuleCat.of B B)) ⊤ ⊤ u.preimage_top.ge
        (tilde.toOpen (ModuleCat.of B B) ⊤ (1 : B))) =
      u.pullbackSectionsLE (𝟙_ (Spec B).Modules) ⊤ ⊤ u.preimage_top.ge
        ((tildeSelf (R := B)).hom.app ⊤ (tilde.toOpen (ModuleCat.of B B) ⊤ (1 : B))) :=
    Scheme.Hom.pullbackSectionsLE_naturality u (tilde (ModuleCat.of B B)) ⊤ ⊤ u.preimage_top.ge
      (tildeSelf (R := B)).hom (tilde.toOpen (ModuleCat.of B B) ⊤ (1 : B))
  let oneB : Γ(Spec B, ⊤) := 1
  let oneB' : Γ(Spec B', ⊤) := 1
  have h1 : ∀ (A : CommRingCat.{u}),
      (tildeSelf (R := A)).hom.app ⊤ (tilde.toOpen (ModuleCat.of A A) ⊤ (1 : A)) =
        (1 : Γ(Spec A, ⊤)) := fun A => by
    change (Scheme.ΓSpecIso A).inv (1 : A) = 1
    exact map_one (Scheme.ΓSpecIso A).inv.hom
  have h1_inv : (tildeSelf (R := B')).inv.app ⊤ oneB' =
      tilde.toOpen (ModuleCat.of B' B') ⊤ (1 : B') :=
    (congrArg ((tildeSelf (R := B')).inv.app ⊤) (h1 B').symm).trans
      (congr($(tildeSelf.hom_inv_id).app ⊤ _))
  have hstep3 : (pullbackObjUnitIso u).hom.app ⊤
      (u.pullbackSectionsLE (𝟙_ (Spec B).Modules) ⊤ ⊤ u.preimage_top.ge oneB) = oneB' :=
    (pullbackObjUnitIso_pullbackSectionsLE u ⊤ ⊤ u.preimage_top.ge oneB).trans
      (map_one (u.appLE ⊤ ⊤ u.preimage_top.ge).hom)
  refine (congrArg ((tildeSelf (R := B')).inv.app ⊤)
    (congrArg ((pullbackObjUnitIso u).hom.app ⊤)
      ((congrArg (((pullback u).map (tildeSelf (R := B)).hom).app ⊤) hstep1).trans
        (hstep2.trans
          (congrArg (u.pullbackSectionsLE (𝟙_ (Spec B).Modules) ⊤ ⊤ u.preimage_top.ge)
            (h1 B)))))).trans ?_
  exact (congrArg ((tildeSelf (R := B')).inv.app ⊤) hstep3).trans h1_inv

end HodgeAtoms
