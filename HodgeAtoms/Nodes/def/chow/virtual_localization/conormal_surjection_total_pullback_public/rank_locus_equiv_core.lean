module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_iso_of_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.fiberwise_equiv_of_total_equiv
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.shear_api.general.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_equiv_fibrewise

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

attribute [local instance] Pseudofunctor.StrongTrans.homCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Given two stacks `X, Y` over a scheme and closed immersions `mX : X → Z`, `mY : Y → Z`
whose total functors have the same full-subcategory image `P` and are essentially surjective
onto it, there are mutually inverse fibrewise equivalences `φ : X → Y`, `ψ : Y → X` over the
base, with 2-isomorphisms identifying `φ ; mY` with `mX` and `ψ ; mX` with `mY`. -/
theorem exists_stackOver_equiv_of_closedImmersion_essSurj {S : Scheme.{u}}
    {X Y Z : StackOver S}
    (mX : StackOver.Hom X Z) (mY : StackOver.Hom Y Z)
    (hclosedX : IsClosedImmersion mX.left) (hclosedY : IsClosedImmersion mY.left)
    (P : ObjectProperty Z.X.toSchPseudofunctor.CoGrothendieck)
    (hPX : ∀ x, P ((Pseudofunctor.CoGrothendieck.map mX.left).obj x))
    (hPY : ∀ y, P ((Pseudofunctor.CoGrothendieck.map mY.left).obj y))
    (hEssX : (P.lift (Pseudofunctor.CoGrothendieck.map mX.left) hPX).EssSurj)
    (hEssY : (P.lift (Pseudofunctor.CoGrothendieck.map mY.left) hPY).EssSurj) :
    ∃ (φ : StackOver.Hom X Y) (ψ : StackOver.Hom Y X),
      φ.left.IsFiberwiseEquiv ∧ ψ.left.IsFiberwiseEquiv ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
        φ.left.vcomp ψ.left) ≅ 𝟙 _) ∧
      Nonempty ((show Y.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        ψ.left.vcomp φ.left) ≅ 𝟙 _) ∧
      Nonempty ((show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
        φ.left.vcomp mY.left) ≅ mX.left) ∧
      Nonempty ((show Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
        ψ.left.vcomp mX.left) ≅ mY.left) := by
  let F₀ := Pseudofunctor.CoGrothendieck.map mY.left
  let F₁ := Pseudofunctor.CoGrothendieck.map mX.left
  let c : Y.X.toSchPseudofunctor.CoGrothendieck ⥤ P.FullSubcategory := P.lift F₀ hPY
  let g : X.X.toSchPseudofunctor.CoGrothendieck ⥤ P.FullSubcategory := P.lift F₁ hPX
  have hc_comp : c ⋙ P.ι = F₀ := P.lift_comp_ι F₀ hPY
  have hg_comp : g ⋙ P.ι = F₁ := P.lift_comp_ι F₁ hPX
  have hmap₀ := isClosedImmersion_map_fullyFaithful mY.left hclosedY
  have hmap := isClosedImmersion_map_fullyFaithful mX.left hclosedX
  have hc_full : c.Full := by
    haveI : F₀.Full := hmap₀.1
    exact Functor.Full.of_comp_faithful_iso (eqToIso hc_comp)
  have hc_faithful : c.Faithful := by
    haveI : F₀.Faithful := hmap₀.2
    exact Functor.Faithful.of_comp_eq hc_comp
  haveI hcEquiv : c.IsEquivalence := ⟨hc_faithful, hc_full, hEssY⟩
  have hg_full : g.Full := by
    haveI : F₁.Full := hmap.1
    exact Functor.Full.of_comp_faithful_iso (eqToIso hg_comp)
  have hg_faithful : g.Faithful := by
    haveI : F₁.Faithful := hmap.2
    exact Functor.Faithful.of_comp_eq hg_comp
  haveI hgEquiv : g.IsEquivalence := ⟨hg_faithful, hg_full, hEssX⟩
  let π : P.FullSubcategory ⥤ Scheme.{u} :=
    P.ι ⋙ Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor
  have hc_forget : c ⋙ π =
      Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor := by
    change c ⋙ (P.ι ⋙ Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor) = _
    rw [← Functor.assoc, hc_comp]
    exact Pseudofunctor.CoGrothendieck.map_comp_forget mY.left
  have hg_forget : g ⋙ π =
      Pseudofunctor.CoGrothendieck.forget X.X.toSchPseudofunctor := by
    change g ⋙ (P.ι ⋙ Pseudofunctor.CoGrothendieck.forget Z.X.toSchPseudofunctor) = _
    rw [← Functor.assoc, hg_comp]
    exact Pseudofunctor.CoGrothendieck.map_comp_forget mX.left
  have hH : ∀ U : Scheme.{u}ᵒᵖ, IsGroupoid (Y.X.toSchPseudofunctor.obj ⟨U⟩) :=
    fun U => inferInstance
  obtain ⟨φ_raw, e_tot, he_base⟩ :=
    exists_strongTrans_of_model (F := X.X.toSchPseudofunctor)
      (H := Y.X.toSchPseudofunctor) hH π c hc_forget g hg_forget
  have hφm : Nonempty ((show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
      φ_raw.vcomp mY.left) ≅ mX.left) := by
    let hA : (Pseudofunctor.CoGrothendieck.map φ_raw ⋙ c) ⋙ P.ι =
        Pseudofunctor.CoGrothendieck.map φ_raw ⋙ (c ⋙ P.ι) :=
      Functor.assoc (Pseudofunctor.CoGrothendieck.map φ_raw) c P.ι
    let hB : Pseudofunctor.CoGrothendieck.map φ_raw ⋙ (c ⋙ P.ι) =
        Pseudofunctor.CoGrothendieck.map φ_raw ⋙
          Pseudofunctor.CoGrothendieck.map mY.left :=
      congrArg (fun K => Pseudofunctor.CoGrothendieck.map φ_raw ⋙ K) hc_comp
    let hD : g ⋙ P.ι = Pseudofunctor.CoGrothendieck.map mX.left := hg_comp
    let eMap : Pseudofunctor.CoGrothendieck.map (φ_raw.vcomp mY.left) ≅
        Pseudofunctor.CoGrothendieck.map mX.left :=
      Pseudofunctor.CoGrothendieck.mapCompIso φ_raw mY.left ≪≫
        eqToIso hB.symm ≪≫ eqToIso hA.symm ≪≫
        Functor.isoWhiskerRight e_tot P.ι ≪≫ eqToIso hD
    refine strongTransIso_of_mapIso (φ_raw.vcomp mY.left) mX.left eMap ?_
    intro x
    change (eMap.hom.app x).base = 𝟙 x.base
    obtain ⟨_, hh⟩ := he_base x
    have eqToHom_base : ∀ {a b : Z.X.toSchPseudofunctor.CoGrothendieck} (h : a = b),
        (eqToHom h).base =
          eqToHom (congrArg Pseudofunctor.CoGrothendieck.base h) := by
      intro a b h
      cases h
      rfl
    have h1 : ((Pseudofunctor.CoGrothendieck.mapCompIso φ_raw mY.left).hom.app x).base =
        𝟙 x.base :=
      mapCompIso_hom_base φ_raw mY.left x
    have h2 : ((eqToIso hB.symm).hom.app x).base = 𝟙 x.base := by
      rw [eqToIso.hom, eqToHom_app, eqToHom_base]
      exact eqToHom_refl x.base _
    have h3 : ((eqToIso hA.symm).hom.app x).base = 𝟙 x.base := by
      rw [eqToIso.hom, eqToHom_app, eqToHom_base]
      exact eqToHom_refl x.base _
    have h4 : ((Functor.isoWhiskerRight e_tot P.ι).hom.app x).base = 𝟙 x.base := by
      rw [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, ObjectProperty.ι_map]
      change π.map (e_tot.hom.app x) = 𝟙 x.base
      rw [hh]
      exact eqToHom_refl x.base _
    have h5 : ((eqToIso hD).hom.app x).base = 𝟙 x.base := by
      rw [eqToIso.hom, eqToHom_app, eqToHom_base]
      exact eqToHom_refl x.base _
    dsimp only [eMap]
    simp only [Iso.trans_hom, NatTrans.comp_app,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      h1, h2, h3, h4, h5]
    rfl
  have hstr : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj (.mk (op T))),
      Y.str ((φ_raw.app (.mk (op T))).toFunctor.obj x) = X.str x := by
    intro T x
    obtain ⟨hφm⟩ := hφm
    let e : (φ_raw.vcomp mY.left).app (.mk (op T)) ⟶ mX.left.app (.mk (op T)) :=
      hφm.hom.as.app (.mk (op T))
    let y : Y.X.toSchPseudofunctor.obj (.mk (op T)) :=
      (φ_raw.app (.mk (op T))).toFunctor.obj x
    have h1 : Z.str ((φ_raw.vcomp mY.left).app (.mk (op T)) |>.toFunctor.obj x) =
        Z.str (mX.left.app (.mk (op T)) |>.toFunctor.obj x) :=
      StacksBridge.str_eq_of_hom Z (e.toNatTrans.app x)
    have h2 : Z.str ((mY.left.app (.mk (op T))).toFunctor.obj y) = Y.str y :=
      StackOver.Hom.str_app mY T y
    have h3 : Z.str ((mX.left.app (.mk (op T))).toFunctor.obj x) = X.str x :=
      StackOver.Hom.str_app mX T x
    exact h2.symm.trans (h1.trans h3)
  let φ : StackOver.Hom X Y := StackOver.Hom.mk' φ_raw hstr
  have hφ_raw_eq : φ.left = φ_raw := rfl
  have hφEquiv : φ.left.IsFiberwiseEquiv := by
    haveI : (Pseudofunctor.CoGrothendieck.map φ_raw ⋙ c).IsEquivalence :=
      Functor.isEquivalence_of_iso e_tot.symm
    haveI hmapφ : (Pseudofunctor.CoGrothendieck.map φ_raw).IsEquivalence :=
      Functor.isEquivalence_of_comp_right (Pseudofunctor.CoGrothendieck.map φ_raw) c
    rw [hφ_raw_eq]
    exact isFiberwiseEquiv_of_map_isEquivalence φ_raw hmapφ
  obtain ⟨ψ, hψEquiv, ⟨hψφ⟩, ⟨hφψ⟩⟩ :=
    StackOver.exists_inverse_of_isFiberwiseEquiv φ hφEquiv
  obtain ⟨hφm⟩ := hφm
  have hφm' : (show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
      φ.left.vcomp mY.left) ≅ mX.left := by
    rw [hφ_raw_eq]
    exact hφm
  have hψm : (show Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
      ψ.left.vcomp mX.left) ≅ mY.left := by
    let i1 := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) ψ.left hφm'.symm
    let i2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Y.X.toSchPseudofunctor) (G := Z.X.toSchPseudofunctor))
        (ψ.left.vcomp (φ.left.vcomp mY.left))
        ((ψ.left.vcomp φ.left).vcomp mY.left) :=
      @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Y.X.toSchPseudofunctor) (G := Z.X.toSchPseudofunctor)) _ _
        (strongTrans_vcomp_assoc ψ.left φ.left mY.left).symm
    let i3 := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) hψφ mY.left
    let i4 := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) mY.left
    exact i1 ≪≫ i2 ≪≫ i3 ≪≫ i4
  exact ⟨φ, ψ, by simpa [hφ_raw_eq] using hφEquiv, hψEquiv,
    ⟨hφψ⟩, ⟨hψφ⟩, ⟨hφm'⟩, ⟨hψm⟩⟩

/-- If every object satisfying `P` receives a fibre object of `Z` via a given morphism
`m : M → Z` up to an isomorphism in the fibre over its base, then the lift of the total functor
of `m` to the full subcategory of objects satisfying `P` is essentially surjective. -/
theorem exists_iso_fullSubcategory_lift_of_fibre {S : Scheme.{u}}
    {M Z : StackOver S} (m : StackOver.Hom M Z)
    (P : ObjectProperty Z.X.toSchPseudofunctor.CoGrothendieck)
    (hP : ∀ x, P ((Pseudofunctor.CoGrothendieck.map m.left).obj x))
    (h : ∀ y : P.FullSubcategory,
      ∃ w : M.X.toSchPseudofunctor.obj ⟨op y.obj.base⟩,
        Nonempty (((m.left.app ⟨op y.obj.base⟩).toFunctor.obj w) ≅ y.obj.fiber)) :
    (P.lift (Pseudofunctor.CoGrothendieck.map m.left) hP).EssSurj := by
  refine ⟨fun y => ?_⟩
  obtain ⟨w, ⟨e⟩⟩ := h y
  let m' : (Pseudofunctor.CoGrothendieck.map m.left).obj ⟨y.obj.base, w⟩ ⟶ y.obj :=
    { base := 𝟙 y.obj.base
      fiber := e.hom ≫ (Z.X.toSchPseudofunctor.mapId ⟨op y.obj.base⟩).inv.toNatTrans.app
        y.obj.fiber }
  haveI hBaseIso : IsIso m'.base := by
    change IsIso (𝟙 y.obj.base)
    exact IsIso.id y.obj.base
  haveI hFiberIdIso : IsIso
      ((Z.X.toSchPseudofunctor.mapId ⟨op y.obj.base⟩).inv.toNatTrans.app y.obj.fiber) := by
    change IsIso
      ((Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapId ⟨op y.obj.base⟩)).app
        y.obj.fiber).inv
    infer_instance
  haveI hFiberIso : IsIso m'.fiber := by
    dsimp [m']
    infer_instance
  haveI hIso : IsIso m' := coGrothendieck_hom_isIso_of_components m'
  exact ⟨⟨y.obj.base, w⟩, ⟨P.isoMk (asIso m')⟩⟩

end HodgeAtoms.Stack
