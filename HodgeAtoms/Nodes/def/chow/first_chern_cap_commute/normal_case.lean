module

public import HodgeAtoms.Nodes.def.chow.rational_section_divisor_dimension
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public import HodgeAtoms.Nodes.def.chow.first_chern_cap_commute.tame_symbol_vanishing

import HodgeAtoms.Nodes.def.chow.pushforward_div_norm.coheight_one
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import Mathlib.FieldTheory.Finite.Basic

/-!
# Commutativity of first Chern classes on divisors on a normal integral scheme

Let `X` be a normal integral scheme locally of finite type over a field `k` whose generic point has
dimension `n + 2`, let `L` and `N` be invertible `𝒪_X`-modules, and let `s`, `t` be nonzero
rational sections of `L` and `N`. We prove:

1. `pullbackUnitSection_transition_unit`: pulling back sections (`Scheme.Hom.pullbackSections`)
   along any scheme morphism `f : Z ⟶ X` sends transition units `u ∈ Γ(X, O)` to `f.app O u`.
2. `cyclesChernCap_div_eq_zero_of_isNormal`: for any nonzero rational function `f ∈ K(X)ˣ`,
   `c₁(N) ∩ div(f) = 0` in `CH_n(X)`.
3. `cyclesChernCap_rationalSectionDivisor_comm_of_isNormal`:
   `c₁(N) ∩ div_L(s) = c₁(L) ∩ div_N(t)` in `CH_n(X)`.

Both (2) and (3) follow from `tameSymbolSum_stalk_eq_zero` at codimension-two points `z ∈ X` by
constructing a single explicit `RatEquivFamily X n` indexed by the codimension-one support points
whose rational function at `y` combines the tame symbol residue with the local-to-chosen section
transition functions on `cycleComponent X y`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Order TopologicalSpace
  Topology Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms.Chow.FirstChernCapCommute

section PullbackTriv

/-- The section of `(pullback f).obj M` over `f ⁻¹ᵁ W` obtained by applying the unit of
`pullback f ⊣ pushforward f` to a section of `M` over `W`. -/
noncomputable def pullbackUnitSection {Z X : Scheme.{u}} (f : Z ⟶ X) (M : X.Modules)
    {W : X.Opens} (s : Γ(M, W)) : Γ((Scheme.Modules.pullback f).obj M, f ⁻¹ᵁ W) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app W s

/-- Pull back a rank-one trivialization of `M` over `W` along `f : Z ⟶ X` to a rank-one
trivialization of `(pullback f).obj M` over `f ⁻¹ᵁ W`. -/
noncomputable def pullbackTriv {Z X : Scheme.{u}} (f : Z ⟶ X) (M : X.Modules) {W : X.Opens}
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W) :
    _root_.SheafOfModules.free (R := Z.ringCatSheaf.over (f ⁻¹ᵁ W)) PUnit ≅
      ((Scheme.Modules.pullback f).obj M).over (f ⁻¹ᵁ W) :=
  let W' : Z.Opens := f ⁻¹ᵁ W
  (overEquiv W').fullyFaithfulFunctor.preimageIso
    (overEquivFunctorObjFreeIso W' PUnit ≪≫
      TauCeti.SheafOfModules.freePUnitIsoUnit W'.toScheme.ringCatSheaf ≪≫
      unitIsoRestrictPullback f le_rfl
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t) ≪≫
      ((overFunctorEquiv W').app ((Scheme.Modules.pullback f).obj M)).symm)

/-- **Transition unit compatibility for `Scheme.Hom.pullbackSections`:** if two sections `s₁`, `s₂` of `M`
satisfy `s₁|_O = u • s₂|_O` on an open `O`, then their pullback-unit images satisfy
`(f.pullbackSections M W₁ s₁)|_{f⁻¹ O} = (f.app O u) • (f.pullbackSections M W₂ s₂)|_{f⁻¹ O}`. -/
theorem pullbackUnitSection_transition_unit {Z X : Scheme.{u}} (f : Z ⟶ X) (M : X.Modules)
    {W₁ W₂ O : X.Opens} (i₁ : O ⟶ W₁) (i₂ : O ⟶ W₂) (s₁ : Γ(M, W₁)) (s₂ : Γ(M, W₂))
    (u : Γ(X, O)) (hu : M.presheaf.map i₁.op s₁ = u • M.presheaf.map i₂.op s₂) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE (f.preimage_mono i₁.le)).op
        (f.pullbackSections M W₁ s₁) =
      (f.app O u) •
        ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE (f.preimage_mono i₂.le)).op
          (f.pullbackSections M W₂ s₂) := by
  let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M
  have hnat₁ : ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE (f.preimage_mono i₁.le)).op
      (η.app W₁ s₁) = η.app O (M.presheaf.map i₁.op s₁) :=
    (η.mapPresheaf.naturality_apply i₁.op s₁).symm
  have hnat₂ : ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE (f.preimage_mono i₂.le)).op
      (η.app W₂ s₂) = η.app O (M.presheaf.map i₂.op s₂) :=
    (η.mapPresheaf.naturality_apply i₂.op s₂).symm
  rw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply]
  change ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE (f.preimage_mono i₁.le)).op
      (η.app W₁ s₁) =
    (f.app O u) •
      ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE (f.preimage_mono i₂.le)).op
        (η.app W₂ s₂)
  rw [hnat₁, hnat₂, hu]
  exact η.app_smul u (M.presheaf.map i₂.op s₂)

/-- The pullback-unit image of `trivializationGenerator M t` is a unit multiple of the basis section
of the pulled-back trivialization (`unitIsoRestrictPullback f le_rfl` of `t`), i.e., its coordinate
in that trivialization is a unit in `Γ(Z, f ⁻¹ᵁ W)`. -/
theorem isUnit_trivializationCoordinate_pullbackUnitSection {Z X : Scheme.{u}} (f : Z ⟶ X)
    (M : X.Modules) {W : X.Opens}
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W) :
    IsUnit (trivializationCoordinate ((Scheme.Modules.pullback f).obj M) (
        (overIsoFreeOfRestrictIsoFree _ _
          ((unitIsoRestrictPullback f le_rfl
              (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
            (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm)
      (𝟙 (f ⁻¹ᵁ W)) (f.pullbackSections M W (trivializationGenerator M t))) := by
  let M' := (Scheme.Modules.pullback f).obj M
  let W' : Z.Opens := f ⁻¹ᵁ W
  let h : W'.toScheme ⟶ W.toScheme := f.resLE W W' le_rfl
  let eW₀ := TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t
  let eW : (𝟙_ W.toScheme.Modules) ≅ M.restrict W.ι :=
    { hom := eW₀.hom, inv := eW₀.inv, hom_inv_id := eW₀.hom_inv_id, inv_hom_id := eW₀.inv_hom_id }
  let eW' : (𝟙_ W'.toScheme.Modules) ≅ M'.restrict W'.ι :=
    (pullbackObjUnitIso h).symm ≪≫ (pullback h).mapIso eW ≪≫
      ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).app M).symm
  have htop_W : W.ι ⁻¹ᵁ W = ⊤ := by ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
  have htop_W' : W'.ι ⁻¹ᵁ W' = ⊤ := by ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
  have hpre_eq : (W'.ι ≫ f) ⁻¹ᵁ W = ⊤ := by ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
  -- Compare `(restrictAdjunction W.ι).unit.app M` and `(restrictAdjunction W'.ι).unit.app M'`
  -- through the canonical pullback-restriction coherence isomorphisms.
  let ιW_iso : (M.restrict W.ι) ≅ (pullback W.ι).obj M := (restrictFunctorIsoPullback W.ι).app M
  let comp_iso : (pullback h).obj ((pullback W.ι).obj M) ≅ (pullback (h ≫ W.ι)).obj M :=
    (pullbackComp h W.ι).app M
  let congr_iso : (pullback (h ≫ W.ι)).obj M ≅ (pullback (W'.ι ≫ f)).obj M :=
    (pullbackCongr (f.resLE_comp_ι le_rfl)).app M
  let Φ : (pullback h).obj (M.restrict W.ι) ≅ (pullback (W'.ι ≫ f)).obj M :=
    (pullback h).mapIso ιW_iso ≪≫ comp_iso ≪≫ congr_iso
  have hRP : (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).hom.app M ≫ Φ.hom =
      (restrictFunctorIsoPullback W'.ι).hom.app M' ≫ (pullbackComp W'.ι f).hom.app M := by
    dsimp only [Φ]
    rw [restrictPullbackIso_hom_app]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    have h1 : (restrictFunctorIsoPullback W.ι).inv.app M ≫ ιW_iso.hom = 𝟙 _ :=
      ((restrictFunctorIsoPullback W.ι).app M).inv_hom_id
    have h2 : (pullbackComp h W.ι).inv.app M ≫ comp_iso.hom = 𝟙 _ :=
      ((pullbackComp h W.ι).app M).inv_hom_id
    have hc : (pullbackCongr (f.resLE_comp_ι (U := W) (V := W') le_rfl).symm).hom.app M ≫
        congr_iso.hom = 𝟙 ((pullback (W'.ι ≫ f)).obj M) := by
      dsimp only [congr_iso]
      have haux : ∀ {a b : W'.toScheme ⟶ X} (hab : a = b),
          (pullbackCongr hab.symm).hom.app M ≫ ((pullbackCongr hab).app M).hom =
          𝟙 ((pullback b).obj M) := by
        rintro a _ rfl
        change (pullbackCongr (rfl : a = a)).hom.app M ≫
          (pullbackCongr (rfl : a = a)).hom.app M = _
        simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
      exact haux (f.resLE_comp_ι (U := W) (V := W') le_rfl)
    rw [← (pullback h).map_comp_assoc, h1, CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% h2, hc, Category.comp_id]
  have hu_left := unit_comp_pushforward_map_pullbackComp_inv_app h W.ι M
  have hu_right := unit_comp_pushforward_map_pullbackComp_inv_app W'.ι f M
  have hιW_unit : (restrictAdjunction W.ι).unit.app M ≫
      (pushforward W.ι).map ιW_iso.hom =
      (pullbackPushforwardAdjunction W.ι).unit.app M :=
    Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction W.ι)
      (pullbackPushforwardAdjunction W.ι) M
  have hιW'_unit : (restrictAdjunction W'.ι).unit.app M' ≫
      (pushforward W'.ι).map ((restrictFunctorIsoPullback W'.ι).hom.app M') =
      (pullbackPushforwardAdjunction W'.ι).unit.app M' :=
    Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction W'.ι)
      (pullbackPushforwardAdjunction W'.ι) M'
  have hu_congr : (pullbackPushforwardAdjunction (h ≫ W.ι)).unit.app M ≫
        (pushforward (h ≫ W.ι)).map congr_iso.hom ≫
          (pushforwardCongr (f.resLE_comp_ι le_rfl)).hom.app _ =
      (pullbackPushforwardAdjunction (W'.ι ≫ f)).unit.app M := by
    have haux : ∀ {a b : W'.toScheme ⟶ X} (hab : a = b),
        (pullbackPushforwardAdjunction a).unit.app M ≫
          (pushforward a).map ((pullbackCongr hab).hom.app M) ≫
            (pushforwardCongr hab).hom.app _ =
        (pullbackPushforwardAdjunction b).unit.app M := by
      rintro a _ rfl
      simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
        CategoryTheory.Functor.map_id]
      refine Scheme.Modules.hom_ext _ _ fun U => ?_
      ext x
      simp only [Scheme.Modules.Hom.comp_app, pushforwardCongr_hom_app_app, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id, ConcreteCategory.comp_apply]
      rfl
    exact haux (f.resLE_comp_ι le_rfl)
  let resUnit (s : Γ(M, W)) : Γ(M.restrict W.ι, W.ι ⁻¹ᵁ W) :=
    (((restrictAdjunction W.ι).unit.app M).app W) s
  let resUnit' (s : Γ(M', W')) : Γ(M'.restrict W'.ι, W'.ι ⁻¹ᵁ W') :=
    (((restrictAdjunction W'.ι).unit.app M').app W') s
  have hgen_unit : ∀ (s : Γ(M, W)),
      (((pushforward h).map Φ.hom).app ⊤)
        ((((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι)).app ⊤)
          ((M.restrict W.ι).presheaf.map (eqToHom htop_W.symm).op (resUnit s))) =
      (((pushforward h).map
          ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
            (pullbackComp W'.ι f).hom.app M)).app ⊤)
        ((M'.restrict W'.ι).presheaf.map (eqToHom htop_W'.symm).op
          (resUnit' (f.pullbackSections M W s))) := by
    intro s
    have hL : (restrictAdjunction W.ι).unit.app M ≫
          (pushforward W.ι).map
            ((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι) ≫
              (pushforward h).map Φ.hom) ≫
            (pushforwardComp h W.ι).hom.app _ ≫
            (pushforwardCongr (f.resLE_comp_ι le_rfl)).hom.app _ =
        (pullbackPushforwardAdjunction (W'.ι ≫ f)).unit.app M := by
      have hnat := (pullbackPushforwardAdjunction h).unit.naturality ιW_iso.hom
      dsimp only [Functor.id_map, Functor.comp_map] at hnat
      calc _ = ((restrictAdjunction W.ι).unit.app M ≫ (pushforward W.ι).map ιW_iso.hom) ≫
            (pushforward W.ι).map
              ((pullbackPushforwardAdjunction h).unit.app ((pullback W.ι).obj M) ≫
                (pushforward h).map (comp_iso.hom ≫ congr_iso.hom)) ≫
            (pushforwardComp h W.ι).hom.app _ ≫
            (pushforwardCongr (f.resLE_comp_ι le_rfl)).hom.app _ := by
              simp only [Functor.map_comp, Category.assoc, Φ, Iso.trans_hom, Functor.mapIso_hom]
              rw [← (pushforward W.ι).map_comp_assoc, ← (pushforward W.ι).map_comp_assoc, ← hnat]
              simp only [Functor.map_comp, Category.assoc]
        _ = ((pullbackPushforwardAdjunction W.ι).unit.app M ≫
              (pushforward W.ι).map ((pullbackPushforwardAdjunction h).unit.app ((pullback W.ι).obj M)) ≫
              (pushforwardComp h W.ι).hom.app _) ≫
            (pushforward (h ≫ W.ι)).map (comp_iso.hom ≫ congr_iso.hom) ≫
            (pushforwardCongr (f.resLE_comp_ι le_rfl)).hom.app _ := by
              rw [hιW_unit]
              simp only [Functor.map_comp, Category.assoc]
              rw [← (pushforwardComp h W.ι).hom.naturality_assoc]
              rfl
        _ = (pullbackPushforwardAdjunction (h ≫ W.ι)).unit.app M ≫
            (pushforward (h ≫ W.ι)).map congr_iso.hom ≫
            (pushforwardCongr (f.resLE_comp_ι le_rfl)).hom.app _ := by
              rw [← hu_left]
              simp only [Category.assoc, ← Functor.map_comp_assoc]
              have hci : (pullbackComp h W.ι).inv.app M ≫ comp_iso.hom = 𝟙 _ :=
                ((pullbackComp h W.ι).app M).inv_hom_id
              rw [reassoc_of% hci]
        _ = (pullbackPushforwardAdjunction (W'.ι ≫ f)).unit.app M := hu_congr
    have hR : (pullbackPushforwardAdjunction f).unit.app M ≫
          (pushforward f).map
            ((restrictAdjunction W'.ι).unit.app M' ≫
              (pushforward W'.ι).map
                ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
                  (pullbackComp W'.ι f).hom.app M)) ≫
            (pushforwardComp W'.ι f).hom.app _ =
        (pullbackPushforwardAdjunction (W'.ι ≫ f)).unit.app M := by
      calc _ = ((pullbackPushforwardAdjunction f).unit.app M ≫
            (pushforward f).map
              ((restrictAdjunction W'.ι).unit.app M' ≫
                (pushforward W'.ι).map ((restrictFunctorIsoPullback W'.ι).hom.app M')) ≫
            (pushforwardComp W'.ι f).hom.app _) ≫
            (pushforward (W'.ι ≫ f)).map ((pullbackComp W'.ι f).hom.app M) := by
              simp only [Functor.map_comp, Category.assoc]
              rw [← (pushforwardComp W'.ι f).hom.naturality]
              rfl
        _ = ((pullbackPushforwardAdjunction f).unit.app M ≫
              (pushforward f).map ((pullbackPushforwardAdjunction W'.ι).unit.app M') ≫
              (pushforwardComp W'.ι f).hom.app _) ≫
            (pushforward (W'.ι ≫ f)).map ((pullbackComp W'.ι f).hom.app M) := by
              rw [hιW'_unit]
        _ = (pullbackPushforwardAdjunction (W'.ι ≫ f)).unit.app M := by
              rw [← hu_right, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
                CategoryTheory.Functor.map_id]
              exact Category.comp_id _
    have heq_app := congrArg (fun φ => φ.app W s) (hL.trans hR.symm)
    have hcancel_W : ∀ x : Γ(M.restrict W.ι, W.ι ⁻¹ᵁ W),
        (M.restrict W.ι).presheaf.map (eqToHom htop_W).op
          ((M.restrict W.ι).presheaf.map (eqToHom htop_W.symm).op x) = x := fun x => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans,
        eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    have hcancel_W' : ∀ x : Γ(M'.restrict W'.ι, W'.ι ⁻¹ᵁ W'),
        (M'.restrict W'.ι).presheaf.map (eqToHom htop_W').op
          ((M'.restrict W'.ι).presheaf.map (eqToHom htop_W'.symm).op x) = x := fun x => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans,
        eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
    have hL_eval : (((restrictAdjunction W.ι).unit.app M ≫
          (pushforward W.ι).map
            ((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι) ≫
              (pushforward h).map Φ.hom) ≫
            (pushforwardComp h W.ι).hom.app _ ≫
            (pushforwardCongr (f.resLE_comp_ι le_rfl)).hom.app _).app W) s =
        ((pullback (W'.ι ≫ f)).obj M).presheaf.map (eqToHom hpre_eq).op
          ((((pushforward h).map Φ.hom).app ⊤)
            ((((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι)).app ⊤)
              ((M.restrict W.ι).presheaf.map (eqToHom htop_W.symm).op (resUnit s)))) := by
      simp only [Scheme.Modules.Hom.comp_app, pushforwardComp_hom_app_app,
        pushforwardCongr_hom_app_app, ConcreteCategory.comp_apply]
      have hnat1 := ((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι) ≫
          (pushforward h).map Φ.hom).mapPresheaf.naturality_apply (eqToHom htop_W).op
          ((M.restrict W.ι).presheaf.map (eqToHom htop_W.symm).op (resUnit s))
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.mapPresheaf_app, Functor.id_obj] at hnat1
      rw [hcancel_W] at hnat1
      have hpre1 : (W'.ι ≫ f) ⁻¹ᵁ W = h ⁻¹ᵁ (W.ι ⁻¹ᵁ W) := by
        rw [← f.resLE_comp_ι le_rfl]; rfl
      have hpre2 : h ⁻¹ᵁ (W.ι ⁻¹ᵁ W) = ⊤ := by rw [htop_W]; rfl
      change ((pullback (W'.ι ≫ f)).obj M).presheaf.map (eqToHom hpre1).op
          ((((pushforward h).map Φ.hom).app (W.ι ⁻¹ᵁ W))
            ((((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι)).app (W.ι ⁻¹ᵁ W))
              (resUnit s))) = _
      rw [hnat1]
      have hcomp_map : ∀ x, ((pullback (W'.ι ≫ f)).obj M).presheaf.map (eqToHom hpre1).op
          (((pullback (W'.ι ≫ f)).obj M).presheaf.map (eqToHom hpre2).op x) =
          ((pullback (W'.ι ≫ f)).obj M).presheaf.map (eqToHom hpre_eq).op x := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans]
      exact hcomp_map _
    have hR_eval : (((pullbackPushforwardAdjunction f).unit.app M ≫
          (pushforward f).map
            ((restrictAdjunction W'.ι).unit.app M' ≫
              (pushforward W'.ι).map
                ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
                  (pullbackComp W'.ι f).hom.app M)) ≫
            (pushforwardComp W'.ι f).hom.app _).app W) s =
        ((pullback (W'.ι ≫ f)).obj M).presheaf.map (eqToHom hpre_eq).op
          ((((pushforward h).map
              ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
                (pullbackComp W'.ι f).hom.app M)).app ⊤)
            ((M'.restrict W'.ι).presheaf.map (eqToHom htop_W'.symm).op
              (resUnit' (f.pullbackSections M W s)))) := by
      simp only [Scheme.Modules.Hom.comp_app, pushforwardComp_hom_app_app,
        ConcreteCategory.comp_apply]
      have hnat2 := ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
          (pullbackComp W'.ι f).hom.app M).mapPresheaf.naturality_apply (eqToHom htop_W').op
          ((M'.restrict W'.ι).presheaf.map (eqToHom htop_W'.symm).op
            (resUnit' (f.pullbackSections M W s)))
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.mapPresheaf_app] at hnat2
      rw [hcancel_W'] at hnat2
      simp only [Scheme.Hom.pullbackSections_apply] at hnat2 ⊢
      exact hnat2
    rw [hL_eval, hR_eval] at heq_app
    exact (ConcreteCategory.bijective_of_isIso
      (((pullback (W'.ι ≫ f)).obj M).presheaf.map (eqToHom hpre_eq).op)).injective heq_app
  have hresUnit_smul : ∀ (a : Γ(X, W)) (s : Γ(M, W)),
      resUnit (a • s) = (W.ι.app W a) • resUnit s := fun a s =>
    ((restrictAdjunction W.ι).unit.app M).app_smul a s
  have hresUnit'_smul : ∀ (a : Γ(Z, W')) (s : Γ(M', W')),
      resUnit' (a • s) = (W'.ι.app W' a) • resUnit' s := fun a s =>
    ((restrictAdjunction W'.ι).unit.app M').app_smul a s
  let oneW : Γ(𝟙_ W.toScheme.Modules, ⊤) := (1 : Γ(W, ⊤))
  let oneW' : Γ(𝟙_ W'.toScheme.Modules, ⊤) := (1 : Γ(W', ⊤))
  -- Step 1: On `W`, the image `s_W_top` of `trivializationGenerator M t` is `u₀ • eW.hom.app ⊤ oneW`
  -- for a unit `u₀ ∈ Γ(W, ⊤)ˣ`.
  let s_W_top : Γ(M.restrict W.ι, ⊤) :=
    (M.restrict W.ι).presheaf.map (eqToHom htop_W.symm).op
      (resUnit (trivializationGenerator M t))
  let u₀ : Γ(W, ⊤) := eW.inv.app ⊤ s_W_top
  have hu₀_unit : IsUnit u₀ := by
    have : IsIso (((restrictAdjunction W.ι).unit.app M).app W) :=
      isIso_restrictAdjunction_unit_app_app W.ι M W.opensRange_ι.ge
    obtain ⟨s₁, hs₁⟩ := (ConcreteCategory.bijective_of_isIso
      (((restrictAdjunction W.ι).unit.app M).app W)).2
        ((M.restrict W.ι).presheaf.map (eqToHom htop_W).op (eW.hom.app ⊤ oneW))
    obtain ⟨a, ha, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M t (𝟙 W) s₁
    rw [op_id, M.presheaf.map_id, ConcreteCategory.id_apply] at ha
    have h1 : (W.toScheme.presheaf.map (eqToHom htop_W.symm).op (W.ι.app W a)) * u₀ = (1 : Γ(W, ⊤)) := by
      have hs₁' : resUnit s₁ =
          (M.restrict W.ι).presheaf.map (eqToHom htop_W).op (eW.hom.app ⊤ oneW) := hs₁
      have hcancel_top : ∀ x : Γ(M.restrict W.ι, ⊤),
          (M.restrict W.ι).presheaf.map (eqToHom htop_W.symm).op
            ((M.restrict W.ι).presheaf.map (eqToHom htop_W).op x) = x := fun x => by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, eqToHom_trans,
          eqToHom_refl, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
      have h2 := congrArg (fun x => eW.inv.app ⊤ ((M.restrict W.ι).presheaf.map (eqToHom htop_W.symm).op x)) hs₁'
      rw [ha, hresUnit_smul, (M.restrict W.ι).map_smul, eW.inv.app_smul, hcancel_top] at h2
      have h3 : eW.inv.app ⊤ (eW.hom.app ⊤ oneW) = oneW := by
        have hid := congrArg (fun φ => φ.app ⊤ oneW) eW.hom_inv_id
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hid
        exact hid
      rw [h3] at h2
      exact h2
    exact ⟨Units.mkOfMulEqOne u₀ _ ((mul_comm u₀ _).trans h1), rfl⟩
  have hsW_eq : s_W_top = u₀ • eW.hom.app ⊤ oneW := by
    have h1 : eW.hom.app ⊤ (u₀ : Γ(𝟙_ W.toScheme.Modules, ⊤)) = s_W_top := by
      have hid := congrArg (fun φ => φ.app ⊤ s_W_top) eW.inv_hom_id
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hid
      exact hid
    have hu1 : (u₀ : Γ(𝟙_ W.toScheme.Modules, ⊤)) = u₀ • oneW := by
      change u₀ = u₀ * 1; rw [mul_one]
    calc s_W_top = eW.hom.app ⊤ (u₀ : Γ(𝟙_ W.toScheme.Modules, ⊤)) := h1.symm
      _ = eW.hom.app ⊤ (u₀ • oneW) := congrArg (eW.hom.app ⊤) hu1
      _ = u₀ • eW.hom.app ⊤ oneW := eW.hom.app_smul u₀ oneW
  -- Step 2: Push `s_W_top = u₀ • eW.hom.app ⊤ oneW` along `h` to `W'`.
  let s_W'_top : Γ(M'.restrict W'.ι, ⊤) :=
    (M'.restrict W'.ι).presheaf.map (eqToHom htop_W'.symm).op
      (resUnit' (f.pullbackSections M W (trivializationGenerator M t)))
  let u₀' : Γ(W', ⊤) := h.app ⊤ u₀
  have hsW'_eq : s_W'_top = u₀' • eW'.hom.app ⊤ oneW' := by
    have hRHS_mor : (pullbackObjUnitIso h).hom ≫ eW'.hom ≫
          ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).hom.app M) =
        (pullback h).map eW.hom := by
      dsimp only [eW']
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
        Iso.hom_inv_id_assoc]
      have hri : ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).app M).inv ≫
          (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).hom.app M = 𝟙 _ :=
        ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).app M).inv_hom_id
      rw [hri]
      exact Category.comp_id _
    let uMap : (𝟙_ W.toScheme.Modules) ⟶ (pushforward h).obj (𝟙_ W'.toScheme.Modules) :=
      _root_.SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom
    have htr : eW.hom ≫ (pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι) =
        uMap ≫ (pushforward h).map (eW'.hom ≫ ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).hom.app M)) := by
      calc eW.hom ≫ (pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι)
          = (pullbackPushforwardAdjunction h).homEquiv _ _ ((pullback h).map eW.hom) := by
              rw [Adjunction.homEquiv_unit]
              exact (pullbackPushforwardAdjunction h).unit.naturality eW.hom
        _ = (pullbackPushforwardAdjunction h).homEquiv _ _
              ((pullbackObjUnitIso h).hom ≫ eW'.hom ≫
                ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).hom.app M)) := by
              rw [← hRHS_mor]; rfl
        _ = _ := by
              rw [Adjunction.homEquiv_naturality_right,
                pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
    let oneW'_pf : Γ((pushforward h).obj (𝟙_ W'.toScheme.Modules), ⊤) := oneW'
    have htr_app : (((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι)).app ⊤)
          (eW.hom.app ⊤ oneW) =
        (((pushforward h).map (eW'.hom ≫ ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).hom.app M))).app ⊤)
          oneW'_pf := by
      have h1 := congrArg (fun φ => φ.app ⊤ oneW) htr
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
      have hu_one : uMap.app ⊤ oneW = oneW'_pf := by
        change (h.app ⊤) (1 : Γ(W, ⊤)) = (1 : Γ(W', ⊤))
        exact map_one _
      rwa [hu_one] at h1
    have hkey := hgen_unit (trivializationGenerator M t)
    change (((pushforward h).map Φ.hom).app ⊤)
        ((((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι)).app ⊤) s_W_top) =
      (((pushforward h).map
          ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
            (pullbackComp W'.ι f).hom.app M)).app ⊤) s_W'_top at hkey
    rw [hsW_eq, ((pullbackPushforwardAdjunction h).unit.app (M.restrict W.ι)).app_smul,
      htr_app, ((pushforward h).map Φ.hom).app_smul] at hkey
    have hLHS_simpl : (((pushforward h).map Φ.hom).app ⊤)
          ((((pushforward h).map (eW'.hom ≫ ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).hom.app M))).app ⊤)
            oneW'_pf) =
        (((pushforward h).map
            ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
              (pullbackComp W'.ι f).hom.app M)).app ⊤)
          (eW'.hom.app ⊤ oneW') := by
      have hcomp : (pushforward h).map (eW'.hom ≫ ((AlgebraicGeometry.Scheme.Modules.restrictPullbackIso f W W' le_rfl).hom.app M)) ≫
            (pushforward h).map Φ.hom =
          (pushforward h).map eW'.hom ≫
            (pushforward h).map
              ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫ (pullbackComp W'.ι f).hom.app M) := by
        rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc, hRP]
      have h1 := congrArg (fun φ => φ.app ⊤ oneW'_pf) hcomp
      rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h1
      exact h1
    rw [hLHS_simpl] at hkey
    have hsmul_r : u₀ • (((pushforward h).map
            ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
              (pullbackComp W'.ι f).hom.app M)).app ⊤)
          (eW'.hom.app ⊤ oneW') =
        (((pushforward h).map
            ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
              (pullbackComp W'.ι f).hom.app M)).app ⊤)
          (u₀' • eW'.hom.app ⊤ oneW') :=
      ((((pushforward h).map
        ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
          (pullbackComp W'.ι f).hom.app M)).app_smul) u₀ (eW'.hom.app ⊤ oneW')).symm
    rw [hsmul_r] at hkey
    exact (ConcreteCategory.bijective_of_isIso
      (((pushforward h).map
        ((restrictFunctorIsoPullback W'.ι).hom.app M' ≫
          (pullbackComp W'.ι f).hom.app M)).app ⊤)).injective hkey.symm
  -- Step 3: Write `s'` as `r` times the generator of the pulled-back trivialization of `t` and
  -- deduce `IsUnit r`!
  let r : Γ(Z, W') := trivializationCoordinate M' ((overIsoFreeOfRestrictIsoFree _ _
    ((unitIsoRestrictPullback f le_rfl
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
      (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) (𝟙 W')
    (f.pullbackSections M W (trivializationGenerator M t))
  have hr_eq : f.pullbackSections M W (trivializationGenerator M t) =
      r • trivializationGenerator M' ((overIsoFreeOfRestrictIsoFree _ _
        ((unitIsoRestrictPullback f le_rfl
            (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) := by
    have h1 := eq_trivializationCoordinate_smul_map_trivializationGenerator M' (
        (overIsoFreeOfRestrictIsoFree _ _
          ((unitIsoRestrictPullback f le_rfl
              (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
            (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm)
      (𝟙 W') (f.pullbackSections M W (trivializationGenerator M t))
    rwa [op_id, M'.presheaf.map_id, ConcreteCategory.id_apply] at h1
  let v' : Γ(W', ⊤) := eW'.inv.app ⊤ ((M'.restrict W'.ι).presheaf.map (eqToHom htop_W'.symm).op
    (resUnit' (trivializationGenerator M' ((overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback f le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm))))
  have hr_prod : (W'.toScheme.presheaf.map (eqToHom htop_W'.symm).op (W'.ι.app W' r)) * v' = u₀' := by
    have h1 := congrArg (eW'.inv.app ⊤) hsW'_eq
    have h2 : eW'.inv.app ⊤ (u₀' • eW'.hom.app ⊤ oneW') = (u₀' : Γ(𝟙_ W'.toScheme.Modules, ⊤)) := by
      rw [eW'.inv.app_smul]
      have hid := congrArg (fun φ => φ.app ⊤ oneW') eW'.hom_inv_id
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hid
      rw [hid]
      change u₀' * 1 = u₀'
      rw [mul_one]
    rw [h2] at h1
    dsimp only [s_W'_top] at h1
    rw [hr_eq, hresUnit'_smul, (M'.restrict W'.ι).map_smul, eW'.inv.app_smul] at h1
    exact h1
  have hu₀'_unit : IsUnit u₀' := hu₀_unit.map (h.app ⊤).hom
  have hmap_unit : IsUnit (W'.toScheme.presheaf.map (eqToHom htop_W'.symm).op (W'.ι.app W' r)) :=
    isUnit_of_mul_isUnit_left (hr_prod.symm ▸ hu₀'_unit)
  -- `W'.ι.app W' ≫ W'.toScheme.presheaf.map (eqToHom htop_W'.symm).op` is a ring isomorphism `Γ(Z, W') ≅ Γ(W', ⊤)`.
  have h_im_top : W'.ι ''ᵁ (⊤ : W'.toScheme.Opens) = W' := by
    ext x; exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  have hiso_ring : IsIso (W'.ι.app W' ≫ W'.toScheme.presheaf.map (eqToHom htop_W'.symm).op) := by
    have heq : W'.ι.app W' ≫ W'.toScheme.presheaf.map (eqToHom htop_W'.symm).op =
        Z.presheaf.map (eqToHom h_im_top).op ≫ (W'.ι.appIso ⊤).hom := by
      rw [Scheme.Hom.appIso_hom, Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE,
        Scheme.Hom.appLE_map, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
    rw [heq]; infer_instance
  let eRing := (asIso (W'.ι.app W' ≫ W'.toScheme.presheaf.map (eqToHom htop_W'.symm).op)).commRingCatIsoToRingEquiv
  have hinv : eRing.symm (eRing r) = r := eRing.symm_apply_apply r
  change IsUnit r
  rw [← hinv]
  exact hmap_unit.map eRing.symm.toRingHom

/-- Given a rational trivialization `e_ch` of `(pullback f).obj M` on a dense open `U` of an
integral scheme `Z`, and a local trivialization `t` of `M` on `W` with `Nonempty (f ⁻¹ᵁ W)`, the
rational function of `f.pullbackSections M W (trivializationGenerator M t)` is a unit in `K(Z)`. -/
theorem isUnit_rationalFunction_pullbackUnitSection {Z X : Scheme.{u}} [AlgebraicGeometry.IsIntegral Z]
    (f : Z ⟶ X) (M : X.Modules) {U : Z.Opens}
    (e_ch : _root_.SheafOfModules.free (R := Z.ringCatSheaf.over U) PUnit ≅
      ((Scheme.Modules.pullback f).obj M).over U)
    (hU : Dense (U : Set Z)) {W : X.Opens} [Nonempty (f ⁻¹ᵁ W : Z.Opens)]
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W) :
    IsUnit (rationalFunction ((Scheme.Modules.pullback f).obj M) e_ch hU (f ⁻¹ᵁ W)
      (f.pullbackSections M W (trivializationGenerator M t))) := by
  let M' := (Scheme.Modules.pullback f).obj M
  let r := trivializationCoordinate M' ((overIsoFreeOfRestrictIsoFree _ _
    ((unitIsoRestrictPullback f le_rfl
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
      (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) (𝟙 (f ⁻¹ᵁ W))
    (f.pullbackSections M W (trivializationGenerator M t))
  have hr : f.pullbackSections M W (trivializationGenerator M t) =
      r • trivializationGenerator M' ((overIsoFreeOfRestrictIsoFree _ _
        ((unitIsoRestrictPullback f le_rfl
            (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) := by
    have h1 := eq_trivializationCoordinate_smul_map_trivializationGenerator M' (
        (overIsoFreeOfRestrictIsoFree _ _
          ((unitIsoRestrictPullback f le_rfl
              (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
            (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm)
      (𝟙 (f ⁻¹ᵁ W)) (f.pullbackSections M W (trivializationGenerator M t))
    rwa [op_id, M'.presheaf.map_id, ConcreteCategory.id_apply] at h1
  rw [hr, rationalFunction_smul]
  exact ((isUnit_trivializationCoordinate_pullbackUnitSection f M t).map
    (Z.germToFunctionField (f ⁻¹ᵁ W)).hom).mul
    (isUnit_rationalFunction_trivializationGenerator M' e_ch hU ((overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback f le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm))

/-- The unit in `K(Z)ˣ` representing `f.pullbackSections M W (trivializationGenerator M t)` in
the rational trivialization `e_ch` of `(pullback f).obj M`. -/
noncomputable def pullbackUnitSectionRationalUnit {Z X : Scheme.{u}} [AlgebraicGeometry.IsIntegral Z]
    (f : Z ⟶ X) (M : X.Modules) {U : Z.Opens}
    (e_ch : _root_.SheafOfModules.free (R := Z.ringCatSheaf.over U) PUnit ≅
      ((Scheme.Modules.pullback f).obj M).over U)
    (hU : Dense (U : Set Z)) {W : X.Opens} [Nonempty (f ⁻¹ᵁ W : Z.Opens)]
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W) :
    Z.functionFieldˣ :=
  (isUnit_rationalFunction_pullbackUnitSection f M e_ch hU t).unit

/-- The underlying rational function of `pullbackUnitSectionRationalUnit`. -/
theorem coe_pullbackUnitSectionRationalUnit {Z X : Scheme.{u}} [AlgebraicGeometry.IsIntegral Z]
    (f : Z ⟶ X) (M : X.Modules) {U : Z.Opens}
    (e_ch : _root_.SheafOfModules.free (R := Z.ringCatSheaf.over U) PUnit ≅
      ((Scheme.Modules.pullback f).obj M).over U)
    (hU : Dense (U : Set Z)) {W : X.Opens} [Nonempty (f ⁻¹ᵁ W : Z.Opens)]
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W) :
    (pullbackUnitSectionRationalUnit f M e_ch hU t : Z.functionField) =
      rationalFunction ((Scheme.Modules.pullback f).obj M) e_ch hU (f ⁻¹ᵁ W)
        (f.pullbackSections M W (trivializationGenerator M t)) := by
  unfold pullbackUnitSectionRationalUnit
  rfl

/-- `pullbackUnitSectionRationalUnit` and `trivializationGeneratorRationalUnit` for the pulled-back
trivialization (`unitIsoRestrictPullback`) differ by the germ of a regular unit on `f ⁻¹ᵁ W`,
so they have the same order of vanishing at every point of `f ⁻¹ᵁ W`. -/
theorem ord_inv_pullbackUnitSectionRationalUnit_eq {Z X : Scheme.{u}} [AlgebraicGeometry.IsIntegral Z]
    [IsLocallyNoetherian Z] (f : Z ⟶ X) (M : X.Modules) {U : Z.Opens}
    (e_ch : _root_.SheafOfModules.free (R := Z.ringCatSheaf.over U) PUnit ≅
      ((Scheme.Modules.pullback f).obj M).over U)
    (hU : Dense (U : Set Z)) {W : X.Opens} [Nonempty (f ⁻¹ᵁ W : Z.Opens)]
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W)
    {w : Z} (hw : w ∈ f ⁻¹ᵁ W) :
    Z.ord ((pullbackUnitSectionRationalUnit f M e_ch hU t)⁻¹ : Z.functionFieldˣ) w =
      Z.ord ((trivializationGeneratorRationalUnit ((Scheme.Modules.pullback f).obj M)
        e_ch hU ((overIsoFreeOfRestrictIsoFree _ _
          ((unitIsoRestrictPullback f le_rfl
              (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
            (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm))⁻¹ : Z.functionFieldˣ) w := by
  let M' := (Scheme.Modules.pullback f).obj M
  let r := trivializationCoordinate M' ((overIsoFreeOfRestrictIsoFree _ _
    ((unitIsoRestrictPullback f le_rfl
        (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
      (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) (𝟙 (f ⁻¹ᵁ W))
    (f.pullbackSections M W (trivializationGenerator M t))
  have hr_unit : IsUnit r := isUnit_trivializationCoordinate_pullbackUnitSection f M t
  have hr : f.pullbackSections M W (trivializationGenerator M t) =
      r • trivializationGenerator M' ((overIsoFreeOfRestrictIsoFree _ _
        ((unitIsoRestrictPullback f le_rfl
            (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
          (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) := by
    have h1 := eq_trivializationCoordinate_smul_map_trivializationGenerator M' (
        (overIsoFreeOfRestrictIsoFree _ _
          ((unitIsoRestrictPullback f le_rfl
              (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
            (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm)
      (𝟙 (f ⁻¹ᵁ W)) (f.pullbackSections M W (trivializationGenerator M t))
    rwa [op_id, M'.presheaf.map_id, ConcreteCategory.id_apply] at h1
  have hval : (pullbackUnitSectionRationalUnit f M e_ch hU t : Z.functionField) =
      Z.germToFunctionField (f ⁻¹ᵁ W) r *
        (trivializationGeneratorRationalUnit M' e_ch hU ((overIsoFreeOfRestrictIsoFree _ _
          ((unitIsoRestrictPullback f le_rfl
              (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict t)).symm ≪≫
            (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) : Z.functionField) := by
    rw [coe_pullbackUnitSectionRationalUnit, hr, rationalFunction_smul,
      coe_trivializationGeneratorRationalUnit]
  have hgerm0 : Z.germToFunctionField (f ⁻¹ᵁ W) r ≠ 0 :=
    (hr_unit.map (Z.germToFunctionField (f ⁻¹ᵁ W)).hom).ne_zero
  rw [Units.val_inv_eq_inv_val, Scheme.ord_inv, Units.val_inv_eq_inv_val, Scheme.ord_inv,
    hval, Scheme.ord_mul hgerm0 (Units.ne_zero _), Scheme.ord_of_isUnit hr_unit hw, zero_add]

end PullbackTriv

section TameResidueScaling

/-- Scaling the first argument of `tameResidue` by the germ of a regular unit `u ∈ Γ(X, O)ˣ`
(with `y ∈ O`) multiplies `tameResidue X y hy f g` by `(u|_{W_y}) ^ (- ord_y g)`. -/
private lemma tameResidue_mul_germ_left {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    [IsNormalScheme X] {O : X.Opens} [Nonempty O] {y : X} (hy : Order.coheight y = 1)
    (hyO : y ∈ O) (u : Γ(X, O)ˣ) (f g : X.functionFieldˣ) :
    haveI : Nonempty ((cycleComponentι X y) ⁻¹ᵁ O : (cycleComponent X y).Opens) :=
      ⟨⟨genericPoint (cycleComponent X y), by
        have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
        change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ O
        rwa [hgen]⟩⟩
    tameResidue X y hy (Units.map (X.germToFunctionField O).hom u * f) g =
      (Units.map ((cycleComponent X y).germToFunctionField ((cycleComponentι X y) ⁻¹ᵁ O)).hom.toMonoidHom
        (Units.map ((cycleComponentι X y).app O).hom.toMonoidHom u)) ^
          (- X.ord (g : X.functionField) y) *
        tameResidue X y hy f g := by
  have : IsDiscreteValuationRing (X.presheaf.stalk y) :=
    IsNormalScheme.isDiscreteValuationRing_stalk y hy
  have : Nonempty ((cycleComponentι X y) ⁻¹ᵁ O : (cycleComponent X y).Opens) :=
    ⟨⟨genericPoint (cycleComponent X y), by
      have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
      change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ O
      rwa [hgen]⟩⟩
  let uSt : (X.presheaf.stalk y)ˣ := Units.map (X.presheaf.germ O y hyO).hom.toMonoidHom u
  have huSt_ff : algebraMap (X.presheaf.stalk y) X.functionField uSt.val =
      ((Units.map (X.germToFunctionField O).hom u : X.functionFieldˣ) : X.functionField) :=
    X.presheaf.germ_stalkSpecializes_apply hyO (genericPoint_specializes y) u.val
  have hu_ord : Ring.ordFrac (X.presheaf.stalk y) (K := X.functionField)
      ((Units.map (X.germToFunctionField O).hom u : X.functionFieldˣ) : X.functionField) = 1 := by
    rw [← huSt_ff]
    have hmem : algebraMap (X.presheaf.stalk y) X.functionField uSt.val ∈
        MonoidHom.mker (Ring.ordFrac (X.presheaf.stalk y) (K := X.functionField)) := by
      rw [Ring.mker_ordFrac_eq_isUnitSubmonoid]
      exact ⟨uSt.val, uSt.isUnit, rfl⟩
    exact hmem
  have hord_uf : Ring.ordFrac (X.presheaf.stalk y) (K := X.functionField)
      ((Units.map (X.germToFunctionField O).hom u * f : X.functionFieldˣ) : X.functionField) =
      Ring.ordFrac (X.presheaf.stalk y) (f : X.functionField) := by
    rw [Units.val_mul, map_mul, hu_ord, one_mul]
  let a := WithZero.log (Ring.ordFrac (X.presheaf.stalk y) (f : X.functionField))
  let b := WithZero.log (Ring.ordFrac (X.presheaf.stalk y) (g : X.functionField))
  have hb_eq : b = X.ord (g : X.functionField) y :=
    (HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y hy _ g.ne_zero).symm
  -- Find the unit `v : (X.presheaf.stalk y)ˣ` witnessing `tameResidue X y hy f g`.
  have hord1 : Ring.ordFrac (X.presheaf.stalk y) ((g : X.functionField) ^ a / (f : X.functionField) ^ b) = 1 := by
    simp only [map_div₀, map_zpow₀]
    have hf0 : Ring.ordFrac (X.presheaf.stalk y) (f : X.functionField) ≠ 0 := by
      rw [ne_eq, map_eq_zero]; exact f.ne_zero
    have hg0 : Ring.ordFrac (X.presheaf.stalk y) (g : X.functionField) ≠ 0 := by
      rw [ne_eq, map_eq_zero]; exact g.ne_zero
    rw [← WithZero.exp_log hf0, ← WithZero.exp_log hg0]
    change WithZero.exp b ^ a / WithZero.exp a ^ b = 1
    rw [← WithZero.exp_zsmul, ← WithZero.exp_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      Int.cast_id, Int.cast_id, mul_comm a b, ← WithZero.exp_sub, sub_self, WithZero.exp_zero]
  have hmem : (g : X.functionField) ^ a / (f : X.functionField) ^ b ∈
      MonoidHom.mker (Ring.ordFrac (X.presheaf.stalk y) (K := X.functionField)) := hord1
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hmem
  obtain ⟨v0, hv0_u, hv0_eq⟩ := hmem
  let v : (X.presheaf.stalk y)ˣ := hv0_u.unit
  have hv : algebraMap (X.presheaf.stalk y) X.functionField v.val =
      (g : X.functionField) ^ a / (f : X.functionField) ^ b := hv0_eq
  have hzpow : algebraMap (X.presheaf.stalk y) X.functionField (uSt ^ (-b) : (X.presheaf.stalk y)ˣ).val =
      (algebraMap (X.presheaf.stalk y) X.functionField uSt.val) ^ (-b) := by
    have h1 := congrArg Units.val
      (map_zpow (Units.map (algebraMap (X.presheaf.stalk y) X.functionField).toMonoidHom) uSt (-b))
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      Units.val_zpow_eq_zpow_val] using h1
  have hv' : algebraMap (X.presheaf.stalk y) X.functionField (uSt ^ (-b) * v).val =
      (g : X.functionField) ^
        WithZero.log (Ring.ordFrac (X.presheaf.stalk y)
          ((Units.map (X.germToFunctionField O).hom u * f : X.functionFieldˣ) : X.functionField)) /
      ((Units.map (X.germToFunctionField O).hom u * f : X.functionFieldˣ) : X.functionField) ^ b := by
    rw [hord_uf, Units.val_mul, map_mul, hzpow, huSt_ff, hv, Units.val_mul, mul_zpow, zpow_neg]
    ring
  rw [tameResidue_eq_of_eq X y hy _ g (uSt ^ (-b) * v) hv',
    tameResidue_eq_of_eq X y hy f g v hv, map_mul, map_zpow, hb_eq]
  congr 1
  congr 1
  ext
  exact cycleComponentFunctionFieldEquiv_residue_germ hyO u.val

/-- Scaling the second argument of `tameResidue` by the germ of a regular unit `u ∈ Γ(X, O)ˣ`
(with `y ∈ O`) multiplies `tameResidue X y hy f g` by `(u|_{W_y}) ^ (ord_y f)`. -/
private lemma tameResidue_mul_germ_right {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    [IsNormalScheme X] {O : X.Opens} [Nonempty O] {y : X} (hy : Order.coheight y = 1)
    (hyO : y ∈ O) (u : Γ(X, O)ˣ) (f g : X.functionFieldˣ) :
    haveI : Nonempty ((cycleComponentι X y) ⁻¹ᵁ O : (cycleComponent X y).Opens) :=
      ⟨⟨genericPoint (cycleComponent X y), by
        have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
        change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ O
        rwa [hgen]⟩⟩
    tameResidue X y hy f (Units.map (X.germToFunctionField O).hom u * g) =
      (Units.map ((cycleComponent X y).germToFunctionField ((cycleComponentι X y) ⁻¹ᵁ O)).hom.toMonoidHom
        (Units.map ((cycleComponentι X y).app O).hom.toMonoidHom u)) ^
          (X.ord (f : X.functionField) y) *
        tameResidue X y hy f g := by
  have : IsDiscreteValuationRing (X.presheaf.stalk y) :=
    IsNormalScheme.isDiscreteValuationRing_stalk y hy
  have : Nonempty ((cycleComponentι X y) ⁻¹ᵁ O : (cycleComponent X y).Opens) :=
    ⟨⟨genericPoint (cycleComponent X y), by
      have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
      change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ O
      rwa [hgen]⟩⟩
  let uSt : (X.presheaf.stalk y)ˣ := Units.map (X.presheaf.germ O y hyO).hom.toMonoidHom u
  have huSt_ff : algebraMap (X.presheaf.stalk y) X.functionField uSt.val =
      ((Units.map (X.germToFunctionField O).hom u : X.functionFieldˣ) : X.functionField) :=
    X.presheaf.germ_stalkSpecializes_apply hyO (genericPoint_specializes y) u.val
  have hu_ord : Ring.ordFrac (X.presheaf.stalk y) (K := X.functionField)
      ((Units.map (X.germToFunctionField O).hom u : X.functionFieldˣ) : X.functionField) = 1 := by
    rw [← huSt_ff]
    have hmem : algebraMap (X.presheaf.stalk y) X.functionField uSt.val ∈
        MonoidHom.mker (Ring.ordFrac (X.presheaf.stalk y) (K := X.functionField)) := by
      rw [Ring.mker_ordFrac_eq_isUnitSubmonoid]
      exact ⟨uSt.val, uSt.isUnit, rfl⟩
    exact hmem
  have hord_ug : Ring.ordFrac (X.presheaf.stalk y) (K := X.functionField)
      ((Units.map (X.germToFunctionField O).hom u * g : X.functionFieldˣ) : X.functionField) =
      Ring.ordFrac (X.presheaf.stalk y) (g : X.functionField) := by
    rw [Units.val_mul, map_mul, hu_ord, one_mul]
  let a := WithZero.log (Ring.ordFrac (X.presheaf.stalk y) (f : X.functionField))
  let b := WithZero.log (Ring.ordFrac (X.presheaf.stalk y) (g : X.functionField))
  have ha_eq : a = X.ord (f : X.functionField) y :=
    (HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y hy _ f.ne_zero).symm
  have hord1 : Ring.ordFrac (X.presheaf.stalk y) ((g : X.functionField) ^ a / (f : X.functionField) ^ b) = 1 := by
    simp only [map_div₀, map_zpow₀]
    have hf0 : Ring.ordFrac (X.presheaf.stalk y) (f : X.functionField) ≠ 0 := by
      rw [ne_eq, map_eq_zero]; exact f.ne_zero
    have hg0 : Ring.ordFrac (X.presheaf.stalk y) (g : X.functionField) ≠ 0 := by
      rw [ne_eq, map_eq_zero]; exact g.ne_zero
    rw [← WithZero.exp_log hf0, ← WithZero.exp_log hg0]
    change WithZero.exp b ^ a / WithZero.exp a ^ b = 1
    rw [← WithZero.exp_zsmul, ← WithZero.exp_zsmul, zsmul_eq_mul, zsmul_eq_mul,
      Int.cast_id, Int.cast_id, mul_comm a b, ← WithZero.exp_sub, sub_self, WithZero.exp_zero]
  have hmem : (g : X.functionField) ^ a / (f : X.functionField) ^ b ∈
      MonoidHom.mker (Ring.ordFrac (X.presheaf.stalk y) (K := X.functionField)) := hord1
  rw [Ring.mker_ordFrac_eq_isUnitSubmonoid] at hmem
  obtain ⟨v0, hv0_u, hv0_eq⟩ := hmem
  let v : (X.presheaf.stalk y)ˣ := hv0_u.unit
  have hv : algebraMap (X.presheaf.stalk y) X.functionField v.val =
      (g : X.functionField) ^ a / (f : X.functionField) ^ b := hv0_eq
  have hzpow : algebraMap (X.presheaf.stalk y) X.functionField (uSt ^ a : (X.presheaf.stalk y)ˣ).val =
      (algebraMap (X.presheaf.stalk y) X.functionField uSt.val) ^ a := by
    have h1 := congrArg Units.val
      (map_zpow (Units.map (algebraMap (X.presheaf.stalk y) X.functionField).toMonoidHom) uSt a)
    simpa only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      Units.val_zpow_eq_zpow_val] using h1
  have hv' : algebraMap (X.presheaf.stalk y) X.functionField (uSt ^ a * v).val =
      ((Units.map (X.germToFunctionField O).hom u * g : X.functionFieldˣ) : X.functionField) ^ a /
      (f : X.functionField) ^
        WithZero.log (Ring.ordFrac (X.presheaf.stalk y)
          ((Units.map (X.germToFunctionField O).hom u * g : X.functionFieldˣ) : X.functionField)) := by
    rw [hord_ug, Units.val_mul, map_mul, hzpow, huSt_ff, hv, Units.val_mul, mul_zpow]
    ring
  rw [tameResidue_eq_of_eq X y hy f _ (uSt ^ a * v) hv',
    tameResidue_eq_of_eq X y hy f g v hv, map_mul, map_zpow, ha_eq]
  congr 1
  congr 1
  ext
  exact cycleComponentFunctionFieldEquiv_residue_germ hyO u.val

end TameResidueScaling

section NormalCase

/-- Given an invertible sheaf `M` on `X`, a codimension-1 point `y`, a reference trivialization
`e_ref` of the pullback of `M` to `cycleComponent X y` on a dense open `U` of the cycle component
(supplied explicitly, with its density proof `hU`), and a local trivialization `eM` of `M` on an
open `W ∋ y`, the transition unit in `K(cycleComponent X y)ˣ` comparing the pullback of `eM` along
`cycleComponentι X y` with the reference trivialization `e_ref`. -/
private noncomputable def chernCapLocalUnit {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M : X.Modules) [SheafOfModules.isInvertible X M] (y : X)
    {U : (cycleComponent X y).Opens} (hU : Dense (U : Set (cycleComponent X y)))
    (e_ref : _root_.SheafOfModules.free (R := (cycleComponent X y).ringCatSheaf.over U) PUnit ≅
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj M).over U)
    {W : X.Opens} (hyW : y ∈ W)
    (eM : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W) :
    (cycleComponent X y).functionFieldˣ :=
  haveI : Nonempty ((cycleComponentι X y) ⁻¹ᵁ W : (cycleComponent X y).Opens) :=
    ⟨⟨genericPoint (cycleComponent X y), by
      have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
        Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
      change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ W
      rwa [hgen]⟩⟩
  (pullbackUnitSectionRationalUnit (cycleComponentι X y) M e_ref hU eM)⁻¹

/-- How `chernCapLocalUnit` transforms under changing the local trivialization of `M` near `y`
(the same supplied reference trivialization `e_ref` is used on both sides). -/
private lemma chernCapLocalUnit_eq_mul {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (M : X.Modules) [SheafOfModules.isInvertible X M] (y : X)
    {U : (cycleComponent X y).Opens} (hU : Dense (U : Set (cycleComponent X y)))
    (e_ref : _root_.SheafOfModules.free (R := (cycleComponent X y).ringCatSheaf.over U) PUnit ≅
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj M).over U)
    {W₁ W₂ O : X.Opens} (hyO : y ∈ O) (i₁ : O ⟶ W₁) (i₂ : O ⟶ W₂)
    (e₁ : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W₁) PUnit ≅ M.over W₁)
    (e₂ : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W₂) PUnit ≅ M.over W₂)
    (u : Γ(X, O)ˣ)
    (hu : M.presheaf.map i₁.op (trivializationGenerator M e₁) =
      (u : Γ(X, O)) • M.presheaf.map i₂.op (trivializationGenerator M e₂)) :
    haveI : Nonempty ((cycleComponentι X y) ⁻¹ᵁ O : (cycleComponent X y).Opens) :=
      ⟨⟨genericPoint (cycleComponent X y), by
        have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
        change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ O
        rwa [hgen]⟩⟩
    chernCapLocalUnit M y hU e_ref (i₂.le hyO) e₂ =
      Units.map ((cycleComponent X y).germToFunctionField ((cycleComponentι X y) ⁻¹ᵁ O)).hom.toMonoidHom
        (Units.map ((cycleComponentι X y).app O).hom.toMonoidHom u) *
      chernCapLocalUnit M y hU e_ref (i₁.le hyO) e₁ := by
  have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
  have hO' : Nonempty ((cycleComponentι X y) ⁻¹ᵁ O : (cycleComponent X y).Opens) :=
    ⟨⟨genericPoint (cycleComponent X y), by
      change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ O
      rwa [hgen]⟩⟩
  have hW₁' : Nonempty ((cycleComponentι X y) ⁻¹ᵁ W₁ : (cycleComponent X y).Opens) :=
    ⟨⟨genericPoint (cycleComponent X y), by
      change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ W₁
      rw [hgen]; exact i₁.le hyO⟩⟩
  have hW₂' : Nonempty ((cycleComponentι X y) ⁻¹ᵁ W₂ : (cycleComponent X y).Opens) :=
    ⟨⟨genericPoint (cycleComponent X y), by
      change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ W₂
      rw [hgen]; exact i₂.le hyO⟩⟩
  have hpb := pullbackUnitSection_transition_unit (cycleComponentι X y) M i₁ i₂
    (trivializationGenerator M e₁) (trivializationGenerator M e₂) u.val hu
  have hrat := congrArg (rationalFunction ((Scheme.Modules.pullback (cycleComponentι X y)).obj M)
    e_ref hU ((cycleComponentι X y) ⁻¹ᵁ O)) hpb
  rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
    ← coe_pullbackUnitSectionRationalUnit, ← coe_pullbackUnitSectionRationalUnit] at hrat
  have hmul : pullbackUnitSectionRationalUnit (cycleComponentι X y) M e_ref hU e₁ =
      Units.map ((cycleComponent X y).germToFunctionField ((cycleComponentι X y) ⁻¹ᵁ O)).hom.toMonoidHom
        (Units.map ((cycleComponentι X y).app O).hom.toMonoidHom u) *
      pullbackUnitSectionRationalUnit (cycleComponentι X y) M e_ref hU e₂ :=
    Units.ext hrat
  dsimp only [chernCapLocalUnit]
  rw [hmul, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]

/-- For any `z ∈ W` with `y ⤳ z`, `chernCapComponent M y z` equals the order at the preimage of `z`
in `cycleComponent X y` of `chernCapLocalUnit M y hyW eM`, where the reference trivialization
supplied to `chernCapLocalUnit` is explicitly the one used in the definition of
`chernCapComponent`: the trivialization on a dense open supplied by
`exists_dense_open_trivialization` for the pullback of `M`. (For a different reference the
divisor changes, so the lemma is stated for this supplied reference.) -/
private lemma chernCapComponent_eq_map_div_chernCapLocalUnit (k : Type u) [Field k]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (M : X.Modules) [SheafOfModules.isInvertible X M] {y : X}
    {W : X.Opens} (eM : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W)
    {z : X} (hyW : y ∈ W) (hzW : z ∈ W) :
    chernCapComponent M y z =
      AlgebraicCycle.map (cycleComponentι X y) height height
        (AlgebraicCycle.div (chernCapLocalUnit M y
          (TauCeti.SheafOfModules.exists_dense_open_trivialization
            ((Scheme.Modules.pullback (cycleComponentι X y)).obj M)).choose_spec.2.1
          (TauCeti.SheafOfModules.exists_dense_open_trivialization
            ((Scheme.Modules.pullback (cycleComponentι X y)).obj M)).choose_spec.2.2.some
          hyW eM)) z := by
  have : IsLocallyNoetherian (cycleComponent X y) :=
    LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y)
  by_cases hz : z ∈ Set.range (cycleComponentι X y)
  · obtain ⟨w, rfl⟩ := hz
    unfold chernCapComponent
    rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply]
    have hw : w ∈ (cycleComponentι X y) ⁻¹ᵁ W := hzW
    have : Nonempty ((cycleComponentι X y) ⁻¹ᵁ W : (cycleComponent X y).Opens) := ⟨⟨w, hw⟩⟩
    rw [rationalSectionDivisor_apply _ _ _ ((overIsoFreeOfRestrictIsoFree _ _
      ((unitIsoRestrictPullback (cycleComponentι X y) le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict eM)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm) hw]
    exact (ord_inv_pullbackUnitSectionRationalUnit_eq (cycleComponentι X y) M
      (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback (cycleComponentι X y)).obj M)).choose_spec.2.2.some
      (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback (cycleComponentι X y)).obj M)).choose_spec.2.1 eM hw).symm
  · unfold chernCapComponent
    rw [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hz,
      AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hz]

/-- On an integral scheme `X` locally of finite type over `k` whose generic point has dimension
`n + 2`, a point `z : X` has `z ∈ pointsOfDimension X n` if and only if `Order.coheight z = 2`. -/
private lemma mem_pointsOfDimension_iff_coheight_eq_two (k : Type u) [Field k]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {n : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (n + 1 + 1)) (z : X) :
    z ∈ pointsOfDimension X n ↔ Order.coheight z = 2 := by
  have hgen0 : Order.coheight (genericPoint X) = 0 :=
    Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
  have hdim_gen := coheight_add_height_eq_topologicalKrullDim k (genericPoint X)
  have hdim_z := coheight_add_height_eq_topologicalKrullDim k z
  simp only [hgen0, WithBot.coe_zero, zero_add] at hdim_gen
  rw [mem_pointsOfDimension] at hX ⊢
  -- `Order.height (genericPoint X)` is finite (equals `n + 2`), so we compute in `ℕ`.
  have hht_gen_fin : Order.height (genericPoint X) ≠ ⊤ := by
    rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
  have hht_z_fin : Order.height z ≠ ⊤ := by
    rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
  have hcoh_z_fin : Order.coheight z ≠ ⊤ := by
    intro htop
    rw [htop] at hdim_z
    have h1 : (⊤ : WithBot ℕ∞) = (Order.height (genericPoint X) : WithBot ℕ∞) := by
      have : (Order.height (genericPoint X) : WithBot ℕ∞) = topologicalKrullDim X := hdim_gen
      rw [this, ← hdim_z]
      cases Order.height z with
      | top => rfl
      | coe a => rfl
    exact hht_gen_fin (WithBot.coe_injective h1.symm)
  obtain ⟨hg, hhg⟩ := ENat.ne_top_iff_exists.mp hht_gen_fin
  obtain ⟨hz, hhz⟩ := ENat.ne_top_iff_exists.mp hht_z_fin
  obtain ⟨cz, hcz⟩ := ENat.ne_top_iff_exists.mp hcoh_z_fin
  rw [← hhg] at hX hdim_gen
  rw [← hhz, ← hcz] at hdim_z ⊢
  have hsum : cz + hz = hg := by
    have h1 : ((cz + hz : ℕ) : WithBot ℕ∞) = (hg : WithBot ℕ∞) := by
      simpa [Nat.cast_add] using hdim_z.trans hdim_gen.symm
    exact_mod_cast h1
  obtain ⟨hg', hhg', hng'⟩ := hX
  have hhg_eq : hg = hg' := by exact_mod_cast hhg'
  have hng : (hg : ℤ) = n + 1 + 1 := by rw [hhg_eq]; exact hng'
  constructor
  · intro hzmem
    obtain ⟨hz', hhz', hnz'⟩ := hzmem
    have hhz_eq : hz = hz' := by exact_mod_cast hhz'
    have hnz : (hz : ℤ) = n := by rw [hhz_eq]; exact hnz'
    have : cz = 2 := by omega
    rw [this]; rfl
  · intro hcz2
    have hcz2' : cz = 2 := by exact_mod_cast hcz2
    have hnz : (hz : ℤ) = n := by omega
    exact ⟨hz, rfl, hnz⟩

/-- **Local bridge lemma (finite sum over codimension-one specializations of `z`):** on any
(not necessarily quasi-compact) normal integral scheme `X` locally of finite type over `k`, for a
codimension-two point `z : X`, rational units `f, g : X.functionFieldˣ`, and any finite set `S₀`
of codimension-one points containing all `y ⤳ z` with `X.ord f y ≠ 0 ∨ X.ord g y ≠ 0`, the sum
`∑ y ∈ S₀, (cycleComponentι X y)_* div(tameResidue X y f g) z` equals `0`. -/
theorem finset_sum_tameResidue_eq_zero (k : Type u) [Field k]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (z : X) (hz : Order.coheight z = 2) (f g : X.functionFieldˣ)
    (S₀ : Finset X) (hS₀_coh : ∀ y ∈ S₀, Order.coheight y = 1)
    (hS₀_supp : ∀ y : X, y ⤳ z →
      (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g : X.functionField) y ≠ 0) → y ∈ S₀) :
    (∑ y : S₀,
      haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
      AlgebraicCycle.map (cycleComponentι X y.1) height height
        (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f g)) z) = 0 := by
  classical
  have : Ring.KrullDimLE 2 (X.presheaf.stalk z) := by
    rw [Ring.krullDimLE_iff, ringKrullDim_stalk_eq_coheight, hz]; rfl
  let A := X.presheaf.stalk z
  let eFracZ : X.functionField ≃+* FractionRing A :=
    (IsLocalization.algEquiv (nonZeroDivisors A) X.functionField (FractionRing A)).toRingEquiv
  let fz := Units.map eFracZ.toMonoidHom f
  let gz := Units.map eFracZ.toMonoidHom g
  suffices hsum : (∑ y : S₀,
      haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
      AlgebraicCycle.map (cycleComponentι X y.1) height height
        (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f g)) z) =
      tameSymbolSum A fz gz by
    rw [hsum]
    exact tameSymbolSum_stalk_eq_zero k z hz fz gz
  -- Filter `S₀` to points specializing to `z`.
  let Sspec : Finset S₀ := Finset.univ.filter fun y : S₀ => y.1 ⤳ z
  have hLHS : (∑ y : S₀,
      haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
      AlgebraicCycle.map (cycleComponentι X y.1) height height
        (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f g)) z) =
      ∑ y ∈ Sspec,
        haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
          LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
        AlgebraicCycle.map (cycleComponentι X y.1) height height
          (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f g)) z := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hnot => ?_
    have hnot_sp : ¬ (y.1 ⤳ z) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have : IsLocallyNoetherian (cycleComponent X y.1) :=
      LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
    apply AlgebraicCycle.map_apply_eq_zero_of_notMem_range
    rintro ⟨t, ht⟩
    apply hnot_sp
    have hgen : cycleComponentι X y.1 (genericPoint (cycleComponent X y.1)) = y.1 :=
      Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y.1
    have h1 := (genericPoint_specializes t).map (cycleComponentι X y.1).continuous
    rw [hgen, ht] at h1
    exact h1
  rw [hLHS]
  -- Map `y ∈ Sspec` injectively to height-1 primes of `A = X.presheaf.stalk z`.
  let toPrime : (y : S₀) → y ∈ Sspec → {p : Ideal A // p.IsPrime ∧ p.height = 1} := fun y hy =>
    let hyz : y.1 ⤳ z := (Finset.mem_filter.mp hy).2
    let p : Ideal A :=
      (IsLocalRing.maximalIdeal (X.presheaf.stalk y.1)).comap (X.presheaf.stalkSpecializes hyz).hom
    ⟨p, inferInstance, by
      let : Algebra A (X.presheaf.stalk y.1) := (X.presheaf.stalkSpecializes hyz).hom.toAlgebra
      have hloc := TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes hyz
      have heq : ringKrullDim (X.presheaf.stalk y.1) = ringKrullDim (Localization.AtPrime p) :=
        ringKrullDim_eq_of_ringEquiv
          (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk y.1)
            (Localization.AtPrime p)).toRingEquiv
      have h1 := ringKrullDim_stalk_eq_coheight (X := X) y.1
      rw [hS₀_coh y.1 y.2, heq, IsLocalization.AtPrime.ringKrullDim_eq_height p] at h1
      exact_mod_cast h1⟩
  have htoPrime_inj : ∀ y₁ (hy₁ : y₁ ∈ Sspec) y₂ (hy₂ : y₂ ∈ Sspec),
      toPrime y₁ hy₁ = toPrime y₂ hy₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ heq
    have h12 : (IsLocalRing.maximalIdeal (X.presheaf.stalk y₁.1)).comap
        (X.presheaf.stalkSpecializes (Finset.mem_filter.mp hy₁).2).hom =
        (IsLocalRing.maximalIdeal (X.presheaf.stalk y₂.1)).comap
          (X.presheaf.stalkSpecializes (Finset.mem_filter.mp hy₂).2).hom :=
      congrArg Subtype.val heq
    have hsp1 := TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
      (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2 h12.le
    have hsp2 := TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le
      (Finset.mem_filter.mp hy₂).2 (Finset.mem_filter.mp hy₁).2 h12.ge
    exact Subtype.ext (hsp1.antisymm hsp2).eq
  -- Express `tameSymbolSum A fz gz` as a finite sum over `Sspec.image toPrime`.
  rw [tameSymbolSum_eq_subtype]
  have hfin := tameSymbolTerm_hasFiniteSupport_subtype A fz gz
  let suppP : Finset {p : Ideal A // p.IsPrime ∧ p.height = 1} := hfin.toFinset
  rw [finsum_eq_sum _ hfin]
  -- Every `p ∈ suppP` lies in the image of `toPrime`.
  have hsupp_sub : ∀ p ∈ suppP, ∃ (y : S₀) (hy : y ∈ Sspec), toPrime y hy = p := by
    intro p hp
    have : p.1.IsPrime := p.2.1
    have hp_ne : tameSymbolTerm A p.1 p.2.2 fz gz ≠ 0 := by
      have := hfin.mem_toFinset.mp hp
      simpa [Function.mem_support] using this
    obtain ⟨y, hy_coh, hyz, hp_eq⟩ :=
      TauCeti.AlgebraicGeometry.Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq
        p.1
    have hy1 : Order.coheight y = 1 := hy_coh.trans p.2.2
    -- Since `tameSymbolTerm A p.1 _ fz gz ≠ 0`, `X.ord f y ≠ 0 ∨ X.ord g y ≠ 0`, so `y ∈ S₀`!
    have hy_in_S₀ : y ∈ S₀ := by
      apply hS₀_supp y hyz
      by_contra hboth
      push Not at hboth
      have : IsDiscreteValuationRing (X.presheaf.stalk y) :=
        IsNormalScheme.isDiscreteValuationRing_stalk y hy1
      -- Both `f` and `g` have order 0 at `y`, hence `tameResidue X y hy1 f g = 1`, contradiction!
      have hf0 : WithZero.log (Ring.ordFrac (X.presheaf.stalk y) (f : X.functionField)) = 0 := by
        rw [← HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y hy1 _ f.ne_zero]
        exact hboth.1
      have hg0 : WithZero.log (Ring.ordFrac (X.presheaf.stalk y) (g : X.functionField)) = 0 := by
        rw [← HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac y hy1 _ g.ne_zero]
        exact hboth.2
      have htr1 : tameResidue X y hy1 f g = 1 := by
        have h1 : algebraMap (X.presheaf.stalk y) X.functionField (1 : (X.presheaf.stalk y)ˣ).val =
            (g : X.functionField) ^
              WithZero.log (Ring.ordFrac (X.presheaf.stalk y) (f : X.functionField)) /
            (f : X.functionField) ^
              WithZero.log (Ring.ordFrac (X.presheaf.stalk y) (g : X.functionField)) := by
          rw [hf0, hg0]; simp
        rw [tameResidue_eq_of_eq X y hy1 f g 1 h1, map_one]
      have hbridge := tameSymbolTerm_eq_ord_cycleComponent k hy1 hz hyz f g
      have : IsLocallyNoetherian (cycleComponent X y) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y)
      have hdiv1 : AlgebraicCycle.map (cycleComponentι X y) height height
          (AlgebraicCycle.div (tameResidue X y hy1 f g)) z = 0 := by
        rw [htr1]
        by_cases hzm : z ∈ Set.range (cycleComponentι X y)
        · obtain ⟨w, rfl⟩ := hzm
          simp [AlgebraicCycle.map_height_apply_of_isClosedImmersion]
        · exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hzm
      rw [hdiv1] at hbridge
      have : tameSymbolTerm A p.1 p.2.2 fz gz = 0 := by
        have haux : ∀ (q₁ q₂ : Ideal A) [q₁.IsPrime] [q₂.IsPrime] (h₁ : q₁.height = 1)
            (h₂ : q₂.height = 1), q₁ = q₂ →
            tameSymbolTerm A q₁ h₁ fz gz = tameSymbolTerm A q₂ h₂ fz gz := by
          rintro q _ _ _ h₁ h₂ rfl; rfl
        rw [← haux _ p.1 _ p.2.2 hp_eq]
        exact hbridge.symm
      exact hp_ne this
    refine ⟨⟨y, hy_in_S₀⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩, Subtype.ext hp_eq⟩
  -- Compare the two finite sums via `Sspec.attach`!
  let img : Finset {p : Ideal A // p.IsPrime ∧ p.height = 1} :=
    Sspec.attach.image fun y => toPrime y.1 y.2
  have hsub : suppP ⊆ img := by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := hsupp_sub p hp
    exact Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩
  have hRHS : (∑ p ∈ suppP, haveI := p.2.1; tameSymbolTerm A p.1 p.2.2 fz gz) =
      ∑ p ∈ img, haveI := p.2.1; tameSymbolTerm A p.1 p.2.2 fz gz := by
    refine Finset.sum_subset hsub fun p _ hnot => ?_
    by_contra hne
    exact hnot (hfin.mem_toFinset.mpr (by simpa [Function.mem_support] using hne))
  rw [hRHS, Finset.sum_image (by
    intro y₁ _ y₂ _ heq
    exact Subtype.ext (htoPrime_inj y₁.1 y₁.2 y₂.1 y₂.2 heq))]
  rw [← Finset.sum_attach Sspec]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact tameSymbolTerm_eq_ord_cycleComponent k (hS₀_coh y.1.1 y.1.2) hz
    (Finset.mem_filter.mp y.2).2 f g

/-- Any cycle of a `RatEquivFamily X n` vanishes outside `pointsOfDimension X n`. -/
private lemma ratEquivFamily_cycle_eq_zero_of_notMem_pointsOfDimension (k : Type u) [Field k]
    {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {n : ℤ}
    (F : RatEquivFamily X n) {z : X} (hz : z ∉ pointsOfDimension X n) :
    F.cycle z = 0 := by
  rw [RatEquivFamily.cycle_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  by_contra hne
  have hz_range : z ∈ Set.range (F.i j) := by
    by_contra hnot
    exact hne (F.component_apply_eq_zero_of_notMem_range j hnot)
  obtain ⟨w, rfl⟩ := hz_range
  rw [RatEquivFamily.component_apply] at hne
  have hw1 : Order.coheight w = 1 := by
    by_contra h
    exact hne ((F.W j).ord_eq_zero_of_coheight_neq_one h _)
  let : (F.W j).Over (Spec (.of k)) := ⟨F.i j ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (F.W j ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (F.i j ≫ X ↘ Spec (.of k)))
  have hgen0 : Order.coheight (genericPoint (F.W j)) = 0 :=
    Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
  have hdim_gen := coheight_add_height_eq_topologicalKrullDim k (genericPoint (F.W j))
  have hdim_w := coheight_add_height_eq_topologicalKrullDim k w
  simp only [hgen0, WithBot.coe_zero, zero_add] at hdim_gen
  have hgen := mem_pointsOfDimension.mp (F.genericPoint_mem j)
  have hht_gen_fin : Order.height (genericPoint (F.W j)) ≠ ⊤ := by
    rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
  have hht_w_fin : Order.height w ≠ ⊤ := by
    rw [height_eq_toNat_trdeg_residueField k]; exact ENat.natCast_ne_top _
  obtain ⟨hg, hhg⟩ := ENat.ne_top_iff_exists.mp hht_gen_fin
  obtain ⟨hw, hhw⟩ := ENat.ne_top_iff_exists.mp hht_w_fin
  rw [← hhg] at hgen hdim_gen
  rw [hw1, ← hhw] at hdim_w
  have hsum : 1 + hw = hg := by
    have h1 : ((1 + hw : ℕ) : WithBot ℕ∞) = (hg : WithBot ℕ∞) := by
      simpa [Nat.cast_add] using hdim_w.trans hdim_gen.symm
    exact_mod_cast h1
  obtain ⟨hg', hhg', hng'⟩ := hgen
  have hhg_eq : hg = hg' := by exact_mod_cast hhg'
  have hng : (hg : ℤ) = n + 1 := by rw [hhg_eq]; exact hng'
  have hnw : (hw : ℤ) = n := by omega
  apply hz
  rw [mem_pointsOfDimension, Scheme.Hom.height_apply_eq_height (F.i j), ← hhw]
  exact ⟨hw, rfl, hnw⟩

/-- **Vanishing of `c₁(N) ∩ div(f)` on a normal integral scheme.** Let `X` be a normal integral
scheme locally of finite type over a field `k` whose generic point has dimension `n + 2`, `N` an
invertible `𝒪_X`-module, and `f ∈ K(X)ˣ` a nonzero rational function. Then
`c₁(N) ∩ div(f) = 0` in `CH_n(X)`. -/
theorem cyclesChernCap_div_eq_zero_of_isNormal (k : Type u) [Field k]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (N : X.Modules) [SheafOfModules.isInvertible X N] {n : ℤ}
    (hX : genericPoint X ∈ pointsOfDimension X (n + 1 + 1))
    (f : X.functionFieldˣ)
    (hf_dim : AlgebraicCycle.div f ∈ cyclesOfDimension X (n + 1)) :
    cyclesChernCap k N ⟨AlgebraicCycle.div f, hf_dim⟩ = 0 := by
  classical
  -- Fix a rational section `t` of `N` on a dense open `V`.
  obtain ⟨V, -, hV, ⟨t⟩⟩ := TauCeti.SheafOfModules.exists_dense_open_trivialization N
  let D_N : AlgebraicCycle X ℤ := rationalSectionDivisor N t hV
  have hDN_dim : D_N ∈ cyclesOfDimension X (n + 1) :=
    rationalSectionDivisor_mem_cyclesOfDimension k N t hV hX
  -- For each point `y`, supply the reference trivialization of the pullback of `N` to
  -- `cycleComponent X y` on a dense open used in the definition of `chernCapComponent`
  -- (written out explicitly from `exists_dense_open_trivialization`). `hr_indep` below is
  -- quantified over all references; this supplied one is used in `F` and in `hpt`, so the
  -- component comparison uses the same reference.
  let Uref : ∀ y : X, (cycleComponent X y).Opens := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj N)).choose
  let hUref : ∀ y : X, Dense (Uref y : Set (cycleComponent X y)) := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj N)).choose_spec.2.1
  let eref : ∀ y : X, _root_.SheafOfModules.free
      (R := (cycleComponent X y).ringCatSheaf.over (Uref y)) PUnit ≅
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj N).over (Uref y) := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj N)).choose_spec.2.2.some
  -- For each codimension-1 point `y` and each supplied reference trivialization, define
  -- `r_y ∈ K(cycleComponent X y)ˣ` independently of the choice of local trivialization `eN`
  -- of `N` near `y`.
  have hr_indep : ∀ (y : X) (hy : Order.coheight y = 1)
      {U : (cycleComponent X y).Opens} (hU : Dense (U : Set (cycleComponent X y)))
      (e_ref : _root_.SheafOfModules.free (R := (cycleComponent X y).ringCatSheaf.over U) PUnit ≅
        ((Scheme.Modules.pullback (cycleComponentι X y)).obj N).over U),
      ∃ r : (cycleComponent X y).functionFieldˣ,
        ∀ (W : X.Opens) (hyW : y ∈ W) [Nonempty W]
          (eN : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ N.over W),
          r = (tameResidue X y hy f (trivializationGeneratorRationalUnit N t hV eN)⁻¹)⁻¹ *
            (chernCapLocalUnit N y hU e_ref hyW eN) ^ (X.ord (f : X.functionField) y) := by
    intro y hy U hU e_ref
    obtain ⟨W₀, e₀, hyW₀⟩ := exists_mem_trivialization N y
    have : Nonempty W₀ := ⟨⟨y, hyW₀⟩⟩
    refine ⟨(tameResidue X y hy f (trivializationGeneratorRationalUnit N t hV e₀)⁻¹)⁻¹ *
      (chernCapLocalUnit N y hU e_ref hyW₀ e₀) ^ (X.ord (f : X.functionField) y), fun W hyW _ eN => ?_⟩
    let O : X.Opens := W₀ ⊓ W
    have hyO : y ∈ O := ⟨hyW₀, hyW⟩
    have : Nonempty O := ⟨⟨y, hyO⟩⟩
    have : Nonempty ((cycleComponentι X y) ⁻¹ᵁ O : (cycleComponent X y).Opens) :=
      ⟨⟨genericPoint (cycleComponent X y), by
        have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
        change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ O
        rwa [hgen]⟩⟩
    obtain ⟨u, hu, -⟩ := existsUnique_map_trivializationGenerator_eq_smul N e₀ eN
      (homOfLE inf_le_left) (homOfLE inf_le_right)
    have hrat := congrArg (rationalFunction N t hV O) hu
    rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
      ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit] at hrat
    have hg_eq : (trivializationGeneratorRationalUnit N t hV eN)⁻¹ =
        Units.map (X.germToFunctionField O).hom u *
          (trivializationGeneratorRationalUnit N t hV e₀)⁻¹ := by
      have h1 : trivializationGeneratorRationalUnit N t hV e₀ =
          Units.map (X.germToFunctionField O).hom u *
            trivializationGeneratorRationalUnit N t hV eN := Units.ext hrat
      rw [h1, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
    have htame := tameResidue_mul_germ_right hy hyO u f
      (trivializationGeneratorRationalUnit N t hV e₀)⁻¹
    have hsig := chernCapLocalUnit_eq_mul N y hU e_ref hyO (homOfLE inf_le_left) (homOfLE inf_le_right)
      e₀ eN u hu
    rw [hg_eq, htame, hsig, mul_inv_rev, mul_zpow]
    group
  let ι := {y : X // X.ord (f : X.functionField) y ≠ 0 ∨ D_N y ≠ 0}
  have hcoh_ι : ∀ y : ι, Order.coheight y.1 = 1 := fun y => by
    rcases y.2 with h1 | h2
    · by_contra h; exact h1 (X.ord_eq_zero_of_coheight_neq_one h _)
    · obtain ⟨W, e, hyW⟩ := exists_mem_trivialization N y.1
      have : Nonempty W := ⟨⟨y.1, hyW⟩⟩
      rw [show D_N y.1 = X.ord ((trivializationGeneratorRationalUnit N t hV e)⁻¹ : X.functionFieldˣ) y.1
        from rationalSectionDivisor_apply N t hV e hyW] at h2
      by_contra h; exact h2 (X.ord_eq_zero_of_coheight_neq_one h _)
  let F : RatEquivFamily X n :=
    { ι := ι
      W := fun y => cycleComponent X y.1
      i := fun y => cycleComponentι X y.1
      genericPoint_mem := fun y => by
        apply genericPoint_cycleComponent_mem_pointsOfDimension
        rcases y.2 with h1 | h2
        · exact mem_cyclesOfDimension_iff.mp hf_dim (by simpa [AlgebraicCycle.div_apply] using h1)
        · exact mem_cyclesOfDimension_iff.mp hDN_dim h2
      r := fun y => (hr_indep y.1 (hcoh_ι y) (hUref y.1) (eref y.1)).choose
      locallyFinite := fun z => by
        obtain ⟨sf, hsf, hfinf⟩ := (AlgebraicCycle.div f).supportLocallyFiniteWithinDomain z trivial
        obtain ⟨sn, hsn, hfinn⟩ := D_N.supportLocallyFiniteWithinDomain z trivial
        obtain ⟨O, hOs, hO, hzO⟩ := mem_nhds_iff.mp (Filter.inter_mem hsf hsn)
        refine ⟨O, hO.mem_nhds hzO, ((hfinf.union hfinn).preimage Subtype.val_injective.injOn).subset ?_⟩
        rintro y ⟨w, hw_range, hwO⟩
        have hsupp : Set.range (cycleComponentι X y.1) = closure {y.1} := by
          change Set.range (Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨closure {y.1}, isClosed_closure⟩).subschemeι = _
          rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        have hyw : y.1 ⤳ w := specializes_iff_mem_closure.mpr (hsupp ▸ hw_range)
        have hyO : y.1 ∈ O := hyw.mem_open hO hwO
        rcases y.2 with h1 | h2
        · exact Or.inl ⟨(hOs hyO).1, by simpa [AlgebraicCycle.div_apply] using h1⟩
        · exact Or.inr ⟨(hOs hyO).2, h2⟩ }
  rw [cyclesChernCap, AddMonoidHom.comp_apply, cycleClass_eq_zero_iff]
  refine mem_ratEquiv_iff.mpr ⟨F, Function.locallyFinsuppWithin.ext fun z => ?_⟩
  change F.cycle z = chernCapCycle N (AlgebraicCycle.div f) z
  by_cases hz : Order.coheight z = 2
  · obtain ⟨O, eN, hzO⟩ := exists_mem_trivialization N z
    have : Nonempty O := ⟨⟨z, hzO⟩⟩
    let g_z : X.functionFieldˣ := (trivializationGeneratorRationalUnit N t hV eN)⁻¹
    obtain ⟨sf, hsf, hfinf⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord f z
    obtain ⟨sg, hsg, hfing⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord g_z z
    obtain ⟨O', hO'sub, hO'open, hzO'⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hsf hsg) (O.isOpen.mem_nhds hzO))
    have hfin_fg : (O' ∩ {y : X | X.ord (f : X.functionField) y ≠ 0 ∨
        X.ord (g_z : X.functionField) y ≠ 0}).Finite := by
      refine (hfinf.union hfing).subset fun y hy => ?_
      rcases hy.2 with h1 | h2
      · exact Or.inl ⟨(hO'sub hy.1).1.1, h1⟩
      · exact Or.inr ⟨(hO'sub hy.1).1.2, h2⟩
    let S₀ : Finset X := hfin_fg.toFinset
    have hS₀_coh : ∀ y ∈ S₀, Order.coheight y = 1 := fun y hy => by
      rcases (hfin_fg.mem_toFinset.mp hy).2 with h1 | h2
      · by_contra h; exact h1 (X.ord_eq_zero_of_coheight_neq_one h _)
      · by_contra h; exact h2 (X.ord_eq_zero_of_coheight_neq_one h _)
    have hS₀_supp : ∀ y : X, y ⤳ z →
        (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g_z : X.functionField) y ≠ 0) → y ∈ S₀ :=
      fun y hyz h => hfin_fg.mem_toFinset.mpr ⟨hyz.mem_open hO'open hzO', h⟩
    have hS₀_in_O : ∀ y ∈ S₀, y ∈ O := fun y hy => (hO'sub (hfin_fg.mem_toFinset.mp hy).1).2
    have hS₀_in_ι : ∀ y ∈ S₀, X.ord (f : X.functionField) y ≠ 0 ∨ D_N y ≠ 0 := fun y hy => by
      have hyO : y ∈ O := hS₀_in_O y hy
      rw [show D_N y = X.ord (g_z : X.functionField) y from rationalSectionDivisor_apply N t hV eN hyO]
      exact (hfin_fg.mem_toFinset.mp hy).2
    -- Rewrite `F.cycle z` as a sum over `y : S₀`.
    have hF_sum : F.cycle z = ∑ y : S₀, F.component ⟨y.1, hS₀_in_ι y.1 y.2⟩ z := by
      rw [RatEquivFamily.cycle_apply]
      let T : Finset ι := S₀.attach.image fun y => ⟨y.1, hS₀_in_ι y.1 y.2⟩
      have hT : (Function.support fun y : ι => F.component y z) ⊆ (T : Set ι) := by
        intro y hy
        have hz_range : z ∈ Set.range (cycleComponentι X y.1) := by
          by_contra hnot
          exact hy (F.component_apply_eq_zero_of_notMem_range y hnot)
        have hsupp : Set.range (cycleComponentι X y.1) = closure {y.1} := by
          change Set.range (Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨closure {y.1}, isClosed_closure⟩).subschemeι = _
          rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        have hyz : y.1 ⤳ z := specializes_iff_mem_closure.mpr (hsupp ▸ hz_range)
        have hyO : y.1 ∈ O := (hO'sub (hyz.mem_open hO'open hzO')).2
        have hyS₀ : y.1 ∈ S₀ := hS₀_supp y.1 hyz (by
          rcases y.2 with h1 | h2
          · exact Or.inl h1
          · rw [show D_N y.1 = X.ord (g_z : X.functionField) y.1
              from rationalSectionDivisor_apply N t hV eN hyO] at h2
            exact Or.inr h2)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y.1, hyS₀⟩, Finset.mem_attach _ _, rfl⟩)
      rw [finsum_eq_sum_of_support_subset _ hT, Finset.sum_image (by
        intro y₁ _ y₂ _ heq; exact Subtype.ext (congrArg (fun a : ι => a.1) heq)),
        ← Finset.univ_eq_attach]
    -- Rewrite `chernCapCycle N (div f) z` as a sum over `y : S₀`.
    have hC_sum : chernCapCycle N (AlgebraicCycle.div f) z =
        ∑ y : S₀, X.ord (f : X.functionField) y.1 * chernCapComponent N y.1 z := by
      rw [chernCapCycle_apply]
      have hsub : (Function.support fun y : X =>
          AlgebraicCycle.div f y * chernCapComponent N y z) ⊆ (S₀ : Set X) := by
        intro y hy
        have h1 : X.ord (f : X.functionField) y ≠ 0 := by
          simpa [AlgebraicCycle.div_apply] using left_ne_zero_of_mul hy
        have h2 : chernCapComponent N y z ≠ 0 := right_ne_zero_of_mul hy
        have hz_range : z ∈ Set.range (cycleComponentι X y) := by
          by_contra hnot
          exact h2 (AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hnot)
        have hsupp : Set.range (cycleComponentι X y) = closure {y} := by
          change Set.range (Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨closure {y}, isClosed_closure⟩).subschemeι = _
          rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        exact Finset.mem_coe.mpr (hS₀_supp y (specializes_iff_mem_closure.mpr (hsupp ▸ hz_range)) (Or.inl h1))
      rw [finsum_eq_sum_of_support_subset _ hsub, ← Finset.sum_attach S₀, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [AlgebraicCycle.div_apply]
    -- Pointwise identity for every `y : S₀`!
    have hpt : ∀ y : S₀,
        F.component ⟨y.1, hS₀_in_ι y.1 y.2⟩ z =
          X.ord (f : X.functionField) y.1 * chernCapComponent N y.1 z -
            (haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
             AlgebraicCycle.map (cycleComponentι X y.1) height height
              (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f g_z)) z) := by
      intro y
      have : IsLocallyNoetherian (cycleComponent X y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
      have hyO : y.1 ∈ O := hS₀_in_O y.1 y.2
      rw [RatEquivFamily.component_def]
      have hr_eq : F.r ⟨y.1, hS₀_in_ι y.1 y.2⟩ =
          (tameResidue X y.1 (hS₀_coh y.1 y.2) f g_z)⁻¹ *
            (chernCapLocalUnit N y.1 (hUref y.1) (eref y.1) hyO eN) ^ (X.ord (f : X.functionField) y.1) :=
        (hr_indep y.1 (hcoh_ι ⟨y.1, hS₀_in_ι y.1 y.2⟩) (hUref y.1) (eref y.1)).choose_spec O hyO eN
      change AlgebraicCycle.map (cycleComponentι X y.1) height height
        (AlgebraicCycle.div (F.r ⟨y.1, hS₀_in_ι y.1 y.2⟩)) z = _
      rw [hr_eq, chernCapComponent_eq_map_div_chernCapLocalUnit k N eN hyO hzO]
      by_cases hz_range : z ∈ Set.range (cycleComponentι X y.1)
      · obtain ⟨w, rfl⟩ := hz_range
        rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
          AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
          AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
          Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _),
          Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Scheme.ord_inv, Scheme.ord_zpow]
        ring
      · simp [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hz_range]
    rw [hF_sum, hC_sum]
    calc (∑ y : S₀, F.component ⟨y.1, hS₀_in_ι y.1 y.2⟩ z)
        = ∑ y : S₀, (X.ord (f : X.functionField) y.1 * chernCapComponent N y.1 z -
            (haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
             AlgebraicCycle.map (cycleComponentι X y.1) height height
              (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f g_z)) z)) :=
          Finset.sum_congr rfl fun y _ => hpt y
      _ = (∑ y : S₀, X.ord (f : X.functionField) y.1 * chernCapComponent N y.1 z) -
          (∑ y : S₀,
            haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
            AlgebraicCycle.map (cycleComponentι X y.1) height height
              (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f g_z)) z) :=
          Finset.sum_sub_distrib _ _
      _ = ∑ y : S₀, X.ord (f : X.functionField) y.1 * chernCapComponent N y.1 z := by
          rw [finset_sum_tameResidue_eq_zero k z hz f g_z S₀ hS₀_coh hS₀_supp, sub_zero]
  · have hz_not : z ∉ pointsOfDimension X n :=
      mt (mem_pointsOfDimension_iff_coheight_eq_two k hX z).mp hz
    have hF0 : F.cycle z = 0 :=
      ratEquivFamily_cycle_eq_zero_of_notMem_pointsOfDimension k F hz_not
    have hC0 : chernCapCycle N (AlgebraicCycle.div f) z = 0 := by
      by_contra hne
      have hmem : chernCapCycle N (AlgebraicCycle.div f) ∈ cyclesOfDimension X n :=
        (cyclesChernCapCycle k N ⟨AlgebraicCycle.div f, hf_dim⟩).2
      exact hz_not (mem_cyclesOfDimension_iff.mp hmem hne)
    rw [hF0, hC0]

/-- **Commutativity of first Chern classes on divisors on a normal integral scheme.** Let `X` be
a normal integral scheme locally of finite type over a field `k` whose generic point has dimension
`n + 2`, `L` and `N` invertible `𝒪_X`-modules, and `s`, `t` nonzero rational sections of `L` and
`N`. Then `c₁(N) ∩ div_L(s) = c₁(L) ∩ div_N(t)` in `CH_n(X)`. -/
theorem cyclesChernCap_rationalSectionDivisor_comm_of_isNormal (k : Type u) [Field k]
    {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (L N : X.Modules) [SheafOfModules.isInvertible X L] [SheafOfModules.isInvertible X N]
    {n : ℤ} (hX : genericPoint X ∈ pointsOfDimension X (n + 1 + 1))
    {U V : X.Opens}
    (s : _root_.SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ L.over U)
    (hU : Dense (U : Set X))
    (t : _root_.SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ N.over V)
    (hV : Dense (V : Set X)) :
    cyclesChernCap k N ⟨rationalSectionDivisor L s hU,
        rationalSectionDivisor_mem_cyclesOfDimension k L s hU hX⟩ =
      cyclesChernCap k L ⟨rationalSectionDivisor N t hV,
        rationalSectionDivisor_mem_cyclesOfDimension k N t hV hX⟩ := by
  classical
  let D_L : AlgebraicCycle X ℤ := rationalSectionDivisor L s hU
  let D_N : AlgebraicCycle X ℤ := rationalSectionDivisor N t hV
  have hDL_dim : D_L ∈ cyclesOfDimension X (n + 1) :=
    rationalSectionDivisor_mem_cyclesOfDimension k L s hU hX
  have hDN_dim : D_N ∈ cyclesOfDimension X (n + 1) :=
    rationalSectionDivisor_mem_cyclesOfDimension k N t hV hX
  -- Common open trivialization of `L` and `N` near any point `x : X`.
  have hex_triv : ∀ x : X, ∃ (W : X.Opens) (_ : x ∈ W)
      (_ : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ L.over W)
      (_ : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ N.over W), True := by
    intro x
    obtain ⟨W₁, e₁, hx₁⟩ := exists_mem_trivialization L x
    obtain ⟨W₂, e₂, hx₂⟩ := exists_mem_trivialization N x
    let W : X.Opens := W₁ ⊓ W₂
    have h₁ : W ≤ W₁ := inf_le_left
    have h₂ : W ≤ W₂ := inf_le_right
    have eL : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ L.over W :=
      (overEquiv W).fullyFaithfulFunctor.preimageIso
        (overEquivFunctorObjFreeIso W PUnit ≪≫
          TauCeti.SheafOfModules.freePUnitIsoUnit W.toScheme.ringCatSheaf ≪≫
          (nonempty_unitIsoRestrict_of_le h₁ ⟨TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e₁⟩).some ≪≫
          ((overFunctorEquiv W).app L).symm)
    have eN : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ N.over W :=
      (overEquiv W).fullyFaithfulFunctor.preimageIso
        (overEquivFunctorObjFreeIso W PUnit ≪≫
          TauCeti.SheafOfModules.freePUnitIsoUnit W.toScheme.ringCatSheaf ≪≫
          (nonempty_unitIsoRestrict_of_le h₂ ⟨TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e₂⟩).some ≪≫
          ((overFunctorEquiv W).app N).symm)
    exact ⟨W, ⟨hx₁, hx₂⟩, eL, eN, trivial⟩
  -- For each point `y`, supply the reference trivializations of the pullbacks of `L` and `N`
  -- to `cycleComponent X y` on dense opens used in the definition of `chernCapComponent`
  -- (written out explicitly from `exists_dense_open_trivialization`). `hr_indep` below is
  -- quantified over all references; these supplied ones are used in `F` and in `hpt`, so the
  -- component comparison uses the same references.
  let ULref : ∀ y : X, (cycleComponent X y).Opens := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj L)).choose
  let hULref : ∀ y : X, Dense (ULref y : Set (cycleComponent X y)) := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj L)).choose_spec.2.1
  let erefL : ∀ y : X, _root_.SheafOfModules.free
      (R := (cycleComponent X y).ringCatSheaf.over (ULref y)) PUnit ≅
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj L).over (ULref y) := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj L)).choose_spec.2.2.some
  let UNref : ∀ y : X, (cycleComponent X y).Opens := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj N)).choose
  let hUNref : ∀ y : X, Dense (UNref y : Set (cycleComponent X y)) := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj N)).choose_spec.2.1
  let erefN : ∀ y : X, _root_.SheafOfModules.free
      (R := (cycleComponent X y).ringCatSheaf.over (UNref y)) PUnit ≅
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj N).over (UNref y) := fun y =>
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X y)).obj N)).choose_spec.2.2.some
  -- Local-trivialization-independent rational function `r_y ∈ K(cycleComponent X y)ˣ`,
  -- for each pair of supplied reference trivializations.
  have hr_indep : ∀ (y : X) (hy : Order.coheight y = 1)
      {UL : (cycleComponent X y).Opens} (hUL : Dense (UL : Set (cycleComponent X y)))
      (e_refL : _root_.SheafOfModules.free (R := (cycleComponent X y).ringCatSheaf.over UL) PUnit ≅
        ((Scheme.Modules.pullback (cycleComponentι X y)).obj L).over UL)
      {UN : (cycleComponent X y).Opens} (hUN : Dense (UN : Set (cycleComponent X y)))
      (e_refN : _root_.SheafOfModules.free (R := (cycleComponent X y).ringCatSheaf.over UN) PUnit ≅
        ((Scheme.Modules.pullback (cycleComponentι X y)).obj N).over UN),
      ∃ r : (cycleComponent X y).functionFieldˣ,
        ∀ (W : X.Opens) (hyW : y ∈ W) [Nonempty W]
          (eL : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ L.over W)
          (eN : _root_.SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ N.over W),
          r = (tameResidue X y hy (trivializationGeneratorRationalUnit L s hU eL)⁻¹
                (trivializationGeneratorRationalUnit N t hV eN)⁻¹)⁻¹ *
            (chernCapLocalUnit N y hUN e_refN hyW eN) ^ (D_L y) *
            (chernCapLocalUnit L y hUL e_refL hyW eL) ^ (- D_N y) := by
    intro y hy UL hUL e_refL UN hUN e_refN
    obtain ⟨W₀, hyW₀, eL₀, eN₀, -⟩ := hex_triv y
    have : Nonempty W₀ := ⟨⟨y, hyW₀⟩⟩
    refine ⟨(tameResidue X y hy (trivializationGeneratorRationalUnit L s hU eL₀)⁻¹
          (trivializationGeneratorRationalUnit N t hV eN₀)⁻¹)⁻¹ *
        (chernCapLocalUnit N y hUN e_refN hyW₀ eN₀) ^ (D_L y) *
        (chernCapLocalUnit L y hUL e_refL hyW₀ eL₀) ^ (- D_N y), fun W hyW _ eL eN => ?_⟩
    let O : X.Opens := W₀ ⊓ W
    have hyO : y ∈ O := ⟨hyW₀, hyW⟩
    have : Nonempty O := ⟨⟨y, hyO⟩⟩
    have : Nonempty ((cycleComponentι X y) ⁻¹ᵁ O : (cycleComponent X y).Opens) :=
      ⟨⟨genericPoint (cycleComponent X y), by
        have hgen : cycleComponentι X y (genericPoint (cycleComponent X y)) = y :=
          Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton y
        change cycleComponentι X y (genericPoint (cycleComponent X y)) ∈ O
        rwa [hgen]⟩⟩
    obtain ⟨uL, huL, -⟩ := existsUnique_map_trivializationGenerator_eq_smul L eL₀ eL
      (homOfLE inf_le_left) (homOfLE inf_le_right)
    obtain ⟨uN, huN, -⟩ := existsUnique_map_trivializationGenerator_eq_smul N eN₀ eN
      (homOfLE inf_le_left) (homOfLE inf_le_right)
    have hratL := congrArg (rationalFunction L s hU O) huL
    rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
      ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit] at hratL
    have hratN := congrArg (rationalFunction N t hV O) huN
    rw [rationalFunction_smul, rationalFunction_map, rationalFunction_map,
      ← coe_trivializationGeneratorRationalUnit, ← coe_trivializationGeneratorRationalUnit] at hratN
    have hf_eq : (trivializationGeneratorRationalUnit L s hU eL)⁻¹ =
        Units.map (X.germToFunctionField O).hom uL *
          (trivializationGeneratorRationalUnit L s hU eL₀)⁻¹ := by
      have h1 : trivializationGeneratorRationalUnit L s hU eL₀ =
          Units.map (X.germToFunctionField O).hom uL *
            trivializationGeneratorRationalUnit L s hU eL := Units.ext hratL
      rw [h1, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
    have hg_eq : (trivializationGeneratorRationalUnit N t hV eN)⁻¹ =
        Units.map (X.germToFunctionField O).hom uN *
          (trivializationGeneratorRationalUnit N t hV eN₀)⁻¹ := by
      have h1 : trivializationGeneratorRationalUnit N t hV eN₀ =
          Units.map (X.germToFunctionField O).hom uN *
            trivializationGeneratorRationalUnit N t hV eN := Units.ext hratN
      rw [h1, mul_inv_rev, mul_left_comm, mul_inv_cancel, mul_one]
    have hDL_y : D_L y =
        X.ord ((trivializationGeneratorRationalUnit L s hU eL₀)⁻¹ : X.functionFieldˣ) y :=
      rationalSectionDivisor_apply L s hU eL₀ hyW₀
    have hDN_y : D_N y =
        X.ord ((trivializationGeneratorRationalUnit N t hV eN)⁻¹ : X.functionFieldˣ) y :=
      rationalSectionDivisor_apply N t hV eN hyW
    have htame1 := tameResidue_mul_germ_left hy hyO uL
      (trivializationGeneratorRationalUnit L s hU eL₀)⁻¹
      (trivializationGeneratorRationalUnit N t hV eN)⁻¹
    have htame2 := tameResidue_mul_germ_right hy hyO uN
      (trivializationGeneratorRationalUnit L s hU eL₀)⁻¹
      (trivializationGeneratorRationalUnit N t hV eN₀)⁻¹
    have hsigN := chernCapLocalUnit_eq_mul N y hUN e_refN hyO (homOfLE inf_le_left) (homOfLE inf_le_right)
      eN₀ eN uN huN
    have hsigL := chernCapLocalUnit_eq_mul L y hUL e_refL hyO (homOfLE inf_le_left) (homOfLE inf_le_right)
      eL₀ eL uL huL
    rw [hf_eq, htame1, ← hDN_y, hg_eq, htame2, hsigN, hsigL, ← hDL_y]
    have hcancel : ∀ {G : Type u} [CommGroup G] (T a b cN cL : G) (dL dN : ℤ),
        T⁻¹ * cN ^ dL * cL ^ (-dN) =
        (a ^ (-dN) * (b ^ dL * T))⁻¹ * (b * cN) ^ dL * (a * cL) ^ (-dN) := by
      intro G _ T a b cN cL dL dN
      rw [mul_inv_rev, mul_inv_rev, mul_zpow, mul_zpow, zpow_neg, zpow_neg, inv_inv]
      have h1 : T⁻¹ * (b ^ dL)⁻¹ * a ^ dN * (b ^ dL * cN ^ dL) * ((a ^ dN)⁻¹ * (cL ^ dN)⁻¹) =
          T⁻¹ * cN ^ dL * (cL ^ dN)⁻¹ * ((b ^ dL)⁻¹ * b ^ dL) * (a ^ dN * (a ^ dN)⁻¹) := by
        ac_rfl
      rw [h1, inv_mul_cancel, mul_inv_cancel, mul_one, mul_one]
    exact hcancel _ _ _ _ _ _ _
  let ι := {y : X // D_L y ≠ 0 ∨ D_N y ≠ 0}
  have hcoh_ι : ∀ y : ι, Order.coheight y.1 = 1 := fun y => by
    obtain ⟨W, hyW, eL, eN, -⟩ := hex_triv y.1
    have : Nonempty W := ⟨⟨y.1, hyW⟩⟩
    rcases y.2 with h1 | h2
    · rw [show D_L y.1 = X.ord ((trivializationGeneratorRationalUnit L s hU eL)⁻¹ : X.functionFieldˣ) y.1
        from rationalSectionDivisor_apply L s hU eL hyW] at h1
      by_contra h; exact h1 (X.ord_eq_zero_of_coheight_neq_one h _)
    · rw [show D_N y.1 = X.ord ((trivializationGeneratorRationalUnit N t hV eN)⁻¹ : X.functionFieldˣ) y.1
        from rationalSectionDivisor_apply N t hV eN hyW] at h2
      by_contra h; exact h2 (X.ord_eq_zero_of_coheight_neq_one h _)
  let F : RatEquivFamily X n :=
    { ι := ι
      W := fun y => cycleComponent X y.1
      i := fun y => cycleComponentι X y.1
      genericPoint_mem := fun y => by
        apply genericPoint_cycleComponent_mem_pointsOfDimension
        rcases y.2 with h1 | h2
        · exact mem_cyclesOfDimension_iff.mp hDL_dim h1
        · exact mem_cyclesOfDimension_iff.mp hDN_dim h2
      r := fun y => (hr_indep y.1 (hcoh_ι y) (hULref y.1) (erefL y.1)
        (hUNref y.1) (erefN y.1)).choose
      locallyFinite := fun z => by
        obtain ⟨sl, hsl, hfinl⟩ := D_L.supportLocallyFiniteWithinDomain z trivial
        obtain ⟨sn, hsn, hfinn⟩ := D_N.supportLocallyFiniteWithinDomain z trivial
        obtain ⟨O, hOs, hO, hzO⟩ := mem_nhds_iff.mp (Filter.inter_mem hsl hsn)
        refine ⟨O, hO.mem_nhds hzO, ((hfinl.union hfinn).preimage Subtype.val_injective.injOn).subset ?_⟩
        rintro y ⟨w, hw_range, hwO⟩
        have hsupp : Set.range (cycleComponentι X y.1) = closure {y.1} := by
          change Set.range (Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨closure {y.1}, isClosed_closure⟩).subschemeι = _
          rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        have hyw : y.1 ⤳ w := specializes_iff_mem_closure.mpr (hsupp ▸ hw_range)
        have hyO : y.1 ∈ O := hyw.mem_open hO hwO
        rcases y.2 with h1 | h2
        · exact Or.inl ⟨(hOs hyO).1, h1⟩
        · exact Or.inr ⟨(hOs hyO).2, h2⟩ }
  rw [cyclesChernCap, cyclesChernCap, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    cycleClass_eq_cycleClass_iff]
  refine mem_ratEquiv_iff.mpr ⟨F, Function.locallyFinsuppWithin.ext fun z => ?_⟩
  change F.cycle z = chernCapCycle N D_L z - chernCapCycle L D_N z
  by_cases hz : Order.coheight z = 2
  · obtain ⟨O, hzO, eL, eN, -⟩ := hex_triv z
    have : Nonempty O := ⟨⟨z, hzO⟩⟩
    let f_z : X.functionFieldˣ := (trivializationGeneratorRationalUnit L s hU eL)⁻¹
    let g_z : X.functionFieldˣ := (trivializationGeneratorRationalUnit N t hV eN)⁻¹
    obtain ⟨sf, hsf, hfinf⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord f_z z
    obtain ⟨sg, hsg, hfing⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord g_z z
    obtain ⟨O', hO'sub, hO'open, hzO'⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (Filter.inter_mem hsf hsg) (O.isOpen.mem_nhds hzO))
    have hfin_fg : (O' ∩ {y : X | X.ord (f_z : X.functionField) y ≠ 0 ∨
        X.ord (g_z : X.functionField) y ≠ 0}).Finite := by
      refine (hfinf.union hfing).subset fun y hy => ?_
      rcases hy.2 with h1 | h2
      · exact Or.inl ⟨(hO'sub hy.1).1.1, h1⟩
      · exact Or.inr ⟨(hO'sub hy.1).1.2, h2⟩
    let S₀ : Finset X := hfin_fg.toFinset
    have hS₀_coh : ∀ y ∈ S₀, Order.coheight y = 1 := fun y hy => by
      rcases (hfin_fg.mem_toFinset.mp hy).2 with h1 | h2
      · by_contra h; exact h1 (X.ord_eq_zero_of_coheight_neq_one h _)
      · by_contra h; exact h2 (X.ord_eq_zero_of_coheight_neq_one h _)
    have hS₀_supp : ∀ y : X, y ⤳ z →
        (X.ord (f_z : X.functionField) y ≠ 0 ∨ X.ord (g_z : X.functionField) y ≠ 0) → y ∈ S₀ :=
      fun y hyz h => hfin_fg.mem_toFinset.mpr ⟨hyz.mem_open hO'open hzO', h⟩
    have hS₀_in_O : ∀ y ∈ S₀, y ∈ O := fun y hy => (hO'sub (hfin_fg.mem_toFinset.mp hy).1).2
    have hS₀_in_ι : ∀ y ∈ S₀, D_L y ≠ 0 ∨ D_N y ≠ 0 := fun y hy => by
      have hyO : y ∈ O := hS₀_in_O y hy
      rw [show D_L y = X.ord (f_z : X.functionField) y from rationalSectionDivisor_apply L s hU eL hyO,
        show D_N y = X.ord (g_z : X.functionField) y from rationalSectionDivisor_apply N t hV eN hyO]
      exact (hfin_fg.mem_toFinset.mp hy).2
    -- Rewrite `F.cycle z` as a sum over `S₀`.
    have hF_sum : F.cycle z = ∑ y : S₀, F.component ⟨y.1, hS₀_in_ι y.1 y.2⟩ z := by
      rw [RatEquivFamily.cycle_apply]
      let T : Finset ι := S₀.attach.image fun y => ⟨y.1, hS₀_in_ι y.1 y.2⟩
      have hT : (Function.support fun y : ι => F.component y z) ⊆ (T : Set ι) := by
        intro y hy
        have hz_range : z ∈ Set.range (cycleComponentι X y.1) := by
          by_contra hnot
          exact hy (F.component_apply_eq_zero_of_notMem_range y hnot)
        have hsupp : Set.range (cycleComponentι X y.1) = closure {y.1} := by
          change Set.range (Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨closure {y.1}, isClosed_closure⟩).subschemeι = _
          rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        have hyz : y.1 ⤳ z := specializes_iff_mem_closure.mpr (hsupp ▸ hz_range)
        have hyO : y.1 ∈ O := (hO'sub (hyz.mem_open hO'open hzO')).2
        have hyS₀ : y.1 ∈ S₀ := hS₀_supp y.1 hyz (by
          rw [← rationalSectionDivisor_apply L s hU eL hyO,
            ← rationalSectionDivisor_apply N t hV eN hyO]
          exact y.2)
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨y.1, hyS₀⟩, Finset.mem_attach _ _, rfl⟩)
      rw [finsum_eq_sum_of_support_subset _ hT, Finset.sum_image (by
        intro y₁ _ y₂ _ heq; exact Subtype.ext (congrArg (fun a : ι => a.1) heq)),
        ← Finset.univ_eq_attach]
    -- Rewrite `chernCapCycle N D_L z` and `chernCapCycle L D_N z` as sums over `S₀`.
    have hCN_sum : chernCapCycle N D_L z = ∑ y : S₀, D_L y.1 * chernCapComponent N y.1 z := by
      rw [chernCapCycle_apply]
      have hsub : (Function.support fun y : X => D_L y * chernCapComponent N y z) ⊆ (S₀ : Set X) := by
        intro y hy
        have h1 : D_L y ≠ 0 := left_ne_zero_of_mul hy
        have h2 : chernCapComponent N y z ≠ 0 := right_ne_zero_of_mul hy
        have hz_range : z ∈ Set.range (cycleComponentι X y) := by
          by_contra hnot
          exact h2 (AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hnot)
        have hsupp : Set.range (cycleComponentι X y) = closure {y} := by
          change Set.range (Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨closure {y}, isClosed_closure⟩).subschemeι = _
          rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        have hyz : y ⤳ z := specializes_iff_mem_closure.mpr (hsupp ▸ hz_range)
        have hyO : y ∈ O := (hO'sub (hyz.mem_open hO'open hzO')).2
        exact Finset.mem_coe.mpr (hS₀_supp y hyz
          (Or.inl (by rwa [← rationalSectionDivisor_apply L s hU eL hyO])))
      rw [finsum_eq_sum_of_support_subset _ hsub, ← Finset.sum_attach S₀, ← Finset.univ_eq_attach]
    have hCL_sum : chernCapCycle L D_N z = ∑ y : S₀, D_N y.1 * chernCapComponent L y.1 z := by
      rw [chernCapCycle_apply]
      have hsub : (Function.support fun y : X => D_N y * chernCapComponent L y z) ⊆ (S₀ : Set X) := by
        intro y hy
        have h1 : D_N y ≠ 0 := left_ne_zero_of_mul hy
        have h2 : chernCapComponent L y z ≠ 0 := right_ne_zero_of_mul hy
        have hz_range : z ∈ Set.range (cycleComponentι X y) := by
          by_contra hnot
          exact h2 (AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hnot)
        have hsupp : Set.range (cycleComponentι X y) = closure {y} := by
          change Set.range (Scheme.IdealSheafData.vanishingIdeal
            (X := X) ⟨closure {y}, isClosed_closure⟩).subschemeι = _
          rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          rfl
        have hyz : y ⤳ z := specializes_iff_mem_closure.mpr (hsupp ▸ hz_range)
        have hyO : y ∈ O := (hO'sub (hyz.mem_open hO'open hzO')).2
        exact Finset.mem_coe.mpr (hS₀_supp y hyz
          (Or.inr (by rwa [← rationalSectionDivisor_apply N t hV eN hyO])))
      rw [finsum_eq_sum_of_support_subset _ hsub, ← Finset.sum_attach S₀, ← Finset.univ_eq_attach]
    -- Pointwise identity for every `y : S₀`!
    have hpt : ∀ y : S₀,
        F.component ⟨y.1, hS₀_in_ι y.1 y.2⟩ z =
          (D_L y.1 * chernCapComponent N y.1 z - D_N y.1 * chernCapComponent L y.1 z) -
            (haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
             AlgebraicCycle.map (cycleComponentι X y.1) height height
              (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f_z g_z)) z) := by
      intro y
      have : IsLocallyNoetherian (cycleComponent X y.1) :=
        LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
      have hyO : y.1 ∈ O := hS₀_in_O y.1 y.2
      rw [RatEquivFamily.component_def]
      have hr_eq : F.r ⟨y.1, hS₀_in_ι y.1 y.2⟩ =
          (tameResidue X y.1 (hS₀_coh y.1 y.2) f_z g_z)⁻¹ *
            (chernCapLocalUnit N y.1 (hUNref y.1) (erefN y.1) hyO eN) ^ (D_L y.1) *
            (chernCapLocalUnit L y.1 (hULref y.1) (erefL y.1) hyO eL) ^ (- D_N y.1) :=
        (hr_indep y.1 (hcoh_ι ⟨y.1, hS₀_in_ι y.1 y.2⟩) (hULref y.1) (erefL y.1)
          (hUNref y.1) (erefN y.1)).choose_spec O hyO eL eN
      change AlgebraicCycle.map (cycleComponentι X y.1) height height
        (AlgebraicCycle.div (F.r ⟨y.1, hS₀_in_ι y.1 y.2⟩)) z = _
      rw [hr_eq, chernCapComponent_eq_map_div_chernCapLocalUnit k N eN hyO hzO,
        chernCapComponent_eq_map_div_chernCapLocalUnit k L eL hyO hzO]
      by_cases hz_range : z ∈ Set.range (cycleComponentι X y.1)
      · obtain ⟨w, rfl⟩ := hz_range
        rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
          AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
          AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
          AlgebraicCycle.map_height_apply_of_isClosedImmersion, AlgebraicCycle.div_apply,
          Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _),
          Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _),
          Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
          Scheme.ord_inv, Scheme.ord_zpow, Scheme.ord_zpow]
        ring
      · simp [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hz_range]
    rw [hF_sum, hCN_sum, hCL_sum]
    calc (∑ y : S₀, F.component ⟨y.1, hS₀_in_ι y.1 y.2⟩ z)
        = ∑ y : S₀, ((D_L y.1 * chernCapComponent N y.1 z - D_N y.1 * chernCapComponent L y.1 z) -
            (haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
             AlgebraicCycle.map (cycleComponentι X y.1) height height
              (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f_z g_z)) z)) :=
          Finset.sum_congr rfl fun y _ => hpt y
      _ = (∑ y : S₀, (D_L y.1 * chernCapComponent N y.1 z - D_N y.1 * chernCapComponent L y.1 z)) -
          (∑ y : S₀,
            haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
            AlgebraicCycle.map (cycleComponentι X y.1) height height
              (AlgebraicCycle.div (tameResidue X y.1 (hS₀_coh y.1 y.2) f_z g_z)) z) :=
          Finset.sum_sub_distrib _ _
      _ = (∑ y : S₀, D_L y.1 * chernCapComponent N y.1 z) -
          (∑ y : S₀, D_N y.1 * chernCapComponent L y.1 z) := by
          rw [finset_sum_tameResidue_eq_zero k z hz f_z g_z S₀ hS₀_coh hS₀_supp, sub_zero,
            Finset.sum_sub_distrib]
  · have hz_not : z ∉ pointsOfDimension X n :=
      mt (mem_pointsOfDimension_iff_coheight_eq_two k hX z).mp hz
    have hF0 : F.cycle z = 0 :=
      ratEquivFamily_cycle_eq_zero_of_notMem_pointsOfDimension k F hz_not
    have hCN0 : chernCapCycle N D_L z = 0 := by
      by_contra hne
      have hmem : chernCapCycle N D_L ∈ cyclesOfDimension X n :=
        (cyclesChernCapCycle k N ⟨D_L, hDL_dim⟩).2
      exact hz_not (mem_cyclesOfDimension_iff.mp hmem hne)
    have hCL0 : chernCapCycle L D_N z = 0 := by
      by_contra hne
      have hmem : chernCapCycle L D_N ∈ cyclesOfDimension X n :=
        (cyclesChernCapCycle k L ⟨D_N, hDN_dim⟩).2
      exact hz_not (mem_cyclesOfDimension_iff.mp hmem hne)
    rw [hF0, hCN0, hCL0, sub_self]

end NormalCase

end HodgeAtoms.Chow.FirstChernCapCommute
