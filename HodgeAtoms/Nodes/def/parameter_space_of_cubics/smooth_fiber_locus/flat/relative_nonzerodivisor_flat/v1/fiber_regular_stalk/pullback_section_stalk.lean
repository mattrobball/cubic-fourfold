module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.restriction_pullback_unit
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.structure_sheaf_stalk_unit
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.pullback_scalar_multiplication
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.section_germ_trivialization_public.section_germ_trivialization
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.api

/-! # Pulling a section through a local trivialization on stalks -/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace HodgeAtoms

noncomputable section

@[expose] public section

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.restriction_comparison"]
noncomputable def pullback_section_stalk_restriction_comparison
    {X Y : Scheme} (g : Y ⟶ X) (U : X.Opens) (M : X.Modules) :
    ((Modules.pullback g).obj M).restrict (g ⁻¹ᵁ U).ι ≅
      (Modules.pullback (g ∣_ U)).obj (M.restrict U.ι) :=
  (Modules.restrictFunctorIsoPullback (g ⁻¹ᵁ U).ι).app ((Modules.pullback g).obj M) ≪≫
    (Modules.pullbackComp (g ⁻¹ᵁ U).ι g).app M ≪≫
    (Modules.pullbackCongr (morphismRestrict_ι g U).symm).app M ≪≫
    ((Modules.pullbackComp (g ∣_ U) U.ι).app M).symm ≪≫
    (Modules.pullback (g ∣_ U)).mapIso ((Modules.restrictFunctorIsoPullback U.ι).app M).symm

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.local_trivialization", no_expose]
noncomputable def pullback_section_stalk_local_trivialization
    {X Y : Scheme} (g : Y ⟶ X) (L : X.Modules) (U : X.Opens)
    (E : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    ((Modules.pullback g).obj L).restrict (g ⁻¹ᵁ U).ι ≅
      SheafOfModules.unit (g ⁻¹ᵁ U).toScheme.ringCatSheaf :=
  (Modules.unitIsoRestrictPullback g le_rfl E.symm).symm

end

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.local_trivialization_hom"]
theorem pullback_section_stalk_local_trivialization_hom
    {X Y : Scheme} (g : Y ⟶ X) (L : X.Modules) (U : X.Opens)
    (E : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    let h := g ∣_ U
    let T := pullback_section_stalk_restriction_comparison g U
    let uh : (Modules.pullback h).obj (SheafOfModules.unit U.toScheme.ringCatSheaf) ⟶
        SheafOfModules.unit (g ⁻¹ᵁ U).toScheme.ringCatSheaf :=
      ((Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom)
    (pullback_section_stalk_local_trivialization g L U E).hom =
      (T L).hom ≫ (Modules.pullback h).map E.hom ≫ uh := by
  show (pullback_section_stalk_local_trivialization g L U E).hom =
    (pullback_section_stalk_restriction_comparison g U L).hom ≫
      (Modules.pullback (g ∣_ U)).map E.hom ≫
      ((Modules.pullbackPushforwardAdjunction (g ∣_ U)).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit (g ∣_ U).toRingCatSheafHom)
  have hr : g.resLE U (g ⁻¹ᵁ U) le_rfl = g ∣_ U :=
    AlgebraicGeometry.Scheme.Hom.resLE_eq_morphismRestrict g
  have huh : ((Modules.pullbackPushforwardAdjunction (g ∣_ U)).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit (g ∣_ U).toRingCatSheafHom) =
      (Modules.pullbackObjUnitIso (g ∣_ U)).hom := by
    rw [← Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
    exact Equiv.symm_apply_apply _ _
  have hL : (pullback_section_stalk_local_trivialization g L U E).hom =
      (AlgebraicGeometry.Scheme.Modules.restrictPullbackIso g U (g ⁻¹ᵁ U) le_rfl).hom.app L ≫
        (Modules.pullback (g.resLE U (g ⁻¹ᵁ U) le_rfl)).map E.hom ≫
        (Modules.pullbackObjUnitIso (g.resLE U (g ⁻¹ᵁ U) le_rfl)).hom := by
    show (Modules.unitIsoRestrictPullback g le_rfl E.symm).inv = _
    exact unitIsoRestrictPullback_symm_inv g L U E
  rw [hL, Modules.restrictPullbackIso_hom_app, Modules.pullbackObjUnitIso_hom, huh,
    Modules.pullbackObjUnitIso_hom]
  have hgen : ∀ (k : (g ⁻¹ᵁ U).toScheme ⟶ U.toScheme)
      (p : (g ⁻¹ᵁ U).ι ≫ g = k ≫ U.ι) (hk : k = g ∣_ U),
      ((Modules.restrictFunctorIsoPullback (g ⁻¹ᵁ U).ι).hom.app
          ((Modules.pullback g).obj L) ≫
          (Modules.pullbackComp (g ⁻¹ᵁ U).ι g).hom.app L ≫
          (Modules.pullbackCongr p).hom.app L ≫
          (Modules.pullbackComp k U.ι).inv.app L ≫
          (Modules.pullback k).map
            ((Modules.restrictFunctorIsoPullback U.ι).inv.app L)) ≫
        (Modules.pullback k).map E.hom ≫
        SheafOfModules.pullbackObjUnitToUnit k.toRingCatSheafHom =
      (pullback_section_stalk_restriction_comparison g U L).hom ≫
        (Modules.pullback (g ∣_ U)).map E.hom ≫
        SheafOfModules.pullbackObjUnitToUnit (g ∣_ U).toRingCatSheafHom := by
    intro k p hk
    cases hk
    rfl
  exact hgen _ _ hr

public section

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.linear_trivialization"]
noncomputable def pullback_section_stalk_linear_trivialization
    {X : Scheme} (L : X.Modules) (U : X.Opens)
    (E : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (x : U.toScheme) :
    let : Module (X.presheaf.stalk (U.ι x)) (L.presheaf.stalk (U.ι x)) := by
      change Module (X.presheaf.stalk (U.ι x))
        ↑(TopCat.Presheaf.stalk
          (show _root_.PresheafOfModules
            (X.presheaf ⋙ forget₂ CommRingCat RingCat) from L.val).presheaf (U.ι x))
      infer_instance
    L.presheaf.stalk (U.ι x) ≃ₗ[X.presheaf.stalk (U.ι x)] X.presheaf.stalk (U.ι x) := by
  intro instL
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let c : OX.presheaf.stalk (U.ι x) ≅ AddCommGrpCat.of (X.presheaf.stalk (U.ι x)) :=
    (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
      ((OpenNhds.inclusion (U.ι x)).op ⋙ X.presheaf)).symm
  let e := ((Modules.restrictStalkNatIso U.ι x).app L).symm ≪≫
    (Modules.toPresheaf U.toScheme ⋙ TopCat.Presheaf.stalkFunctor Ab x).mapIso
      (E ≪≫ (Modules.restrictUnitIso U.ι).symm) ≪≫
    (Modules.restrictStalkNatIso U.ι x).app OX ≪≫ c
  exact
    { toFun := ConcreteCategory.hom e.hom
      invFun := ConcreteCategory.hom e.inv
      left_inv := by intro v; exact congrArg (fun q => q v) e.hom_inv_id
      right_inv := by intro v; exact congrArg (fun q => q v) e.inv_hom_id
      map_add' := by intro a b; exact map_add (ConcreteCategory.hom e.hom) a b
      map_smul' := by
        intro r v
        exact (section_germ_trivialization X L
          (PresheafOfModules.sectionsMk (fun _ ↦ 0) (by intros; exact map_zero _))
          U E x).1 r v }

end

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.stalk_identity"]
theorem pullback_section_stalk_identity
    {Y : Scheme} (M N : Y.Modules) (W : Y.Opens) (z : W.toScheme)
    (E : N.restrict W.ι ≅ SheafOfModules.unit W.toScheme.ringCatSheaf)
    (f : M ⟶ N) (u : M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (b : Γ(W.toScheme, ⊤)) [IsIso u] :
    let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    let μ := (SheafOfModules.unit W.toScheme.ringCatSheaf).unitHomEquiv.symm
      (PresheafOfModules.sectionsMk
        (fun Q ↦ W.toScheme.presheaf.map
          (homOfLE (show Q.unop ≤ ⊤ from le_top)).op b)
        (by
          intro Q R k
          change W.toScheme.presheaf.map k
            (W.toScheme.presheaf.map (homOfLE (show Q.unop ≤ ⊤ from le_top)).op b) = _
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl))
    let c : OY.presheaf.stalk (W.ι z) ≅ AddCommGrpCat.of (Y.presheaf.stalk (W.ι z)) :=
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((OpenNhds.inclusion (W.ι z)).op ⋙ Y.presheaf)).symm
    let eps := pullback_section_stalk_linear_trivialization N W E z
    (Modules.restrictFunctor W.ι).map f ≫ E.hom =
        (Modules.restrictFunctor W.ι).map u ≫ (Modules.restrictUnitIso W.ι).hom ≫ μ →
    ∀ v : M.presheaf.stalk (W.ι z),
      eps ((TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map f.mapPresheaf v) =
        Y.presheaf.germ (W.ι ''ᵁ ⊤) (W.ι z) (by exact ⟨z, trivial, rfl⟩)
          ((W.ι.appIso ⊤).inv b) *
        c.hom ((TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map u.mapPresheaf v) := by
  intro OY μ c eps hsheaf v
  let q : OY ⟶ N := inv u ≫ f
  let τ : N.sections := N.unitHomEquiv q
  have hq : u ≫ q = f := by simp [q]
  have hlocal : (Modules.restrictFunctor W.ι).map q ≫ E.hom =
      (Modules.restrictUnitIso W.ι).hom ≫ μ := by
    apply (cancel_epi ((Modules.restrictFunctor W.ι).map u)).mp
    simpa only [← Functor.map_comp_assoc, hq] using hsheaf
  have hvalue : E.hom.app ⊤
      ((N.restrictAppIso W.ι ⊤).inv (τ.val (op (W.ι ''ᵁ ⊤)))) = b := by
    have hv := congrArg
      (fun k : OY.restrict W.ι ⟶ SheafOfModules.unit W.toScheme.ringCatSheaf ↦
        k.app ⊤ ((OY.restrictAppIso W.ι ⊤).inv (1 : Γ(Y, W.ι ''ᵁ ⊤)))) hlocal
    change E.hom.app ⊤
        ((N.restrictAppIso W.ι ⊤).inv (q.app (W.ι ''ᵁ ⊤) (1 : Γ(Y, W.ι ''ᵁ ⊤)))) =
      (W.ι.appIso ⊤).hom 1 * W.toScheme.presheaf.map (homOfLE le_top).op b at hv
    simp only [map_one, one_mul, homOfLE_refl, op_id] at hv
    exact hv.trans (ConcreteCategory.congr_hom (W.toScheme.presheaf.map_id (op ⊤)) b)
  have hs := (section_germ_trivialization Y N τ W E z).2.2
    (c.hom ((TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map u.mapPresheaf v))
  change eps ((c.inv ≫ (TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map
      (show OY ⟶ N from N.unitHomEquiv.symm τ).mapPresheaf)
      (c.hom ((TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map u.mapPresheaf v))) =
    c.hom ((TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map u.mapPresheaf v) *
      Y.presheaf.germ (W.ι ''ᵁ ⊤) (W.ι z) _
        ((W.ι.appIso ⊤).inv (E.hom.app ⊤
          ((N.restrictAppIso W.ι ⊤).inv (τ.val (op (W.ι ''ᵁ ⊤)))))) at hs
  have hτ : N.unitHomEquiv.symm τ = q := N.unitHomEquiv.symm_apply_apply q
  rw [hτ, hvalue] at hs
  simp only [ConcreteCategory.comp_apply] at hs
  rw [show c.inv (c.hom
      ((TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map u.mapPresheaf v)) =
      (TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map u.mapPresheaf v from
    ConcreteCategory.congr_hom c.hom_inv_id _] at hs
  have hmap : (TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map u.mapPresheaf ≫
      (TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map q.mapPresheaf =
      (TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map f.mapPresheaf := by
    rw [← Functor.map_comp]
    exact congrArg (fun k : M ⟶ N ↦
      (TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map k.mapPresheaf) hq
  have hmapv := ConcreteCategory.congr_hom hmap v
  change (TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map q.mapPresheaf
      ((TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map u.mapPresheaf v) =
      (TopCat.Presheaf.stalkFunctor Ab (W.ι z)).map f.mapPresheaf v at hmapv
  exact (congrArg eps hmapv.symm).trans (hs.trans (mul_comm _ _))

/- The stalk equivalence in the conclusion is the one induced by the actual
   pullback of `E` to the inverse image of `U`.  The explicit chain records
   the restriction/pullback pseudofunctor comparisons and the canonical
   restriction-stalk comparison; it is not an arbitrary existential witness. -/
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk"]
theorem pullback_section_stalk
    {X Y : Scheme} (g : Y ⟶ X) (L : X.Modules) (σ : L.sections)
    (U : X.Opens)
    (E : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (y : Y) (hy : g.base y ∈ U) :
    let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    let gOX : Y.Modules := (Scheme.Modules.pullback g).obj OX
    let gL : Y.Modules := (Scheme.Modules.pullback g).obj L
    let B := X.presheaf.stalk (g.base y)
    let C := Y.presheaf.stalk y
    let ψ : B →+* C := (g.stalkMap y).hom
    let V := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
    let σU := (L.restrictAppIso U.ι ⊤).inv (σ.val (op V))
    let : Module C (gOX.presheaf.stalk y) := by
      change Module (Y.presheaf.stalk y)
        ↑(TopCat.Presheaf.stalk
          (show _root_.PresheafOfModules
            (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from gOX.val).presheaf y)
      infer_instance
    let : Module C (gL.presheaf.stalk y) := by
      change Module (Y.presheaf.stalk y)
        ↑(TopCat.Presheaf.stalk
          (show _root_.PresheafOfModules
            (Y.presheaf ⋙ forget₂ CommRingCat RingCat) from gL.val).presheaf y)
      infer_instance
    let t : B := X.presheaf.germ V (g.base y)
      (by exact ⟨⟨g.base y, hy⟩, trivial, rfl⟩)
      ((U.ι.appIso ⊤).inv (E.hom.app ⊤ σU))
    let m : OX ⟶ L := L.unitHomEquiv.symm σ
    let gm : gOX ⟶ gL := (Scheme.Modules.pullback g).map m
    let unit_map : gOX ⟶ OY :=
      ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)
    let c : OY.presheaf.stalk y ≅ AddCommGrpCat.of C :=
      (preservesColimitIso (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat)
        ((OpenNhds.inclusion y).op ⋙ Y.presheaf)).symm
    let W : Y.Opens := g ⁻¹ᵁ U
    let z : W.toScheme := ⟨y, hy⟩
    let EW := pullback_section_stalk_local_trivialization g L U E
    let eps := pullback_section_stalk_linear_trivialization gL W EW z
    ∃ (lam : gOX.presheaf.stalk y ≃ₗ[C] C),
      (∀ v : gOX.presheaf.stalk y,
        c.hom ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
          unit_map.mapPresheaf v) = lam v) ∧
      ∀ v : gOX.presheaf.stalk y,
        eps ((TopCat.Presheaf.stalkFunctor AddCommGrpCat y).map
          gm.mapPresheaf v) = ψ t * lam v := by
  intro OX OY gOX gL B C ψ V σU instOX instL t m gm ug c W z EW eps
  have hT := restriction_pullback_unit g U
  extract_lets i j h T at hT
  let μ := fun (Z : Scheme) (a : Γ(Z, ⊤)) ↦
    (SheafOfModules.unit Z.ringCatSheaf).unitHomEquiv.symm
      (PresheafOfModules.sectionsMk
        (fun Q ↦ Z.presheaf.map (homOfLE (show Q.unop ≤ ⊤ from le_top)).op a)
        (by
          intro Q R k
          change Z.presheaf.map k
            (Z.presheaf.map (homOfLE (show Q.unop ≤ ⊤ from le_top)).op a) = _
          rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
          rfl))
  let a : Γ(U.toScheme, ⊤) := E.hom.app ⊤ σU
  let b : Γ(W.toScheme, ⊤) := h.appTop a
  have hm : (Modules.restrictFunctor U.ι).map m ≫ E.hom =
      (Modules.restrictUnitIso U.ι).hom ≫ μ U.toScheme a := by
    ext Q s
    change Γ(X, U.ι ''ᵁ Q) at s
    let sL : Γ(L, U.ι ''ᵁ Q) := σ.val (op (U.ι ''ᵁ Q))
    change E.hom.app Q
      ((L.restrictAppIso U.ι Q).inv (s • sL)) =
      (U.ι.appIso Q).hom s * U.toScheme.presheaf.map (homOfLE le_top).op a
    have ht := congrArg
      (fun f : Γ(L, U.ι ''ᵁ Q) ⟶ Γ(L.restrict U.ι, Q) ↦
        f (σ.val (op (U.ι ''ᵁ Q))))
      (Modules.smul_restrictAppIso_inv U.ι L Q s)
    change (L.restrictAppIso U.ι Q).inv (s • sL) =
      (U.ι.appIso Q).hom s •
        (L.restrictAppIso U.ι Q).inv (σ.val (op (U.ι ''ᵁ Q))) at ht
    rw [ht, Modules.Hom.app_smul]
    congr 1
    have hsec : (L.restrict U.ι).presheaf.map (homOfLE (show Q ≤ ⊤ from le_top)).op σU =
        (L.restrictAppIso U.ι Q).inv (σ.val (op (U.ι ''ᵁ Q))) := by
      exact PresheafOfModules.sections_property σ
        (U.ι.opensFunctor.map (homOfLE (show Q ≤ ⊤ from le_top))).op
    rw [← hsec]
    exact ConcreteCategory.congr_hom
      (E.hom.mapPresheaf.naturality (homOfLE (show Q ≤ ⊤ from le_top)).op) σU
  let uh : (Modules.pullback h).obj (SheafOfModules.unit U.toScheme.ringCatSheaf) ⟶
      SheafOfModules.unit W.toScheme.ringCatSheaf :=
    ((Modules.pullbackPushforwardAdjunction h).homEquiv _ _).symm
      (SheafOfModules.unitToPushforwardObjUnit h.toRingCatSheafHom)
  have hmul : (Modules.pullback h).map (μ U.toScheme a) ≫ uh =
      uh ≫ μ W.toScheme b := pullback_scalar_multiplication h a
  have hcomparison : pullback_section_stalk_restriction_comparison g U = T := rfl
  have hEW := pullback_section_stalk_local_trivialization_hom g L U E
  change EW.hom = (pullback_section_stalk_restriction_comparison g U L).hom ≫
    (Modules.pullback h).map E.hom ≫ uh at hEW
  rw [hcomparison] at hEW
  clear_value EW T
  have hsheaf : (Modules.restrictFunctor W.ι).map gm ≫ EW.hom =
      (Modules.restrictFunctor W.ι).map ug ≫
        (Modules.restrictUnitIso W.ι).hom ≫ μ W.toScheme b := by
    rw [hEW]
    change (Modules.restrictFunctor j).map ((Modules.pullback g).map m) ≫
      ((T L).hom ≫ (Modules.pullback h).map E.hom ≫ uh) = _
    rw [← Category.assoc _ (T L).hom, hT.1 OX L m]
    simp only [Category.assoc]
    rw [← (Modules.pullback h).map_comp_assoc, hm,
      (Modules.pullback h).map_comp_assoc, hmul]
    simpa only [Category.assoc] using congrArg (fun f ↦ f ≫ μ W.toScheme b) hT.2
  obtain ⟨lam, hlam⟩ := structure_sheaf_stalk_unit g y
  refine ⟨lam, hlam, ?_⟩
  have : IsIso ug := by
    have : (SheafOfModules.pushforward g.toRingCatSheafHom).IsRightAdjoint :=
      inferInstanceAs (Modules.pushforward g).IsRightAdjoint
    have : PreservesLimit (Functor.empty X.Opens) (Opens.map g.base) := by
      apply preservesLimit_of_preserves_limit_cone
        (isTerminalTop : IsTerminal (⊤ : X.Opens))
      exact (isLimitMapConeEmptyConeEquiv (Opens.map g.base) ⊤).symm
        (isTerminalTop : IsTerminal (⊤ : Y.Opens))
    change IsIso (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom)
    infer_instance
  have hstalk := pullback_section_stalk_identity gOX gL W z EW gm ug b hsheaf
  intro v
  change eps ((TopCat.Presheaf.stalkFunctor Ab y).map gm.mapPresheaf v) = _
  refine (hstalk v).trans ?_
  refine congrArg₂ (fun a b : C ↦ a * b) ?_ (hlam v)
  change Y.presheaf.germ (W.ι ''ᵁ ⊤) y _
      ((W.ι.appIso ⊤).inv ((g ∣_ U).appTop a)) =
    g.stalkMap y (X.presheaf.germ V (g.base y) _ ((U.ι.appIso ⊤).inv a))
  simp only [Scheme.Opens.ι_appIso, Iso.refl_inv]
  rw [Scheme.Hom.germ_stalkMap_apply, morphismRestrict_appTop]
  change Y.presheaf.germ (W.ι ''ᵁ ⊤) y _
      (Y.presheaf.map (eqToHom (image_morphismRestrict_preimage g U ⊤)).op
        (g.app V a)) = _
  exact Y.presheaf.germ_res_apply
    (eqToHom (image_morphismRestrict_preimage g U ⊤)) y _ (g.app V a)

end

end HodgeAtoms
