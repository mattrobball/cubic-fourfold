module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk
import HodgeAtoms.Nodes.def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.pullback_section_stalk.restriction_pullback_unit

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

universe u

set_option backward.isDefEq.respectTransparency.types false in
/-- A local generator of a module remains a local generator after pullback. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization.pullback_local_generator"]
theorem «ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization.pullback_local_generator»
    {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
    (φ : (show Y.Modules from SheafOfModules.unit Y.ringCatSheaf) ⟶ E) (V : Y.Opens) :
    let OV : V.toScheme.Modules := SheafOfModules.unit V.toScheme.ringCatSheaf
    let U : X.Opens := f ⁻¹ᵁ V
    let OU : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
    let i := V.ι
    let j := U.ι
    let φV : OV ⟶ (Modules.restrictFunctor i).obj E :=
      (Modules.restrictUnitIso i).inv ≫ (Modules.restrictFunctor i).map φ
    let sV : Γ((Modules.restrictFunctor i).obj E, ⊤) :=
      φV.app ⊤ (1 : Γ(V.toScheme, ⊤))
    let h : Γ((Modules.pullback f).obj E, ⊤) :=
      ((Modules.pullbackPushforwardAdjunction f).unit.app E).app ⊤
        (φ.app ⊤ (1 : Γ(Y, ⊤)))
    let hU : Γ((Modules.restrictFunctor j).obj ((Modules.pullback f).obj E), ⊤) :=
      (((Modules.pullback f).obj E).restrictAppIso j ⊤).inv
        (((Modules.pullback f).obj E).presheaf.map
          (homOfLE (show j ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op h)
    (∃ φ' : OV ⟶ (Modules.restrictFunctor i).obj E,
      φ'.app ⊤ (1 : Γ(V.toScheme, ⊤)) = sV ∧ IsIso φ') →
    (∃ ψ : OU ⟶ (Modules.restrictFunctor j).obj ((Modules.pullback f).obj E),
      ψ.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU) ∧
      ∀ ψ' : OU ⟶ (Modules.restrictFunctor j).obj ((Modules.pullback f).obj E),
        ψ'.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU → IsIso ψ' := by
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let OV : V.toScheme.Modules := SheafOfModules.unit V.toScheme.ringCatSheaf
  let OX : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let U : X.Opens := f ⁻¹ᵁ V
  let OU : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
  let i := V.ι
  let j := U.ι
  let g := f ∣_ V
  let φV : OV ⟶ (Modules.restrictFunctor i).obj E :=
    (Modules.restrictUnitIso i).inv ≫ (Modules.restrictFunctor i).map φ
  let sV : Γ((Modules.restrictFunctor i).obj E, ⊤) :=
    φV.app ⊤ (1 : Γ(V.toScheme, ⊤))
  have he_f : IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) := by
    have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
      inferInstanceAs (Modules.pushforward f).IsRightAdjoint
    have : PreservesLimit (Functor.empty Y.Opens) (TopologicalSpace.Opens.map f.base) := by
      apply preservesLimit_of_preserves_limit_cone
        (isTerminalTop : IsTerminal (⊤ : Y.Opens))
      exact (isLimitMapConeEmptyConeEquiv (TopologicalSpace.Opens.map f.base) ⊤).symm
        (isTerminalTop : IsTerminal (⊤ : X.Opens))
    change IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)
    infer_instance
  let e_f : (Modules.pullback f).obj OY ≅ OX :=
    @CategoryTheory.asIso _ _ _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) he_f
  let adj_f := Modules.pullbackPushforwardAdjunction f
  let h : Γ((Modules.pullback f).obj E, ⊤) :=
    (adj_f.unit.app E).app ⊤ (φ.app ⊤ (1 : Γ(Y, ⊤)))
  let ψ_f : (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ⟶
      (Modules.pullback f).obj E :=
    e_f.inv ≫ (Modules.pullback f).map φ
  have he_f1 : e_f.hom.app ⊤ ((adj_f.unit.app OY).app ⊤ (1 : Γ(Y, ⊤))) =
      (1 : Γ(X, ⊤)) := by
    have key := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
    rw [Adjunction.homEquiv_unit] at key
    have hkey := congrArg
      (fun q => q.val.app (Opposite.op (⊤ : Y.Opens)) (1 : Γ(Y, ⊤))) key
    exact hkey.trans (map_one (f.c.app _).hom)
  have hinv_f1 : e_f.inv.app (⊤ : X.Opens) (1 : Γ(X, ⊤)) =
      (adj_f.unit.app OY).app ⊤ (1 : Γ(Y, ⊤)) := by
    rw [← he_f1]
    change (e_f.hom ≫ e_f.inv).app ⊤ _ = _
    rw [e_f.hom_inv_id]
    rfl
  have hψ_f1 : ψ_f.app ⊤ (1 : Γ(X, ⊤)) = h := by
    have nat := congrArg
      (fun q => q.app (⊤ : Y.Opens) (1 : Γ(Y, ⊤))) (adj_f.unit.naturality φ)
    simp only [Scheme.Modules.Hom.comp_app] at nat
    change ((Modules.pullback f).map φ).app ⊤
        (e_f.inv.app ⊤ (1 : Γ(X, ⊤))) = _
    rw [hinv_f1]
    exact nat.symm
  let hMap : OU ⟶ (Modules.restrictFunctor j).obj ((Modules.pullback f).obj E) :=
    (Modules.restrictUnitIso j).inv ≫ (Modules.restrictFunctor j).map
      ψ_f
  let hU : Γ((Modules.restrictFunctor j).obj ((Modules.pullback f).obj E), ⊤) :=
    (((Modules.pullback f).obj E).restrictAppIso j ⊤).inv
      (((Modules.pullback f).obj E).presheaf.map
        (homOfLE (show j ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op h)
  change (∃ φ' : OV ⟶ (Modules.restrictFunctor i).obj E,
      φ'.app ⊤ (1 : Γ(V.toScheme, ⊤)) = sV ∧ IsIso φ') →
    (∃ ψ : OU ⟶ (Modules.restrictFunctor j).obj ((Modules.pullback f).obj E),
      ψ.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU) ∧
      ∀ ψ' : OU ⟶ (Modules.restrictFunctor j).obj ((Modules.pullback f).obj E),
        ψ'.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU → IsIso ψ'
  intro hlocal
  obtain ⟨φ', hφ', hφ'Iso⟩ := hlocal
  have unitHom_ext : ∀ {S : Scheme.{u}} (M : S.Modules)
      (χ χ' : (show S.Modules from SheafOfModules.unit S.ringCatSheaf) ⟶ M),
      χ.app ⊤ (1 : Γ(S, ⊤)) = χ'.app ⊤ (1 : Γ(S, ⊤)) → χ = χ' := by
    intro S M χ χ' h
    apply (SheafOfModules.unitHomEquiv M).injective
    apply Subtype.ext
    funext W
    have h1 := ((SheafOfModules.unitHomEquiv M) χ).property
      (homOfLE le_top : W.unop ⟶ ⊤).op
    have h2 := ((SheafOfModules.unitHomEquiv M) χ').property
      (homOfLE le_top : W.unop ⟶ ⊤).op
    exact h1.symm.trans ((congrArg _ h).trans h2)
  have hφEq : φ' = φV := unitHom_ext _ φ' φV hφ'
  have hφVIso : IsIso φV := by
    rw [← hφEq]
    exact hφ'Iso
  let e_g : (Modules.pullback g).obj OV ⟶ OU :=
    SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom
  have he_g : IsIso e_g := inferInstanceAs
    (IsIso (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom))
  let e_g_iso : (Modules.pullback g).obj OV ≅ OU :=
    @CategoryTheory.asIso _ _ _ _ e_g he_g
  let κ : OU ⟶ (Modules.pullback g).obj ((Modules.restrictFunctor i).obj E) :=
    inv e_g ≫ (Modules.pullback g).map φV
  let adj_g := Modules.pullbackPushforwardAdjunction g
  have he_g1 : e_g.app ⊤
      (((adj_g.unit.app OV).app ⊤) (1 : Γ(V.toScheme, ⊤))) = (1 : Γ(U.toScheme, ⊤)) := by
    have key := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      g.toRingCatSheafHom
    rw [Adjunction.homEquiv_unit] at key
    have hkey := congrArg
      (fun f => f.val.app (Opposite.op (⊤ : V.toScheme.Opens))
        (1 : Γ(V.toScheme, ⊤))) key
    exact hkey.trans (map_one (g.c.app _).hom)
  have hinv_g1 : (inv e_g).app (⊤ : U.toScheme.Opens) (1 : Γ(U.toScheme, ⊤)) =
      ((adj_g.unit.app OV).app ⊤) (1 : Γ(V.toScheme, ⊤)) := by
    rw [← he_g1]
    change (e_g ≫ inv e_g).app ⊤ _ = _
    rw [IsIso.hom_inv_id]
    rfl
  have hκ : κ.app ⊤ (1 : Γ(U.toScheme, ⊤)) =
      (adj_g.unit.app ((Modules.restrictFunctor i).obj E)).app ⊤ sV := by
    have nat := congrArg
      (fun q => q.app (⊤ : V.toScheme.Opens) (1 : Γ(V.toScheme, ⊤)))
      (adj_g.unit.naturality φV)
    simp only [Scheme.Modules.Hom.comp_app] at nat
    change ((Modules.pullback g).map φV).app ⊤
        ((inv e_g).app ⊤ (1 : Γ(U.toScheme, ⊤))) = _
    rw [hinv_g1]
    exact nat.symm
  have hpull :=
    («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
      g ((Modules.restrictFunctor i).obj E)).1 sV ⟨φV, rfl, hφVIso⟩
  have hκIso : IsIso κ := hpull.2 κ hκ
  let T_E : ((Modules.pullback f).obj E).restrict j ≅
      (Modules.pullback g).obj ((Modules.restrictFunctor i).obj E) :=
    HodgeAtoms.pullback_section_stalk_restriction_comparison f V E
  let T_OY : ((Modules.pullback f).obj OY).restrict j ≅
      (Modules.pullback g).obj ((Modules.restrictFunctor i).obj OY) :=
    HodgeAtoms.pullback_section_stalk_restriction_comparison f V OY
  let u_f : (Modules.pullback f).obj OY ⟶ OX :=
    ((Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  let u_g : (Modules.pullback g).obj OV ⟶ OU :=
    ((Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)
  have heq_f : e_f.hom = u_f := by
    have key := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
    rw [Adjunction.homEquiv_unit] at key
    have hkey :
        (Modules.pullbackPushforwardAdjunction f).homEquiv OY OX
          (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) =
          SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
      rw [Adjunction.homEquiv_apply]
      exact key
    change SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom = u_f
    apply (Modules.pullbackPushforwardAdjunction f).homEquiv OY OX |>.injective
    exact hkey.trans (Equiv.apply_symm_apply _ _).symm
  have heq_g : e_g_iso.hom = u_g := by
    have key := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      g.toRingCatSheafHom
    rw [Adjunction.homEquiv_unit] at key
    have hkey :
        (Modules.pullbackPushforwardAdjunction g).homEquiv OV OU
          (SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom) =
          SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom := by
      rw [Adjunction.homEquiv_apply]
      exact key
    change SheafOfModules.pullbackObjUnitToUnit g.toRingCatSheafHom = u_g
    apply (Modules.pullbackPushforwardAdjunction g).homEquiv OV OU |>.injective
    exact hkey.trans (Equiv.apply_symm_apply _ _).symm
  have hNatRaw := (HodgeAtoms.restriction_pullback_unit f V).1 OY E φ
  have hNatOrig :
      (Modules.restrictFunctor j).map ((Modules.pullback f).map φ) ≫ T_E.hom =
        T_OY.hom ≫ (Modules.pullback g).map ((Modules.restrictFunctor i).map φ) := by
    change (Modules.restrictFunctor j).map ((Modules.pullback f).map φ) ≫ T_E.hom =
        T_OY.hom ≫ (Modules.pullback g).map ((Modules.restrictFunctor i).map φ) at hNatRaw
    exact hNatRaw
  have hNatInv :
      (Modules.pullback g).map ((Modules.restrictFunctor i).map φ) ≫ T_E.inv =
        T_OY.inv ≫ (Modules.restrictFunctor j).map ((Modules.pullback f).map φ) := by
    apply (cancel_mono T_E.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, hNatOrig, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hUnitRaw := (HodgeAtoms.restriction_pullback_unit f V).2
  have hUnitOrig :
      T_OY.hom ≫ (Modules.pullback g).map (Modules.restrictUnitIso i).hom ≫ u_g =
        (Modules.restrictFunctor j).map u_f ≫ (Modules.restrictUnitIso j).hom := by
    change T_OY.hom ≫ (Modules.pullback g).map (Modules.restrictUnitIso i).hom ≫ u_g =
        (Modules.restrictFunctor j).map u_f ≫ (Modules.restrictUnitIso j).hom at hUnitRaw
    exact hUnitRaw
  rw [← heq_g, ← heq_f] at hUnitOrig
  have hUnitIso :
      T_OY ≪≫ (Modules.pullback g).mapIso (Modules.restrictUnitIso i) ≪≫ e_g_iso =
        (Modules.restrictFunctor j).mapIso e_f ≪≫ (Modules.restrictUnitIso j) := by
    apply Iso.ext
    simpa only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using hUnitOrig
  have hUnitInv :
      e_g_iso.inv ≫ (Modules.pullback g).map (Modules.restrictUnitIso i).inv ≫ T_OY.inv =
      (Modules.restrictUnitIso j).inv ≫ (Modules.restrictFunctor j).map e_f.inv := by
    have h := congrArg (fun q : _ ≅ _ => q.inv) hUnitIso
    simpa only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc] using h
  have hcompat : κ ≫ T_E.inv = hMap := by
    change (e_g_iso.inv ≫ (Modules.pullback g).map φV) ≫ T_E.inv = _
    rw [show φV = (Modules.restrictUnitIso i).inv ≫
        (Modules.restrictFunctor i).map φ from rfl]
    calc
      (e_g_iso.inv ≫
          (Modules.pullback g).map
            ((Modules.restrictUnitIso i).inv ≫ (Modules.restrictFunctor i).map φ)) ≫
          T_E.inv =
        e_g_iso.inv ≫ (Modules.pullback g).map (Modules.restrictUnitIso i).inv ≫
          (Modules.pullback g).map ((Modules.restrictFunctor i).map φ) ≫ T_E.inv := by
            simp only [Functor.map_comp, Category.assoc]
      _ = e_g_iso.inv ≫ (Modules.pullback g).map (Modules.restrictUnitIso i).inv ≫
          T_OY.inv ≫ (Modules.restrictFunctor j).map ((Modules.pullback f).map φ) := by
            rw [hNatInv]
      _ = (Modules.restrictUnitIso j).inv ≫
          (Modules.restrictFunctor j).map e_f.inv ≫
          (Modules.restrictFunctor j).map ((Modules.pullback f).map φ) := by
            calc
              (e_g_iso.inv ≫ (Modules.pullback g).map (Modules.restrictUnitIso i).inv ≫
                  T_OY.inv) ≫ (Modules.restrictFunctor j).map ((Modules.pullback f).map φ) =
                ((Modules.restrictUnitIso j).inv ≫
                  (Modules.restrictFunctor j).map e_f.inv) ≫
                    (Modules.restrictFunctor j).map ((Modules.pullback f).map φ) := by
                      simpa only [Category.assoc] using
                        congrArg (fun q => q ≫
                          (Modules.restrictFunctor j).map ((Modules.pullback f).map φ)) hUnitInv
      _ = (Modules.restrictUnitIso j).inv ≫
          (Modules.restrictFunctor j).map (e_f.inv ≫ (Modules.pullback f).map φ) := by
            rw [Functor.map_comp]
            exact Category.assoc _ _ _
      _ = hMap := by
            rfl
  have hMap1 : hMap.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU := by
    let W : X.Opens := j ''ᵁ (⊤ : U.toScheme.Opens)
    have hψW : ψ_f.app W (1 : Γ(X, W)) =
        ((Modules.pullback f).obj E).presheaf.map
          (homOfLE (show W ≤ ⊤ from le_top)).op h := by
      let σ := SheafOfModules.unitHomEquiv ((Modules.pullback f).obj E) ψ_f
      have hcoeW : σ.val (Opposite.op W) = ψ_f.app W (1 : Γ(X, W)) :=
        SheafOfModules.unitHomEquiv_apply_coe _ _ _
      have hcoeTop : σ.val (Opposite.op ⊤) = ψ_f.app ⊤ (1 : Γ(X, ⊤)) :=
        SheafOfModules.unitHomEquiv_apply_coe _ _ _
      have hs : ((Modules.pullback f).obj E).presheaf.map
          (homOfLE (show W ≤ ⊤ from le_top)).op (σ.val (Opposite.op ⊤)) =
            σ.val (Opposite.op W) :=
        σ.property (homOfLE (show W ≤ ⊤ from le_top)).op
      rw [← hcoeW, hs.symm, hcoeTop, hψ_f1]
    change ψ_f.app W ((j.appIso ⊤).inv (1 : Γ(U.toScheme, ⊤))) = hU
    rw [map_one, hψW]
    rfl
  have hψIso : IsIso (κ ≫ T_E.inv) := IsIso.comp_isIso
  refine ⟨⟨κ ≫ T_E.inv, ?_⟩, ?_⟩
  · rw [hcompat]
    exact hMap1
  · intro ψ' hψ'
    have hψEq : ψ' = hMap := unitHom_ext _ ψ' hMap (hψ'.trans hMap1.symm)
    rw [hψEq, ← hcompat]
    exact hψIso

end
