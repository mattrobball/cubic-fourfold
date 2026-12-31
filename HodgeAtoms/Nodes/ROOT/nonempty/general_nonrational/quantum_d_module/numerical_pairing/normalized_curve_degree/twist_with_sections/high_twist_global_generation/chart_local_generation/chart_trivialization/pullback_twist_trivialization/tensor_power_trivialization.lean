module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Basic

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Modules

universe u

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization.tensor_power_trivialization"]
theorem «ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.chart_trivialization.pullback_twist_trivialization.tensor_power_trivialization»
    {X Y : Scheme.{u}} (f : X ⟶ Y) (E : Y.Modules)
    (s : Γ(E, ⊤)) (V : Y.Opens) :
    let H : X.Modules := (Modules.pullback f).obj E
    let h : Γ(H, ⊤) :=
      ((Modules.pullbackPushforwardAdjunction f).unit.app E).app ⊤ s
    let U : X.Opens := f ⁻¹ᵁ V
    let j := U.ι
    let OU : U.toScheme.Modules := SheafOfModules.unit U.toScheme.ringCatSheaf
    let hU : Γ((Modules.restrictFunctor j).obj H, ⊤) :=
      (H.restrictAppIso j ⊤).inv
        (H.presheaf.map
          (homOfLE (show j ''ᵁ (⊤ : U.toScheme.Opens) ≤ ⊤ from le_top)).op h)
    let tensorPower : ℕ → X.Modules :=
      Nat.rec (SheafOfModules.unit X.ringCatSheaf)
        (fun _ G =>
          («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
            X G H).1)
    let tensorSection : ∀ n, Γ(tensorPower n, ⊤) :=
      Nat.rec
        (Scheme.Modules.Hom.app (𝟙 (SheafOfModules.unit X.ringCatSheaf)) ⊤
          (1 : Γ(X, ⊤)))
        (fun n hn =>
          («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
            X (tensorPower n) H).2 ⊤ hn h)
    (∃ ψ : OU ⟶ (Modules.restrictFunctor j).obj H,
      ψ.app ⊤ (1 : Γ(U.toScheme, ⊤)) = hU ∧ IsIso ψ) →
    ∀ n : ℕ, ∀ F : X.Modules,
      ∃ Φ : (Modules.restrictFunctor j).obj F ⟶
          (Modules.restrictFunctor j).obj
            ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
              X F (tensorPower n)).1),
        (∀ (W : U.toScheme.Opens)
          (u : Γ((Modules.restrictFunctor j).obj F, W)),
          Φ.app W u =
            (((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
                X F (tensorPower n)).1).restrictAppIso j W).inv
              ((«def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
                  X F (tensorPower n)).2 (j ''ᵁ W)
                ((F.restrictAppIso j W).hom u)
                ((tensorPower n).presheaf.map
                  (homOfLE (show j ''ᵁ W ≤ ⊤ from le_top)).op
                  (tensorSection n)))) ∧ IsIso Φ := by
  open MonoidalCategory in
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
  set_option backward.defeqAttrib.useBackward true in
  classical
  intro H h U j OU hU tensorPower tensorSection hyp
  clear_value H h U
  let cX : SmallCategory X.Opens := inferInstance
  let cU : SmallCategory U.toScheme.Opens := inferInstance
  let wx : HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u} := inferInstance
  let wu : HasWeakSheafify (Opens.grothendieckTopology U.toScheme) AddCommGrpCat.{u} := inferInstance
  let lx : (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
  let lu : (Opens.grothendieckTopology U.toScheme).WEqualsLocallyBijective AddCommGrpCat.{u} := inferInstance
  let mps : MonoidalCategoryStruct (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModulesOfCommRing.monoidalCategoryStruct (R := X.presheaf)
  let mpc : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  let ups : MonoidalCategoryStruct (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModulesOfCommRing.monoidalCategoryStruct (R := U.toScheme.presheaf)
  let upc : MonoidalCategory (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := U.toScheme.presheaf)
  let R := Modules.restrictFunctor j
  have R_eq : R = TauCeti.SheafOfModules.pushforwardModule
      (J := Opens.grothendieckTopology U.toScheme)
      (K := Opens.grothendieckTopology X) j.opensFunctor X.sheaf := by
    simp only [R, j, Modules.restrictFunctor, Scheme.Opens.ι_appIso]
    rfl
  have R_app (A B : X.Modules) (g : A ⟶ B) (W : U.toScheme.Opens)
      (a : Γ(R.obj A, W)) :
      Scheme.Modules.Hom.app (R.map g) W a =
        (B.restrictAppIso j W).inv
          (Scheme.Modules.Hom.app g (j ''ᵁ W) ((A.restrictAppIso j W).hom a)) := by
    rfl
  let P := PresheafOfModules.pushforward₀OfCommRingCat j.opensFunctor X.presheaf
  let S := PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj)
  have forget_eq : R ⋙ SheafOfModules.forget U.toScheme.ringCatSheaf =
      SheafOfModules.forget X.ringCatSheaf ⋙ P := by
    simp only [R, j, Modules.restrictFunctor, Scheme.Opens.ι_appIso]
    rfl
  have presheafIso (A B : X.Modules) (g : A ⟶ B) (ig : IsIso (R.map g)) : IsIso (P.map g.val) := by
    have := ig
    have hh := (SheafOfModules.forget U.toScheme.ringCatSheaf).map_isIso (R.map g)
    change IsIso ((R ⋙ SheafOfModules.forget U.toScheme.ringCatSheaf).map g) at hh
    rw [forget_eq] at hh
    exact hh
  have tensorMapIso (C A B : X.Modules) (g : A ⟶ B)
      (hg : IsIso (R.map g)) :
      IsIso (R.map ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
        (𝟙 C.val ⊗ₘ g.val))) := by
    have ig := hg
    have ipg := presheafIso A B g hg
    have ipt : IsIso (P.map (𝟙 C.val ⊗ₘ g.val)) := by
      change IsIso (𝟙 (P.obj C.val) ⊗ₘ P.map g.val)
      infer_instance
    let eA := TauCeti.SheafOfModules.pushforwardSheafificationIso
      (J := Opens.grothendieckTopology U.toScheme)
      (K := Opens.grothendieckTopology X) j.opensFunctor X.ringCatSheaf (C.val ⊗ A.val)
    let eB := TauCeti.SheafOfModules.pushforwardSheafificationIso
      (J := Opens.grothendieckTopology U.toScheme)
      (K := Opens.grothendieckTopology X) j.opensFunctor X.ringCatSheaf (C.val ⊗ B.val)
    rw [R_eq]
    have e : (TauCeti.SheafOfModules.pushforwardModule
        (J := Opens.grothendieckTopology U.toScheme)
        (K := Opens.grothendieckTopology X) j.opensFunctor X.sheaf).map
          ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map (𝟙 C.val ⊗ₘ g.val)) =
        eA.hom ≫ S.map (P.map (𝟙 C.val ⊗ₘ g.val)) ≫ eB.inv := by
      rw [← cancel_epi eA.inv]
      simp only [Iso.inv_hom_id_assoc]
      exact (TauCeti.SheafOfModules.pushforwardSheafificationIso_inv_naturality
        (J := Opens.grothendieckTopology U.toScheme)
        (K := Opens.grothendieckTopology X) j.opensFunctor X.ringCatSheaf
        (𝟙 C.val ⊗ₘ g.val)).symm
    rw [e]
    infer_instance
  let hs : H.sections := H.val.sectionsMk
    (fun W => H.val.map (homOfLE (show W.unop ≤ ⊤ from le_top)).op h)
    (by
      intro W Z g
      change H.presheaf.map g (H.presheaf.map _ h) = H.presheaf.map _ h
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      rfl)
  let q : SheafOfModules.unit X.ringCatSheaf ⟶ H := H.unitHomEquiv.symm hs
  have q_app (W : X.Opens) (a : Γ(X, W)) :
      Scheme.Modules.Hom.app q W a = a • H.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op h := by
    rfl
  obtain ⟨ψ, hψ, iψ⟩ := hyp
  have ip := iψ
  have unitHom_one (Z : Scheme.{u}) (M : Z.Modules)
      (g : SheafOfModules.unit Z.ringCatSheaf ⟶ M) (W : Z.Opens) :
      Scheme.Modules.Hom.app g W (1 : Γ(Z, W)) =
        M.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op
          (Scheme.Modules.Hom.app g ⊤ (1 : Γ(Z, ⊤))) := by
    have hn := PresheafOfModules.naturality_apply g.val
      (homOfLE (show W ≤ ⊤ from le_top)).op (1 : Γ(Z, ⊤))
    change g.val.app (.op W)
      ((PresheafOfModules.unit Z.ringCatSheaf.obj).map (homOfLE (show W ≤ ⊤ from le_top)).op
        (1 : Γ(Z, ⊤))) = _ at hn
    rw [PresheafOfModules.unit_map_one] at hn
    exact hn
  have unitHom_ext (Z : Scheme.{u}) (M : Z.Modules)
      (g k : SheafOfModules.unit Z.ringCatSheaf ⟶ M)
      (e : Scheme.Modules.Hom.app g ⊤ (1 : Γ(Z, ⊤)) =
        Scheme.Modules.Hom.app k ⊤ (1 : Γ(Z, ⊤))) : g = k := by
    apply M.unitHomEquiv.injective
    apply PresheafOfModules.sections_ext
    intro W
    change Scheme.Modules.Hom.app g W.unop (1 : Γ(Z, W.unop)) =
      Scheme.Modules.Hom.app k W.unop (1 : Γ(Z, W.unop))
    rw [unitHom_one Z M g W.unop, unitHom_one Z M k W.unop, e]
  let α : U.toScheme.presheaf ⟶ j.opensFunctor.op ⋙ X.presheaf :=
    { app W := (j.appIso W.unop).inv
      naturality {W Z} g := by
        simp only [j, Scheme.Opens.ι_appIso, Iso.refl_inv]
        rfl }
  let φ : U.toScheme.ringCatSheaf ⟶
      (j.opensFunctor.sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology U.toScheme) (Opens.grothendieckTopology X)).obj X.ringCatSheaf :=
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩
  let t : OU ⟶ R.obj (SheafOfModules.unit X.ringCatSheaf) :=
    SheafOfModules.unitToPushforwardObjUnit φ
  have t_one (W : U.toScheme.Opens) :
      Scheme.Modules.Hom.app t W (1 : Γ(U.toScheme, W)) = (1 : Γ(X, j ''ᵁ W)) := by
    change (SheafOfModules.unitToPushforwardObjUnit φ).val.app (.op W) (1 : Γ(U.toScheme, W)) = _
    rw [SheafOfModules.unitToPushforwardObjUnit_val_app_apply]
    exact (φ.hom.app (.op W)).hom.map_one
  have it : IsIso t := by
    rw [Modules.Hom.isIso_iff_isIso_app]
    intro W
    change IsIso ((forget₂ RingCat AddCommGrpCat).map (φ.hom.app (.op W)))
    have ii : IsIso (φ.hom.app (.op W)) := by
      change IsIso ((forget₂ CommRingCat RingCat).map (j.appIso W).inv)
      infer_instance
    infer_instance
  have tq : t ≫ R.map q = ψ := by
    apply unitHom_ext U.toScheme _
    change Scheme.Modules.Hom.app q (j ''ᵁ ⊤)
      (Scheme.Modules.Hom.app t ⊤ (1 : Γ(U.toScheme, ⊤))) = _
    rw [t_one, q_app, one_smul]
    exact hψ.symm
  have iq : IsIso (R.map q) := by
    have ee : R.map q = inv t ≫ ψ := by
      apply (cancel_epi t).mp
      rw [IsIso.hom_inv_id_assoc]
      exact tq
    rw [ee]
    infer_instance
  clear_value q
  clear hs t t_one it tq α φ ψ hψ iψ ip
  let SX := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  have tensor_eq (F G : X.Modules) : SX.obj (F.val ⊗ G.val) =
      («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        X F G).1 := by
    change SX.obj (F.val ⊗ G.val) = TauCeti.SheafOfModules.tensorProduct X.sheaf F G
    have e := TauCeti.SheafOfModules.tensorProduct_val X.sheaf F G
    revert e
    generalize TauCeti.SheafOfModules.tensorProduct X.sheaf F G = T
    obtain ⟨_, _⟩ := T
    intro e
    cases e
    rfl
  have eta_iso (F : X.Modules) :
      IsIso ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app F.val) := by
    rw [← isIso_iff_of_reflects_iso _ (PresheafOfModules.toPresheaf X.ringCatSheaf.obj)]
    rw [PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app]
    exact CategoryTheory.isIso_toSheafify _ F.isSheaf
  let insert (F G : X.Modules) (g : SheafOfModules.unit X.ringCatSheaf ⟶ G) :
      F ⟶ («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
        X F G).1 :=
    ⟨((ρ_ F.val).inv ≫ (𝟙 F.val ⊗ₘ g.val)) ≫
      (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app (F.val ⊗ G.val) ≫
        (eqToHom (tensor_eq F G)).val⟩
  have insert_app (F G : X.Modules)
      (g : SheafOfModules.unit X.ringCatSheaf ⟶ G) (W : X.Opens) (a : Γ(F, W)) :
      Scheme.Modules.Hom.app (insert F G g) W a =
        («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.module_tensor»
          X F G).2 W a (Scheme.Modules.Hom.app g W (1 : Γ(X, W))) := by
    change Scheme.Modules.Hom.app (eqToHom (tensor_eq F G)) W
      (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (F.val ⊗ G.val)).app (.op W) (((ρ_ F.val).inv ≫ (𝟙 F.val ⊗ₘ g.val)).app (.op W) a)) = _
    congr 2
  have insert_iso (F G : X.Modules) (g : SheafOfModules.unit X.ringCatSheaf ⟶ G)
      (ig : IsIso (R.map g)) : IsIso (R.map (insert F G g)) := by
    let t : F.val ⟶ F.val ⊗ G.val := (ρ_ F.val).inv ≫ (𝟙 F.val ⊗ₘ g.val)
    have it : IsIso (R.map (SX.map t)) := by
      have ii := tensorMapIso F _ _ g ig
      dsimp only [t]
      rw [Functor.map_comp, Functor.map_comp]
      infer_instance
    have ip := presheafIso _ _ (SX.map t) it
    have ie := eta_iso F
    have ee : (insert F G g).val =
        (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app F.val ≫
          (SX.map t).val ≫ (eqToHom (tensor_eq F G)).val := by
      have hn := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.naturality t
      change t ≫ (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
        (F.val ⊗ G.val) = _ ≫ (SX.map t).val at hn
      simpa only [Category.assoc] using
        congrArg (fun k => k ≫ (eqToHom (tensor_eq F G)).val) hn
    rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.forget U.toScheme.ringCatSheaf)]
    change IsIso ((R ⋙ SheafOfModules.forget U.toScheme.ringCatSheaf).map (insert F G g))
    rw [forget_eq]
    change IsIso (P.map (insert F G g).val)
    rw [ee, Functor.map_comp, Functor.map_comp]
    have ih : IsIso (P.map (eqToHom (tensor_eq F G)).val) :=
      (SheafOfModules.forget X.ringCatSheaf ⋙ P).map_isIso (eqToHom (tensor_eq F G))
    infer_instance
  have q_top : Scheme.Modules.Hom.app q ⊤ (1 : Γ(X, ⊤)) = h := by
    rw [q_app, one_smul]
    change H.presheaf.map (𝟙 (.op ⊤)) h = h
    exact ConcreteCategory.congr_hom (H.presheaf.map_id (.op ⊤)) h
  have powers : ∀ n, ∃ g : SheafOfModules.unit X.ringCatSheaf ⟶ tensorPower n,
      Scheme.Modules.Hom.app g ⊤ (1 : Γ(X, ⊤)) = tensorSection n ∧ IsIso (R.map g) := by
    intro n
    induction n with
    | zero =>
        refine ⟨𝟙 _, rfl, ?_⟩
        infer_instance
    | succ n ih =>
        obtain ⟨g, hg, ig⟩ := ih
        refine ⟨g ≫ insert (tensorPower n) H q, ?_, ?_⟩
        · change Scheme.Modules.Hom.app (insert (tensorPower n) H q) ⊤
            (Scheme.Modules.Hom.app g ⊤ (1 : Γ(X, ⊤))) = _
          rw [hg, insert_app, q_top]
        · have ii := insert_iso (tensorPower n) H q iq
          rw [Functor.map_comp]
          infer_instance
  intro n F
  obtain ⟨g, hg, ig⟩ := powers n
  refine ⟨R.map (insert F (tensorPower n) g), ?_, insert_iso F (tensorPower n) g ig⟩
  intro W a
  rw [R_app, insert_app]
  have hW := unitHom_one X (tensorPower n) g (j ''ᵁ W)
  rw [hg] at hW
  rw [hW]
