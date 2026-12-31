module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections.stalk_localization.affine_point_localization

public import Hironaka.Scheme.Modules.Sections

open CategoryTheory AlgebraicGeometry

public section

/-- The canonical localization maps land in the actual ring and module stalks.
The action on `F.presheaf.stalk x` is the stalk action supplied by Mathlib;
its action by sections is restriction of scalars along the ring germ map. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections.stalk_localization"]
theorem stalk_localization
    {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U)
    (F : X.Modules) [F.IsQuasicoherent] (x : U) :
    let : Module (↑(X.presheaf.stalk (x : X))) (F.presheaf.stalk (x : X)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val (x : X)
    let : Module (Γ(X, U)) (F.presheaf.stalk (x : X)) :=
      Module.compHom _ (X.presheaf.germ U (x : X) x.2).hom
    ∃ e : Localization.AtPrime (hU.primeIdealOf x).asIdeal ≃+*
          ↑(X.presheaf.stalk (x : X)),
      Ideal.under _
          (IsLocalRing.maximalIdeal (↑(X.presheaf.stalk (x : X)))) =
        (hU.primeIdealOf x).asIdeal ∧
      (∀ (a : Γ(X, U)) (s : (hU.primeIdealOf x).asIdeal.primeCompl),
        e (IsLocalization.mk' _ a s) =
          @IsLocalization.mk' (Γ(X, U)) _
            ((hU.primeIdealOf x).asIdeal.primeCompl)
            (↑(X.presheaf.stalk (x : X))) _ _
            (hU.isLocalization_stalk x) a s) ∧
      ∃ g : Γ(F, U) →ₗ[Γ(X, U)] F.presheaf.stalk (x : X),
        (∀ m, g m = F.presheaf.germ U (x : X) x.2 m) ∧
        IsLocalizedModule ((hU.primeIdealOf x).asIdeal.primeCompl) g ∧
        ∃ E : LocalizedModule ((hU.primeIdealOf x).asIdeal.primeCompl) (Γ(F, U))
              ≃ₗ[Γ(X, U)] F.presheaf.stalk (x : X),
          (∀ m, E (LocalizedModule.mk m 1) = g m) ∧
          (∀ (m : Γ(F, U)) (s : (hU.primeIdealOf x).asIdeal.primeCompl),
            E (LocalizedModule.mk m s) =
              e (IsLocalization.mk' _ (1 : Γ(X, U)) s) •
                F.presheaf.germ U (x : X) x.2 m) ∧
          (∀ (a : Localization.AtPrime (hU.primeIdealOf x).asIdeal)
              (z : LocalizedModule ((hU.primeIdealOf x).asIdeal.primeCompl) (Γ(F, U))),
            E (a • z) = e a • E z) := by
  let : Module (↑(X.presheaf.stalk (x : X))) (F.presheaf.stalk (x : X)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val (x : X)
  let : Module (Γ(X, U)) (F.presheaf.stalk (x : X)) :=
    Module.compHom _ (X.presheaf.germ U (x : X) x.2).hom
  obtain ⟨e, hp, he⟩ := affine_point_localization hU x
  let g : Γ(F, U) →ₗ[Γ(X, U)] F.presheaf.stalk (x : X) :=
    { toFun := F.presheaf.germ U (x : X) x.2
      map_add' := map_add _
      map_smul' := fun a m => PresheafOfModules.germ_smul F.val (x : X) U x.2 a m }
  have htransport :
      ∃ T : (tilde (ModuleCat.of (CommRingCat.of (Γ(X, U))) (Γ(F, U)))).presheaf.stalk
            (hU.primeIdealOf x) ≃ₗ[Γ(X, U)] F.presheaf.stalk (x : X),
        T.toLinearMap ∘ₗ
          (tilde.toStalk (ModuleCat.of (CommRingCat.of (Γ(X, U))) (Γ(F, U)))
            (hU.primeIdealOf x)).hom = g := by
    -- Hironaka's basic-open localization is the affine reconstruction
    -- calculation read on X. Germs give its direct stalk formulation.
    let : IsLocalization.AtPrime (↑(X.presheaf.stalk (x : X)))
        (hU.primeIdealOf x).asIdeal := hU.isLocalization_stalk x
    have hcompl (r : Γ(X, U)) (hx : (x : X) ∈ X.basicOpen r) :
        r ∈ (hU.primeIdealOf x).asIdeal.primeCompl :=
      (IsLocalization.AtPrime.isUnit_to_map_iff
        (↑(X.presheaf.stalk (x : X))) (hU.primeIdealOf x).asIdeal r).mp
          ((X.mem_basicOpen r (x : X) x.2).mp hx)
    have hactual : IsLocalizedModule ((hU.primeIdealOf x).asIdeal.primeCompl) g := by
      constructor
      · intro s
        rw [Module.End.isUnit_iff]
        change Function.Bijective (fun m : F.presheaf.stalk (x : X) =>
          (X.presheaf.germ U (x : X) x.2 s) • m)
        exact (IsLocalization.map_units (↑(X.presheaf.stalk (x : X))) s).smul_bijective
      · intro y
        obtain ⟨W, hWU, hxW, m, hm⟩ := F.presheaf.exists_le_germ_eq y x.2
        obtain ⟨r, hrW, hxD⟩ := hU.exists_basicOpen_le ⟨(x : X), hxW⟩ x.2
        let : Module (Γ(X, U)) (Γ(F, X.basicOpen r)) :=
          Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
        have : IsLocalizedModule (Submonoid.powers r) (F.resₗ (X.basicOpen_le r)) :=
          F.isLocalizedModule_resₗ_basicOpen hU r
        let mD : Γ(F, X.basicOpen r) := F.presheaf.map (homOfLE hrW).op m
        obtain ⟨⟨m₀, s⟩, hs⟩ :=
          IsLocalizedModule.surj (Submonoid.powers r) (F.resₗ (X.basicOpen_le r)) mD
        obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (s : Γ(X, U)) r).mp s.2
        have hscompl : (s : Γ(X, U)) ∈ (hU.primeIdealOf x).asIdeal.primeCompl := by
          rw [← hn]
          exact pow_mem (hcompl r hxD) n
        have hmy : F.presheaf.germ (X.basicOpen r) (x : X) hxD mD = y := by
          change F.presheaf.germ (X.basicOpen r) (x : X) hxD
            (F.presheaf.map (homOfLE hrW).op m) = y
          rw [F.presheaf.germ_res_apply]
          exact hm
        have hgerm_res (w : Γ(F, U)) :
            F.presheaf.germ (X.basicOpen r) (x : X) hxD
              (F.resₗ (X.basicOpen_le r) w) = g w :=
          F.presheaf.germ_res_apply (homOfLE (X.basicOpen_le r)) (x : X) hxD w
        have hgerm_smul (a : Γ(X, U)) (w : Γ(F, X.basicOpen r)) :
            F.presheaf.germ (X.basicOpen r) (x : X) hxD (a • w) =
              a • F.presheaf.germ (X.basicOpen r) (x : X) hxD w := by
          change F.presheaf.germ (X.basicOpen r) (x : X) hxD
              (X.presheaf.map (homOfLE (X.basicOpen_le r)).op a • w) =
            X.presheaf.germ U (x : X) x.2 a •
              F.presheaf.germ (X.basicOpen r) (x : X) hxD w
          have hsmul := PresheafOfModules.germ_smul (R := X.presheaf) F.val (x : X)
            (X.basicOpen r) hxD (X.presheaf.map (homOfLE (X.basicOpen_le r)).op a) w
          rw [X.presheaf.germ_res_apply] at hsmul
          exact hsmul
        refine ⟨⟨m₀, ⟨s, hscompl⟩⟩, ?_⟩
        change (s : Γ(X, U)) • y = g m₀
        calc
          (s : Γ(X, U)) • y = (s : Γ(X, U)) •
              F.presheaf.germ (X.basicOpen r) (x : X) hxD mD := by rw [hmy]
          _ = F.presheaf.germ (X.basicOpen r) (x : X) hxD ((s : Γ(X, U)) • mD) :=
            (hgerm_smul _ _).symm
          _ = F.presheaf.germ (X.basicOpen r) (x : X) hxD
              (F.resₗ (X.basicOpen_le r) m₀) := congrArg _ hs
          _ = g m₀ := hgerm_res m₀
      · intro m₁ m₂ hm
        obtain ⟨W, hxW, i₁, i₂, hW⟩ :=
          F.presheaf.germ_eq (x : X) x.2 x.2 m₁ m₂ hm
        obtain ⟨r, hrW, hxD⟩ := hU.exists_basicOpen_le ⟨(x : X), hxW⟩ x.2
        let : Module (Γ(X, U)) (Γ(F, X.basicOpen r)) :=
          Module.compHom _ (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom
        have : IsLocalizedModule (Submonoid.powers r) (F.resₗ (X.basicOpen_le r)) :=
          F.isLocalizedModule_resₗ_basicOpen hU r
        have hD : F.resₗ (X.basicOpen_le r) m₁ = F.resₗ (X.basicOpen_le r) m₂ := by
          have h := congrArg (F.presheaf.map (homOfLE hrW).op) hW
          have hi₁ : i₁.op ≫ (homOfLE hrW).op =
              (homOfLE (X.basicOpen_le r)).op := Subsingleton.elim _ _
          have hi₂ : i₂.op ≫ (homOfLE hrW).op =
              (homOfLE (X.basicOpen_le r)).op := Subsingleton.elim _ _
          simpa only [Scheme.Modules.resₗ_apply, ← ConcreteCategory.comp_apply,
            ← Functor.map_comp, hi₁, hi₂] using h
        obtain ⟨s, hs⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers r)
          (f := F.resₗ (X.basicOpen_le r)) hD
        obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (s : Γ(X, U)) r).mp s.2
        have hscompl : (s : Γ(X, U)) ∈ (hU.primeIdealOf x).asIdeal.primeCompl := by
          rw [← hn]
          exact pow_mem (hcompl r hxD) n
        exact ⟨⟨s, hscompl⟩, hs⟩
    have : IsLocalizedModule ((hU.primeIdealOf x).asIdeal.primeCompl)
        (tilde.toStalk (ModuleCat.of (CommRingCat.of (Γ(X, U))) (Γ(F, U)))
          (hU.primeIdealOf x)).hom :=
      AlgebraicGeometry.tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk
        (ModuleCat.of (CommRingCat.of (Γ(X, U))) (Γ(F, U))) (hU.primeIdealOf x)
    have : IsLocalizedModule ((hU.primeIdealOf x).asIdeal.primeCompl) g := hactual
    refine ⟨IsLocalizedModule.linearEquiv ((hU.primeIdealOf x).asIdeal.primeCompl)
      (tilde.toStalk (ModuleCat.of (CommRingCat.of (Γ(X, U))) (Γ(F, U)))
        (hU.primeIdealOf x)).hom g, ?_⟩
    apply LinearMap.ext
    intro m
    exact IsLocalizedModule.linearEquiv_apply
      ((hU.primeIdealOf x).asIdeal.primeCompl)
      (tilde.toStalk (ModuleCat.of (CommRingCat.of (Γ(X, U))) (Γ(F, U)))
        (hU.primeIdealOf x)).hom g m
  obtain ⟨T, hT⟩ := htransport
  have hassociated :=
    AlgebraicGeometry.tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk
    (ModuleCat.of (CommRingCat.of (Γ(X, U))) (Γ(F, U))) (hU.primeIdealOf x)
  have hlocalized : IsLocalizedModule ((hU.primeIdealOf x).asIdeal.primeCompl) g := by
    rw [← hT]
    exact (IsLocalizedModule.comp_iff_of_bijective_left _ T.toLinearMap T.bijective).mpr
      hassociated
  let E := IsLocalizedModule.iso ((hU.primeIdealOf x).asIdeal.primeCompl) g
  refine ⟨e, hp, he, g, (fun _ => rfl), hlocalized, E, ?_, ?_, ?_⟩
  · exact IsLocalizedModule.iso_mk_one _ g
  · intro m s
    let : IsLocalization ((hU.primeIdealOf x).asIdeal.primeCompl)
        (↑(X.presheaf.stalk (x : X))) := hU.isLocalization_stalk x
    have : IsScalarTower (Γ(X, U)) (↑(X.presheaf.stalk (x : X)))
        (F.presheaf.stalk (x : X)) := IsScalarTower.of_compHom _ _ _
    change IsLocalizedModule.mk' g m s = _
    rw [he]
    change IsLocalizedModule.mk' g m s =
      IsLocalization.mk' (↑(X.presheaf.stalk (x : X))) (1 : Γ(X, U)) s • g m
    have hf := IsLocalizedModule.mk'_smul_mk'
      (↑(X.presheaf.stalk (x : X))) g (1 : Γ(X, U)) m s 1
    simpa only [one_smul, mul_one, IsLocalizedModule.mk'_one] using hf.symm
  · intro a z
    let : IsLocalization ((hU.primeIdealOf x).asIdeal.primeCompl)
        (↑(X.presheaf.stalk (x : X))) := hU.isLocalization_stalk x
    have he_algebraMap (r : Γ(X, U)) :
        e (algebraMap (Γ(X, U)) (Localization.AtPrime (hU.primeIdealOf x).asIdeal) r) =
          algebraMap (Γ(X, U)) (↑(X.presheaf.stalk (x : X))) r := by
      simpa only [IsLocalization.mk'_one] using he r 1
    let : Module (Localization.AtPrime (hU.primeIdealOf x).asIdeal)
        (F.presheaf.stalk (x : X)) := Module.compHom _ e.toRingHom
    have : IsScalarTower (Γ(X, U)) (Localization.AtPrime (hU.primeIdealOf x).asIdeal)
        (F.presheaf.stalk (x : X)) :=
      IsScalarTower.of_algebraMap_smul fun r m => by
        change e (algebraMap (Γ(X, U)) _ r) • m =
          (X.presheaf.germ U (x : X) x.2 r) • m
        rw [he_algebraMap]
        rfl
    exact (IsLocalization.linearMap_compatibleSMul
      ((hU.primeIdealOf x).asIdeal.primeCompl)
      (Localization.AtPrime (hU.primeIdealOf x).asIdeal)
      (LocalizedModule ((hU.primeIdealOf x).asIdeal.primeCompl) (Γ(F, U)))
      (F.presheaf.stalk (x : X))).map_smul E.toLinearMap a z

end
