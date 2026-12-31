module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_ses_wedge_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.double_contraction_evaluated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_contraction_changed_basis
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_double_self_wedge_contraction_bridge"]
theorem affine_double_self_wedge_contraction_bridge {A : Type u} [CommRing A] [Nontrivial A]
    {Y : Scheme.{u}} (f : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion f]
    (Ns Es Q : Y.Modules) (M V Z W : ModuleCat.{u} A) [Subsingleton Z]
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A W] [Module.Projective A W]
    (k₀ k₁ : ℕ) (hdegree : k₀ = k₁ + 1)
    [((SheafOfModules.exteriorPower Y.sheaf k₁).obj Ns).IsFinitePresentation]
    (a : Ns ⟶ Es) (bs : Es ⟶ Q)
    (wS : (SheafOfModules.exteriorPower Y.sheaf k₁).obj Ns ⊗ Q ≅
      (SheafOfModules.exteriorPower Y.sheaf (k₁+1)).obj Es)
    (hwS : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf k₁).obj Ns) ⊗ₘ bs) ≫ wS.hom =
      (((SheafOfModules.exteriorPower Y.sheaf k₁).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app Es)) ≫
          SheafOfModules.exteriorPowerMul Es k₁ 1)
    (hM : ∀ p, Module.rankAtStalk (R := A) M p = k₁)
    (hW : ∀ p, Module.rankAtStalk (R := A) W p = 1)
    (d : M →ₗ[A] V) (q : Z ⟶ W) (b : V →ₗ[A] W)
    (hd : Function.Injective d) (hex : Function.Exact d b) (hb : Function.Surjective b)
    (eM : (Scheme.Modules.pullback f).obj Ns ≅ tilde M)
    (eV : (Scheme.Modules.pullback f).obj Es ≅ tilde V)
    (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde W)
    (ha : (Scheme.Modules.pullback f).map a ≫ eV.hom = eM.hom ≫ tilde.map (ModuleCat.ofHom d))
    (hbs : (Scheme.Modules.pullback f).map bs ≫ eQ.hom = eV.hom ≫ tilde.map (ModuleCat.ofHom b)) :
    let N : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf k₁).obj Ns
    let E : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf (k₁+1)).obj Es
    let G0 : Y.Modules ⥤ (Spec (CommRingCat.of A)).Modules := Scheme.Modules.pullback f
    let F0 : ModuleCat A ⥤ (Spec (CommRingCat.of A)).Modules := tilde.functor (CommRingCat.of A)
    let cN : G0.obj N ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf k₁).obj (tilde M) :=
      asIso ((Scheme.Modules.pullbackExteriorPowerComparison f k₁).app Ns) ≪≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf k₁).mapIso eM
    let cE : G0.obj E ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf (k₁+1)).obj (tilde V) :=
      asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (k₁+1)).app Es) ≪≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf (k₁+1)).mapIso eV
    let iN : F0.obj (M.exteriorPower k₁) ≅
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf k₁).obj (tilde M) :=
      TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) k₁ M
    let iE : F0.obj (V.exteriorPower (k₁+1)) ≅
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf (k₁+1)).obj (tilde V) :=
      TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) (k₁+1) V
    let iQ : F0.obj (W.exteriorPower 1) ≅ F0.obj W := F0.mapIso (ModuleCat.exteriorPower.iso₁ W)
    let aN : G0.obj N ≅ F0.obj (M.exteriorPower k₁) := cN ≪≫ iN.symm
    let aE : G0.obj E ≅ F0.obj (V.exteriorPower (k₁+1)) := cE ≪≫ iE.symm
    let aQ : G0.obj Q ≅ F0.obj (W.exteriorPower 1) := eQ ≪≫ iQ.symm
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (d.baseChange A)
    let P := HomologicalComplex.double dP hRel
    let T := HomologicalComplex.double q hRel
    let eM : M ≃ₗ[A] P.X (-1) := (TensorProduct.lid A M).symm ≪≫ₗ
      (HomologicalComplex.doubleXIso₀ dP hRel).toLinearEquiv.symm
    let eV : V ≃ₗ[A] P.X 0 := (TensorProduct.lid A V).symm ≪≫ₗ
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).toLinearEquiv.symm
    let eW : W ≃ₗ[A] T.X 0 := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
    ∀ (hP : HasTwoTermProjectiveRanks P k₀ k₁) (hT : HasTwoTermProjectiveRanks T 1 0)
      [Module.FinitePresentation A ((P.X (-1)).exteriorPower k₁)]
      (g : P ⟶ T) [QuasiIso g]
      (hs₀ : Function.Surjective (g.f 0).hom) (hs₁ : Function.Surjective (g.f (-1)).hom),
      g.f 0 ≫ (HomologicalComplex.doubleXIso₁ q hRel (by decide)).hom =
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫ ModuleCat.ofHom (b.liftBaseChange A) →
      let ses := sesDetIso hM hW d b hd hex hb
      let ec : (⋀[A]^(k₁+1) V) ≃ₗ[A] (⋀[A]^k₀ V) :=
        LinearEquiv.ofEq _ _ (congrArg (fun k => ⋀[A]^k V) hdegree.symm)
      let em := eM.exteriorPower k₁
      let ep := ec ≪≫ₗ eV.exteriorPower k₀
      let wedge := TensorProduct.congr em.symm (LinearEquiv.refl A (⋀[A]^1 W)) ≪≫ₗ ses ≪≫ₗ ep
      let zeroGen := ιMulti A 0 (fun _ => (0 : T.X (-1)))
      let out := (TensorProduct.rid A (⋀[A]^1 W)).toLinearMap.comp
        (TensorProduct.map ((eW.exteriorPower 1).symm.toLinearMap) (LinearMap.applyₗ (R := A) (M₂ := A) zeroGen))
      let k := out.comp (affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁).toLinearMap
      let G := Scheme.Modules.pullback f
      let F : ModuleCat A ⥤ (Spec (CommRingCat.of A)).Modules := tilde.functor (CommRingCat.of A)
      letI : F.Monoidal := @TauCeti.AlgebraicGeometry.tildeMonoidal (CommRingCat.of A)
      let sesHom : ModuleCat.of A ((⋀[A]^k₁ M) ⊗[A] (⋀[A]^1 W)) ⟶ V.exteriorPower (k₁+1) :=
        ModuleCat.ofHom ses.toLinearMap
      let eN := aN ≪≫ F.mapIso em.toModuleIso
      let eE := aE ≪≫ F.mapIso ep.toModuleIso
      let D := (ihom N).obj (𝟙_ Y.Modules)
      let Xtop : ModuleCat A := (P.X (-1)).exteriorPower k₁
      let D' := ModuleCat.of A (Module.Dual A (⋀[A]^k₁ (P.X (-1))))
      let j : D' ≅ (ihom Xtop).obj (𝟙_ (ModuleCat A)) :=
        (ModuleCat.homLinearEquiv (R := A) (S := A) (M := Xtop)
          (N := 𝟙_ (ModuleCat A))).toModuleIso.symm
      let c := @asIso _ _ _ _ ((G.ihomComparison N).app (𝟙_ Y.Modules))
        (f.isIso_pullback_ihomComparison_app N (𝟙_ Y.Modules)) ≪≫
        (ihom (G.obj N)).mapIso (Scheme.Modules.pullbackObjUnitIso f)
      let h1a : F.obj D' ≅ F.obj ((ihom Xtop).obj (𝟙_ (ModuleCat A))) := F.mapIso j
      let h1b : F.obj ((ihom Xtop).obj (𝟙_ (ModuleCat A))) ≅
          (ihom (F.obj Xtop)).obj (F.obj (𝟙_ (ModuleCat A))) :=
        (TauCeti.AlgebraicGeometry.tildeIhomIso (R := CommRingCat.of A) Xtop).app (𝟙_ (ModuleCat A))
      let h1 : F.obj D' ≅ (ihom (F.obj Xtop)).obj (F.obj (𝟙_ (ModuleCat A))) := h1a ≪≫ h1b
      let h2 : (ihom (F.obj Xtop)).obj (F.obj (𝟙_ (ModuleCat A))) ≅
          (ihom (F.obj Xtop)).obj (𝟙_ (Spec (CommRingCat.of A)).Modules) :=
        (ihom (F.obj Xtop)).mapIso (Functor.Monoidal.εIso F).symm
      let h := h1 ≪≫ h2
      let ed := c ≪≫ (MonoidalClosed.internalHom.mapIso eN.symm.op).app (𝟙_ (Spec (CommRingCat.of A)).Modules) ≪≫ h.symm
      let μN := Functor.Monoidal.μIso G N Q
      let μE := Functor.Monoidal.μIso G E D
      let α := μE.symm ≪≫ MonoidalCategory.tensorIso eE ed ≪≫ Functor.Monoidal.μIso F (ModuleCat.of A (⋀[A]^k₀ (P.X 0))) D'
      let σ : E ⊗ D ⟶ Q := (wS.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
        (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
      α.inv ≫ G.map σ ≫ aQ.hom = F.map (ModuleCat.ofHom k) := by
  intro N E G0 F0 cN cE iN iE iQ aN aE aQ hRel dP P T eNeg ePos eW hP hT _ g _ hs₀ hs₁ hg
    ses ec em ep wedge zeroGen out k G F sesHom eN eE D Xtop D' j c h1a h1b h1 h2 h ed μN μE α σ
  have hw := affine_pullback_ses_wedge_square f Ns Es Q k₁ a bs wS.hom hwS M V W hM hW
    (ModuleCat.ofHom d) (ModuleCat.ofHom b) hd hex hb eM eV eQ ha hbs
  have hk := surjDet_double_self_evaluated M V Z W k₀ k₁ hdegree hM hW d q b hd hex hb
    hP hT g hs₀ hs₁ hg
  have hb' := affine_contraction_bridge_changed_basis f N Q E wS (P.X (-1)) W
    (ModuleCat.of A (⋀[A]^k₀ (P.X 0))) (M.exteriorPower k₁) (V.exteriorPower (k₁+1))
    k₁ ses em ep aN aQ aE k hk hw
  exact hb'
end HodgeAtoms
