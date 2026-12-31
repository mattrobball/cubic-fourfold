module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_kernel_wedge_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_ses_wedge_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_contraction_changed_basis
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "HodgeAtoms.affine_zero_kernel_contraction_bridge"]
theorem affine_zero_kernel_contraction_bridge {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (f : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion f]
    (Ns Es Q : Y.Modules) (Z V : ModuleCat.{u} A)
    [Module.Finite A Z] [Module.Projective A Z] [Module.Finite A V] [Module.Projective A V]
    [((SheafOfModules.exteriorPower Y.sheaf 0).obj Ns).IsFinitePresentation]
    (a : Ns ⟶ Es) (bs : Es ⟶ Q)
    (wS : (SheafOfModules.exteriorPower Y.sheaf 0).obj Ns ⊗ Q ≅
      (SheafOfModules.exteriorPower Y.sheaf 1).obj Es)
    (hwS : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf 0).obj Ns) ⊗ₘ bs) ≫ wS.hom =
      (((SheafOfModules.exteriorPower Y.sheaf 0).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app Es)) ≫
          SheafOfModules.exteriorPowerMul Es 0 1)
    (hZ : ∀ p, Module.rankAtStalk (R := A) Z p = 0)
    (hV : ∀ p, Module.rankAtStalk (R := A) V p = 1)
    (d : Z →ₗ[A] V) (hd : Function.Injective d)
    (hex : Function.Exact d (LinearMap.id : V →ₗ[A] V))
    (eZ : (Scheme.Modules.pullback f).obj Ns ≅ tilde Z)
    (eV : (Scheme.Modules.pullback f).obj Es ≅ tilde V)
    (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde V)
    (ha : (Scheme.Modules.pullback f).map a ≫ eV.hom = eZ.hom ≫ tilde.map (ModuleCat.ofHom d))
    (hb : (Scheme.Modules.pullback f).map bs ≫ eQ.hom =
      eV.hom ≫ tilde.map (ModuleCat.ofHom (LinearMap.id : V →ₗ[A] V))) :
    let N : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf 0).obj Ns
    let E : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf 1).obj Es
    let G : Y.Modules ⥤ (Spec (CommRingCat.of A)).Modules := Scheme.Modules.pullback f
    let F : ModuleCat A ⥤ (Spec (CommRingCat.of A)).Modules := tilde.functor (CommRingCat.of A)
    letI : F.Monoidal := @TauCeti.AlgebraicGeometry.tildeMonoidal (CommRingCat.of A)
    let cN : G.obj N ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 0).obj (tilde Z) :=
      asIso ((Scheme.Modules.pullbackExteriorPowerComparison f 0).app Ns) ≪≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 0).mapIso eZ
    let cE : G.obj E ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 1).obj (tilde V) :=
      asIso ((Scheme.Modules.pullbackExteriorPowerComparison f 1).app Es) ≪≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 1).mapIso eV
    let iN : F.obj (Z.exteriorPower 0) ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 0).obj (tilde Z) :=
      TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) 0 Z
    let iE : F.obj (V.exteriorPower 1) ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 1).obj (tilde V) :=
      TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) 1 V
    let iQ : F.obj (V.exteriorPower 1) ≅ F.obj V := F.mapIso (ModuleCat.exteriorPower.iso₁ V)
    let aN : G.obj N ≅ F.obj (Z.exteriorPower 0) := cN ≪≫ iN.symm
    let aE : G.obj E ≅ F.obj (V.exteriorPower 1) := cE ≪≫ iE.symm
    let aQ : G.obj Q ≅ F.obj (V.exteriorPower 1) := eQ ≪≫ iQ.symm
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let q := ModuleCat.ofHom d
    let T := HomologicalComplex.double q hRel
    let eNeg : Z ≃ₗ[A] T.X (-1) := (HomologicalComplex.doubleXIso₀ q hRel).toLinearEquiv.symm
    let ePos : V ≃ₗ[A] T.X 0 := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
    ∀ [Module.FinitePresentation A ((T.X (-1)).exteriorPower 0)],
      let em := eNeg.exteriorPower 0
      let ep := ePos.exteriorPower 1
      let zeroGen := ιMulti A 0 (fun _ => (0 : T.X (-1)))
      let out := (TensorProduct.rid A (⋀[A]^1 V)).toLinearMap.comp
        (TensorProduct.map (ep.symm.toLinearMap) (LinearMap.applyₗ (R := A) (M₂ := A) zeroGen))
      let eN := aN ≪≫ F.mapIso em.toModuleIso
      let eE := aE ≪≫ F.mapIso ep.toModuleIso
      let D := (ihom N).obj (𝟙_ Y.Modules)
      let Xtop : ModuleCat A := (T.X (-1)).exteriorPower 0
      let D' := ModuleCat.of A (Module.Dual A (⋀[A]^0 (T.X (-1))))
      let j : D' ≅ (ihom Xtop).obj (𝟙_ (ModuleCat A)) :=
        (ModuleCat.homLinearEquiv (R := A) (S := A) (M := Xtop) (N := 𝟙_ (ModuleCat A))).toModuleIso.symm
      let c := @asIso _ _ _ _ ((G.ihomComparison N).app (𝟙_ Y.Modules))
        (f.isIso_pullback_ihomComparison_app N (𝟙_ Y.Modules)) ≪≫
        (ihom (G.obj N)).mapIso (Scheme.Modules.pullbackObjUnitIso f)
      let h1a : F.obj D' ≅ F.obj ((ihom Xtop).obj (𝟙_ (ModuleCat A))) := F.mapIso j
      let h1b : F.obj ((ihom Xtop).obj (𝟙_ (ModuleCat A))) ≅
          (ihom (F.obj Xtop)).obj (F.obj (𝟙_ (ModuleCat A))) :=
        (TauCeti.AlgebraicGeometry.tildeIhomIso (R := CommRingCat.of A) Xtop).app (𝟙_ (ModuleCat A))
      let h2 : (ihom (F.obj Xtop)).obj (F.obj (𝟙_ (ModuleCat A))) ≅
          (ihom (F.obj Xtop)).obj (𝟙_ (Spec (CommRingCat.of A)).Modules) :=
        (ihom (F.obj Xtop)).mapIso (Functor.Monoidal.εIso F).symm
      let h := h1a ≪≫ h1b ≪≫ h2
      let ed := c ≪≫ (MonoidalClosed.internalHom.mapIso eN.symm.op).app (𝟙_ (Spec (CommRingCat.of A)).Modules) ≪≫ h.symm
      let μE := Functor.Monoidal.μIso G E D
      let α := μE.symm ≪≫ MonoidalCategory.tensorIso eE ed ≪≫ Functor.Monoidal.μIso F (ModuleCat.of A (⋀[A]^1 (T.X 0))) D'
      let σ : E ⊗ D ⟶ Q := (wS.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
        (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
      α.inv ≫ G.map σ ≫ aQ.hom = F.map (ModuleCat.ofHom out) := by
  intro N E G F cN cE iN iE iQ aN aE aQ hRel q T eNeg ePos _ em ep zeroGen out eN eE D Xtop D' j c h1a h1b h2 h ed μE α σ
  have hw := affine_pullback_ses_wedge_square f Ns Es Q 0 a bs wS.hom hwS Z V V hZ hV
    (ModuleCat.ofHom d) (ModuleCat.ofHom (LinearMap.id : V →ₗ[A] V)) hd hex Function.surjective_id eZ eV eQ ha hb
  have hk := zero_kernel_wedge_evaluation Z V hZ hV d hd hex
  let ses := sesDetIso hZ hV d (LinearMap.id : V →ₗ[A] V) hd hex Function.surjective_id
  exact affine_contraction_bridge_changed_basis f N Q E wS (T.X (-1)) V
    (ModuleCat.of A (⋀[A]^1 (T.X 0))) (Z.exteriorPower 0) (V.exteriorPower 1)
    0 ses em ep aN aQ aE out hk hw
end HodgeAtoms
