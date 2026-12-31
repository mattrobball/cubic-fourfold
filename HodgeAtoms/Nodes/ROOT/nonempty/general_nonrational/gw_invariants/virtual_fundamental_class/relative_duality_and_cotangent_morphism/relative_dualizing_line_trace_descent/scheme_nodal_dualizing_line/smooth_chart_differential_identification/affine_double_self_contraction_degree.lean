module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.double_self_wedge_contraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.pullback_exterior_degree_cast

public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped TensorProduct MonoidalCategory
universe u
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The contraction bridge for a determinant equation in an arbitrary degree
equal to one more than the rank of the kernel, written with the affine
description of the two exterior powers by the terms of the two-term complex. -/
@[blueprint "HodgeAtoms.affine_double_self_contraction_degree"]
theorem affine_double_self_contraction_degree {A : Type u} [CommRing A] [Nontrivial A]
    {Y : Scheme.{u}} (f : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion f]
    (Ns Es Q : Y.Modules) (M V Z W : ModuleCat.{u} A) [Subsingleton Z]
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A W] [Module.Projective A W]
    (k₀ k₁ : ℕ) (hdegree : k₀ = k₁ + 1)
    [((SheafOfModules.exteriorPower Y.sheaf k₁).obj Ns).IsFinitePresentation]
    (a : Ns ⟶ Es) (bs : Es ⟶ Q)
    (wS : (SheafOfModules.exteriorPower Y.sheaf k₁).obj Ns ⊗ Q ≅
      (SheafOfModules.exteriorPower Y.sheaf k₀).obj Es)
    (hwS : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf k₁).obj Ns) ⊗ₘ bs) ≫ wS.hom =
      (((SheafOfModules.exteriorPower Y.sheaf k₁).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app Es)) ≫
          SheafOfModules.exteriorPowerMul Es k₁ 1 ≫
          eqToHom (congrArg (fun k => (SheafOfModules.exteriorPower Y.sheaf k).obj Es)
            hdegree.symm))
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
    let E : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf k₀).obj Es
    let G := Scheme.Modules.pullback f
    let F : ModuleCat A ⥤ (Spec (CommRingCat.of A)).Modules := tilde.functor (CommRingCat.of A)
    letI : F.Monoidal := @TauCeti.AlgebraicGeometry.tildeMonoidal (CommRingCat.of A)
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (d.baseChange A)
    let P := HomologicalComplex.double dP hRel
    let T := HomologicalComplex.double q hRel
    let eMlin : M ≃ₗ[A] P.X (-1) := (TensorProduct.lid A M).symm ≪≫ₗ
      (HomologicalComplex.doubleXIso₀ dP hRel).toLinearEquiv.symm
    let eVlin : V ≃ₗ[A] P.X 0 := (TensorProduct.lid A V).symm ≪≫ₗ
      (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).toLinearEquiv.symm
    let eW : W ≃ₗ[A] T.X 0 := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
    ∀ (hP : HasTwoTermProjectiveRanks P k₀ k₁) (hT : HasTwoTermProjectiveRanks T 1 0)
      [Module.FinitePresentation A ((P.X (-1)).exteriorPower k₁)]
      (g : P ⟶ T) [QuasiIso g]
      (hs₀ : Function.Surjective (g.f 0).hom) (hs₁ : Function.Surjective (g.f (-1)).hom),
      g.f 0 ≫ (HomologicalComplex.doubleXIso₁ q hRel (by decide)).hom =
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫ ModuleCat.ofHom (b.liftBaseChange A) →
      let zeroGen := ιMulti A 0 (fun _ => (0 : T.X (-1)))
      let out := (TensorProduct.rid A (⋀[A]^1 W)).toLinearMap.comp
        (TensorProduct.map ((eW.exteriorPower 1).symm.toLinearMap) (LinearMap.applyₗ (R := A) (M₂ := A) zeroGen))
      let k := out.comp (affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁).toLinearMap
      let Xtop : ModuleCat A := (P.X (-1)).exteriorPower k₁
      let D' := ModuleCat.of A (Module.Dual A (⋀[A]^k₁ (P.X (-1))))
      let j : D' ≅ (ihom Xtop).obj (𝟙_ (ModuleCat A)) :=
        (ModuleCat.homLinearEquiv (R := A) (S := A) (M := Xtop)
          (N := 𝟙_ (ModuleCat A))).toModuleIso.symm
      let eD := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f k₀).app Es) ≪≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf k₀).mapIso
          (eV ≪≫ F.mapIso eVlin.toModuleIso) ≪≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) k₀ (P.X 0)).symm
      let eNN := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f k₁).app Ns) ≪≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf k₁).mapIso
          (eM ≪≫ F.mapIso eMlin.toModuleIso) ≪≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) k₁ (P.X (-1))).symm
      let c := @asIso _ _ _ _ ((G.ihomComparison N).app (𝟙_ Y.Modules))
        (f.isIso_pullback_ihomComparison_app N (𝟙_ Y.Modules)) ≪≫
        (ihom (G.obj N)).mapIso (Scheme.Modules.pullbackObjUnitIso f)
      let d0 := F.mapIso j ≪≫
        (TauCeti.AlgebraicGeometry.tildeIhomIso (R := CommRingCat.of A) Xtop).app (𝟙_ (ModuleCat A)) ≪≫
        (ihom (F.obj Xtop)).mapIso (Functor.Monoidal.εIso F).symm
      let eDual := c ≪≫ (MonoidalClosed.internalHom.mapIso eNN.symm.op).app
        (𝟙_ (Spec (CommRingCat.of A)).Modules) ≪≫ d0.symm
      let D := (ihom N).obj (𝟙_ Y.Modules)
      let α := (Functor.Monoidal.μIso G E D).symm ≪≫ MonoidalCategory.tensorIso eD eDual ≪≫
        Functor.Monoidal.μIso F (ModuleCat.of A (⋀[A]^k₀ (P.X 0))) D'
      let σ : E ⊗ D ⟶ Q := (wS.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
        (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
      G.map σ ≫ (eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁ W)).symm).hom =
        α.hom ≫ F.map (ModuleCat.ofHom k) := by
  intro N E G F hRel dP P T eMlin eVlin eW hP hT _ g _ hs₀ hs₁ hg zeroGen out k Xtop D' j
    eD eNN c d0 eDual D α σ
  subst hdegree
  have hwS' : (𝟙 ((SheafOfModules.exteriorPower Y.sheaf k₁).obj Ns) ⊗ₘ bs) ≫ wS.hom =
      (((SheafOfModules.exteriorPower Y.sheaf k₁).map a) ⊗ₘ
        ((SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app Es)) ≫
          SheafOfModules.exteriorPowerMul Es k₁ 1 := by
    simpa only [eqToHom_refl, Category.comp_id] using hwS
  have hbr := affine_double_self_wedge_contraction_bridge f Ns Es Q M V Z W (k₁+1) k₁ rfl
    a bs wS hwS' hM hW d q b hd hex hb eM eV eQ ha hbs hP hT g hs₀ hs₁ hg
  have hD := pullback_exterior_degree_cast (R := CommRingCat.of A) f Es eV eVlin
    (k₁+1) (k₁+1) rfl
  have hN := pullback_exterior_degree_cast (R := CommRingCat.of A) f Ns eM eMlin k₁ k₁ rfl
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hD hN
  have hD' : eD = _ := (Iso.trans_assoc _ _ _).symm.trans (Iso.ext hD.symm)
  have hN' : eNN = _ := (Iso.trans_assoc _ _ _).symm.trans (Iso.ext hN.symm)
  refine (Iso.inv_comp_eq α).1 ?_
  dsimp only [α, eDual]
  rw [hD', hN']
  exact hbr

end HodgeAtoms
