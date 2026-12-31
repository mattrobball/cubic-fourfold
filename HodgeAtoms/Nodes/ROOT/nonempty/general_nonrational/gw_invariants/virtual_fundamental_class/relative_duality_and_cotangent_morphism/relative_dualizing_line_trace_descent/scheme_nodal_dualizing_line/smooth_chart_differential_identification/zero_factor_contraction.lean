module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_local_det_tilde_factor_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.zero_kernel_contraction_bridge
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem affine_zero_factor_contraction {S Y P : Scheme.{u}} (p : P ⟶ S) (i : Y ⟶ P)
    (hi : IsRegularClosedImmersion i) [Smooth p] [SmoothOfRelativeDimension 1 p]
    (hE : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ Nonempty
      (SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin (1-1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : Type u} [CommRing A] (f : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion f]
    (Z V : ModuleCat.{u} A) [Module.Finite A Z] [Module.Projective A Z]
    [Module.Finite A V] [Module.Projective A V] (Q : Y.Modules) :
    letI : IsClosedImmersion i := hi.1
    let ap : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' ap.hom)
    let Ns : Y.Modules := i.conormal.obj
    let Es := (Scheme.Modules.pullback i).obj Ω
    let N := (SheafOfModules.exteriorPower Y.sheaf 0).obj Ns
    let E := (SheafOfModules.exteriorPower Y.sheaf 1).obj Es
    ∀ [Ns.IsQuasicoherent] [Es.IsQuasicoherent] [E.IsQuasicoherent] [N.IsFinitePresentation]
      (a : Ns ⟶ Es) (bs : Es ⟶ Q) (w : N ⊗ Q ≅ E)
      (hw : (𝟙 N ⊗ₘ bs) ≫ w.hom = ((SheafOfModules.exteriorPower Y.sheaf 0).map a ⊗ₘ
        (SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app Es) ≫ SheafOfModules.exteriorPowerMul Es 0 1)
      (hZ : ∀ p, Module.rankAtStalk (R := A) Z p = 0)
      (hV : ∀ p, Module.rankAtStalk (R := A) V p = 1)
      (d : Z →ₗ[A] V) (hd : Function.Injective d)
      (hex : Function.Exact d (LinearMap.id : V →ₗ[A] V))
      (eZ : (Scheme.Modules.pullback f).obj Ns ≅ tilde Z)
      (eV : (Scheme.Modules.pullback f).obj Es ≅ tilde V)
      (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde V)
      (ha : (Scheme.Modules.pullback f).map a ≫ eV.hom = eZ.hom ≫ tilde.map (ModuleCat.ofHom d))
      (hb : (Scheme.Modules.pullback f).map bs ≫ eQ.hom = eV.hom ≫ tilde.map (ModuleCat.ofHom (LinearMap.id : V →ₗ[A] V))),
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let q := ModuleCat.ofHom d
    let T := HomologicalComplex.double q hRel
    ∀ (hT : HasTwoTermProjectiveRanks T 1 0),
    letI : Module.Finite A (T.X (-1)) := hT.finite₁
    letI : Module.Projective A (T.X (-1)) := hT.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hT.rank₁
    letI : Module.FinitePresentation A ((T.X (-1)).exteriorPower 0) :=
      Module.finitePresentation_of_projective A (⋀[A]^0 (T.X (-1)))
    let F := tilde.functor (CommRingCat.of A)
    let G := Scheme.Modules.pullback f
    let neg := (HomologicalComplex.doubleXIso₀ q hRel).symm
    let pos := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).symm
    let β := affineLocalDeterminantTildeIso p i 1 hi (by decide) hE f (T.X 0) (T.X (-1))
      (eV ≪≫ F.mapIso pos) (eZ ≪≫ F.mapIso neg)
    let D := (ihom N).obj (𝟙_ Y.Modules)
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
    let e := eqToIso (localDeterminantLine_eq p i 1 inferInstance (by decide) hi hE)
    let aQ := eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁ V)).symm
    let ep := pos.toLinearEquiv.exteriorPower 1
    let zeroGen := ιMulti A 0 (fun _ => (0 : T.X (-1)))
    let out := (TensorProduct.rid A (⋀[A]^1 V)).toLinearMap.comp
      (TensorProduct.map ep.symm.toLinearMap (LinearMap.applyₗ (R := A) (M₂ := A) zeroGen))
    ∀ (σLine : localDeterminantLine p i 1 inferInstance (by decide) hi hE ≅ Q),
      σLine.hom = e.hom ≫ σ →
      β.inv ≫ G.map σLine.hom ≫ aQ.hom = F.map (ModuleCat.ofHom out) := by
  intro ap Ω Ns Es N E _ _ _ _ a bs w hw hZ hV d hd hex eZ eV eQ ha hb hRel q T hT F G neg pos β D σ e aQ ep zeroGen out σLine hσLine
  letI : F.Monoidal := @TauCeti.AlgebraicGeometry.tildeMonoidal (CommRingCat.of A)
  letI : Module.Finite A (T.X (-1)) := hT.finite₁
  letI : Module.Projective A (T.X (-1)) := hT.projective₁
  letI := exteriorPower.invertible_of_rankAtStalk_eq hT.rank₁
  letI : Module.FinitePresentation A ((T.X (-1)).exteriorPower 0) :=
    Module.finitePresentation_of_projective A (⋀[A]^0 (T.X (-1)))
  have ht := affine_zero_kernel_contraction_bridge f Ns Es Q Z V a bs w hw hZ hV d hd hex eZ eV eQ ha hb
  have hf := affine_local_det_tilde_factor_basis p i 1 hi (by decide) hE f V Z (T.X 0) (T.X (-1)) eV eZ pos neg
  let cN : G.obj N ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 0).obj (tilde Z) := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f 0).app Ns) ≪≫
    (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 0).mapIso eZ
  let cE : G.obj E ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 1).obj (tilde V) := asIso ((Scheme.Modules.pullbackExteriorPowerComparison f 1).app Es) ≪≫
    (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 1).mapIso eV
  let eNeg : Z ≃ₗ[A] T.X (-1) := (HomologicalComplex.doubleXIso₀ q hRel).toLinearEquiv.symm
  let ePos : V ≃ₗ[A] T.X 0 := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
  let em : (⋀[A]^0 Z) ≃ₗ[A] (⋀[A]^0 (T.X (-1))) := eNeg.exteriorPower 0
  let ep1 : (⋀[A]^1 V) ≃ₗ[A] (⋀[A]^1 (T.X 0)) := ePos.exteriorPower 1
  let iN : F.obj (Z.exteriorPower 0) ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 0).obj (tilde Z) :=
    TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) 0 Z
  let iE : F.obj (V.exteriorPower 1) ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf 1).obj (tilde V) :=
    TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) 1 V
  let bN : G.obj N ≅ F.obj (Z.exteriorPower 0) := cN ≪≫ iN.symm
  let bE : G.obj E ≅ F.obj (V.exteriorPower 1) := cE ≪≫ iE.symm
  let aN : G.obj N ≅ F.obj ((T.X (-1)).exteriorPower 0) := bN ≪≫ F.mapIso em.toModuleIso
  let aE : G.obj E ≅ F.obj ((T.X 0).exteriorPower 1) := bE ≪≫ F.mapIso ep1.toModuleIso
  let Xtop := (T.X (-1)).exteriorPower 0
  let D' := ModuleCat.of A (Module.Dual A (⋀[A]^0 (T.X (-1))))
  let j : D' ≅ (ihom Xtop).obj (𝟙_ (ModuleCat A)) :=
    (ModuleCat.homLinearEquiv (R := A) (S := A) (M := Xtop) (N := 𝟙_ (ModuleCat A))).toModuleIso.symm
  let c : G.obj D ≅ (ihom (G.obj N)).obj (𝟙_ (Spec (CommRingCat.of A)).Modules) := @asIso _ _ _ _ ((G.ihomComparison N).app (𝟙_ Y.Modules))
    (f.isIso_pullback_ihomComparison_app N (𝟙_ Y.Modules)) ≪≫
    (ihom (G.obj N)).mapIso (Scheme.Modules.pullbackObjUnitIso f)
  let h1a : F.obj D' ≅ F.obj ((ihom Xtop).obj (𝟙_ (ModuleCat A))) := F.mapIso j
  let h1b : F.obj ((ihom Xtop).obj (𝟙_ (ModuleCat A))) ≅
      (ihom (F.obj Xtop)).obj (F.obj (𝟙_ (ModuleCat A))) :=
    (TauCeti.AlgebraicGeometry.tildeIhomIso (R := CommRingCat.of A) Xtop).app (𝟙_ (ModuleCat A))
  let h2 : (ihom (F.obj Xtop)).obj (F.obj (𝟙_ (ModuleCat A))) ≅
      (ihom (F.obj Xtop)).obj (𝟙_ (Spec (CommRingCat.of A)).Modules) :=
    (ihom (F.obj Xtop)).mapIso (Functor.Monoidal.εIso F).symm
  let d0 : F.obj D' ≅ (ihom (F.obj Xtop)).obj (𝟙_ (Spec (CommRingCat.of A)).Modules) := h1a ≪≫ h1b ≪≫ h2
  let ed : G.obj D ≅ F.obj D' := c ≪≫ (MonoidalClosed.internalHom.mapIso aN.symm.op).app (𝟙_ (Spec (CommRingCat.of A)).Modules) ≪≫ d0.symm
  let α : G.obj (E ⊗ D) ≅ F.obj (((T.X 0).exteriorPower 1) ⊗ D') := (Functor.Monoidal.μIso G E D).symm ≪≫ MonoidalCategory.tensorIso aE ed ≪≫
    Functor.Monoidal.μIso F ((T.X 0).exteriorPower 1) D'
  have hf' : β = G.mapIso e ≪≫ α := by exact hf
  have ht' : α.inv ≫ G.map σ ≫ aQ.hom = F.map (ModuleCat.ofHom out) := by exact ht
  have hbase : β.inv ≫ G.map e.hom ≫ G.map σ ≫ aQ.hom = F.map (ModuleCat.ofHom out) := by
    rw [hf']
    simp only [Iso.trans_inv]
    change α.inv ≫ (G.mapIso e).inv ≫ (G.mapIso e).hom ≫ G.map σ ≫ aQ.hom = _
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using ht'
  rw [hσLine, Functor.map_comp]
  exact hbase
end HodgeAtoms
