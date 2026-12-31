module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_local_det_tilde_factor_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.double_self_wedge_contraction_bridge
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem affine_source_factor_contraction {S Y P0 : Scheme.{u}} (p : P0 ⟶ S) (i : Y ⟶ P0)
    (hi : IsRegularClosedImmersion i) (k : ℕ) [Smooth p] [SmoothOfRelativeDimension (k+1) p]
    (hE : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ Nonempty
      (SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin ((k+1)-1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {A : Type u} [CommRing A] [Nontrivial A] (f : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion f]
    (M V Z W : ModuleCat.{u} A) [Subsingleton Z]
    [Module.Finite A M] [Module.Projective A M] [Module.Finite A W] [Module.Projective A W]
    (Q : Y.Modules) :
    letI : IsClosedImmersion i := hi.1
    let ap : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P0.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv S.sheaf P0.sheaf).symm ⟨p.c⟩
    let Ω : P0.Modules := (PresheafOfModules.sheafification (𝟙 P0.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' ap.hom)
    let Ns : Y.Modules := i.conormal.obj
    let Es := (Scheme.Modules.pullback i).obj Ω
    let N := (SheafOfModules.exteriorPower Y.sheaf k).obj Ns
    let E := (SheafOfModules.exteriorPower Y.sheaf (k+1)).obj Es
    ∀ [Ns.IsQuasicoherent] [Es.IsQuasicoherent] [E.IsQuasicoherent] [N.IsFinitePresentation]
      (a : Ns ⟶ Es) (bs : Es ⟶ Q) (w : N ⊗ Q ≅ E)
      (hw : (𝟙 N ⊗ₘ bs) ≫ w.hom = ((SheafOfModules.exteriorPower Y.sheaf k).map a ⊗ₘ
        (SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app Es) ≫ SheafOfModules.exteriorPowerMul Es k 1)
      (hM : ∀ p, Module.rankAtStalk (R := A) M p = k)
      (hW : ∀ p, Module.rankAtStalk (R := A) W p = 1)
      (d : M →ₗ[A] V) (q : Z ⟶ W) (b : V →ₗ[A] W)
      (hd : Function.Injective d) (hex : Function.Exact d b) (hb : Function.Surjective b)
      (eM : (Scheme.Modules.pullback f).obj Ns ≅ tilde M)
      (eV : (Scheme.Modules.pullback f).obj Es ≅ tilde V)
      (eQ : (Scheme.Modules.pullback f).obj Q ≅ tilde W)
      (ha : (Scheme.Modules.pullback f).map a ≫ eV.hom = eM.hom ≫ tilde.map (ModuleCat.ofHom d))
      (hbs : (Scheme.Modules.pullback f).map bs ≫ eQ.hom = eV.hom ≫ tilde.map (ModuleCat.ofHom b)),
    let hRel : (ComplexShape.up ℤ).Rel (-1) 0 := by simp
    let dP := ModuleCat.ofHom (d.baseChange A)
    let P := HomologicalComplex.double dP hRel
    let T := HomologicalComplex.double q hRel
    ∀ (hP : HasTwoTermProjectiveRanks P (k+1) k) (hT : HasTwoTermProjectiveRanks T 1 0)
      (g : P ⟶ T) [QuasiIso g]
      (hs₀ : Function.Surjective (g.f 0).hom) (hs₁ : Function.Surjective (g.f (-1)).hom)
      (hg : g.f 0 ≫ (HomologicalComplex.doubleXIso₁ q hRel (by decide)).hom =
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫ ModuleCat.ofHom (b.liftBaseChange A)),
    letI : Module.Finite A (P.X (-1)) := hP.finite₁
    letI : Module.Projective A (P.X (-1)) := hP.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hP.rank₁
    letI : Module.FinitePresentation A ((P.X (-1)).exteriorPower k) :=
      Module.finitePresentation_of_projective A (⋀[A]^k (P.X (-1)))
    letI : Module.FinitePresentation A ((P.X (-1)).exteriorPower (k+1-1)) := by
      rw [Nat.add_sub_cancel]
      infer_instance
    letI : ((SheafOfModules.exteriorPower Y.sheaf (k+1-1)).obj Ns).IsFinitePresentation := by
      simpa only [Nat.add_sub_cancel] using (inferInstance : N.IsFinitePresentation)
    let F := tilde.functor (CommRingCat.of A)
    let G := Scheme.Modules.pullback f
    let neg := (TensorProduct.lid A M).symm.toModuleIso ≪≫ (HomologicalComplex.doubleXIso₀ dP hRel).symm
    let pos := (TensorProduct.lid A V).symm.toModuleIso ≪≫ (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
    let β := affineLocalDeterminantTildeIso p i (k+1) hi (by omega) hE f (P.X 0) (P.X (-1))
      (eV ≪≫ F.mapIso pos) (eM ≪≫ F.mapIso neg)
    let D := (ihom N).obj (𝟙_ Y.Modules)
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
    let e := eqToIso (localDeterminantLine_eq p i (k+1) inferInstance (by omega) hi hE)
    let aQ := eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁ W)).symm
    let eW := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
    let zeroGen := ιMulti A 0 (fun _ => (0 : T.X (-1)))
    let out := (TensorProduct.rid A (⋀[A]^1 W)).toLinearMap.comp
      (TensorProduct.map ((eW.exteriorPower 1).symm.toLinearMap) (LinearMap.applyₗ (R := A) (M₂ := A) zeroGen))
    let map := out.comp (affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁).toLinearMap
    β.inv ≫ G.map e.hom ≫ G.map σ ≫ aQ.hom = F.map (ModuleCat.ofHom map) := by
  intro ap Ω Ns Es N E _ _ _ _ a bs w hw hM hW d q b hd hex hb eM eV eQ ha hbs hRel dP P T hP hT g _ hs₀ hs₁ hg F G neg pos β D σ e aQ eW zeroGen out map
  letI : F.Monoidal := @TauCeti.AlgebraicGeometry.tildeMonoidal (CommRingCat.of A)
  letI : Module.Finite A (P.X (-1)) := hP.finite₁
  letI : Module.Projective A (P.X (-1)) := hP.projective₁
  letI := exteriorPower.invertible_of_rankAtStalk_eq hP.rank₁
  letI : Module.FinitePresentation A ((P.X (-1)).exteriorPower k) :=
    Module.finitePresentation_of_projective A (⋀[A]^k (P.X (-1)))
  letI : Module.FinitePresentation A ((P.X (-1)).exteriorPower (k+1-1)) := by
    rw [Nat.add_sub_cancel]
    infer_instance
  letI : ((SheafOfModules.exteriorPower Y.sheaf (k+1-1)).obj Ns).IsFinitePresentation := by
    simpa only [Nat.add_sub_cancel] using (inferInstance : N.IsFinitePresentation)
  have ht := affine_double_self_wedge_contraction_bridge f Ns Es Q M V Z W (k+1) k rfl
    a bs w hw hM hW d q b hd hex hb eM eV eQ ha hbs hP hT g hs₀ hs₁ hg
  have hf := affine_local_det_tilde_factor_basis p i (k+1) hi (by omega) hE f V M (P.X 0) (P.X (-1)) eV eM pos neg
  let cN : G.obj N ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf k).obj (tilde M) :=
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison f k).app Ns) ≪≫
      (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf k).mapIso eM
  let cE : G.obj E ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf (k+1)).obj (tilde V) :=
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison f (k+1)).app Es) ≪≫
      (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf (k+1)).mapIso eV
  let eNeg : M ≃ₗ[A] P.X (-1) := (TensorProduct.lid A M).symm ≪≫ₗ (HomologicalComplex.doubleXIso₀ dP hRel).toLinearEquiv.symm
  let ePos : V ≃ₗ[A] P.X 0 := (TensorProduct.lid A V).symm ≪≫ₗ (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).toLinearEquiv.symm
  let em : (⋀[A]^k M) ≃ₗ[A] (⋀[A]^k (P.X (-1))) := eNeg.exteriorPower k
  let ep : (⋀[A]^(k+1) V) ≃ₗ[A] (⋀[A]^(k+1) (P.X 0)) := ePos.exteriorPower (k+1)
  let iN : F.obj (M.exteriorPower k) ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf k).obj (tilde M) :=
    TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) k M
  let iE : F.obj (V.exteriorPower (k+1)) ≅ (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf (k+1)).obj (tilde V) :=
    TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of A) (k+1) V
  let bN : G.obj N ≅ F.obj (M.exteriorPower k) := cN ≪≫ iN.symm
  let bE : G.obj E ≅ F.obj (V.exteriorPower (k+1)) := cE ≪≫ iE.symm
  let aN : G.obj N ≅ F.obj ((P.X (-1)).exteriorPower k) := bN ≪≫ F.mapIso em.toModuleIso
  let aE : G.obj E ≅ F.obj ((P.X 0).exteriorPower (k+1)) := bE ≪≫ F.mapIso ep.toModuleIso
  let Xtop := (P.X (-1)).exteriorPower k
  let D' := ModuleCat.of A (Module.Dual A (⋀[A]^k (P.X (-1))))
  let j : D' ≅ (ihom Xtop).obj (𝟙_ (ModuleCat A)) :=
    (ModuleCat.homLinearEquiv (R := A) (S := A) (M := Xtop) (N := 𝟙_ (ModuleCat A))).toModuleIso.symm
  let c : G.obj D ≅ (ihom (G.obj N)).obj (𝟙_ (Spec (CommRingCat.of A)).Modules) :=
    @asIso _ _ _ _ ((G.ihomComparison N).app (𝟙_ Y.Modules)) (f.isIso_pullback_ihomComparison_app N (𝟙_ Y.Modules)) ≪≫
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
  let α : G.obj (E ⊗ D) ≅ F.obj (((P.X 0).exteriorPower (k+1)) ⊗ D') :=
    (Functor.Monoidal.μIso G E D).symm ≪≫ MonoidalCategory.tensorIso aE ed ≪≫
      Functor.Monoidal.μIso F ((P.X 0).exteriorPower (k+1)) D'
  have hf' : β = G.mapIso e ≪≫ α := by
    exact hf
  have ht' : α.inv ≫ G.map σ ≫ aQ.hom = F.map (ModuleCat.ofHom map) := by
    exact ht
  rw [hf']
  simp only [Iso.trans_inv]
  change α.inv ≫ (G.mapIso e).inv ≫ (G.mapIso e).hom ≫ G.map σ ≫ aQ.hom = _
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using ht'
end HodgeAtoms
