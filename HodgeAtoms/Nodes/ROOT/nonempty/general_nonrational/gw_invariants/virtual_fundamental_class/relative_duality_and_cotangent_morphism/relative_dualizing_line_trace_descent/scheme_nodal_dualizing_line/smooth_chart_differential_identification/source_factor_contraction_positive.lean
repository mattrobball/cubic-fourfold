module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.source_factor_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.affine_local_det_tilde_factor_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.double_self_wedge_contraction_bridge
public section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct exteriorPower MonoidalClosed
open scoped MonoidalCategory TensorProduct
universe u
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem affine_source_factor_contraction_positive {S Y P0 : Scheme.{u}} (p : P0 ⟶ S) (i : Y ⟶ P0)
    (hi : IsRegularClosedImmersion i) (n : ℕ) (hn : 1 ≤ n) [Smooth p] [SmoothOfRelativeDimension n p]
    (hE : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ Nonempty
      (SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin ((n-1)))) ≅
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
    let N := (SheafOfModules.exteriorPower Y.sheaf (n-1)).obj Ns
    let E := (SheafOfModules.exteriorPower Y.sheaf n).obj Es
    ∀ [Ns.IsQuasicoherent] [Es.IsQuasicoherent] [E.IsQuasicoherent] [N.IsFinitePresentation]
      (a : Ns ⟶ Es) (bs : Es ⟶ Q) (w : N ⊗ Q ≅ E)
      (hw : (𝟙 N ⊗ₘ bs) ≫ w.hom = ((SheafOfModules.exteriorPower Y.sheaf (n-1)).map a ⊗ₘ
        (SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app Es) ≫ SheafOfModules.exteriorPowerMul Es (n-1) 1 ≫
        eqToHom (congrArg (fun j => (SheafOfModules.exteriorPower Y.sheaf j).obj Es) (Nat.sub_add_cancel hn)))
      (hM : ∀ p, Module.rankAtStalk (R := A) M p = (n-1))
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
    ∀ (hP : HasTwoTermProjectiveRanks P n (n-1)) (hT : HasTwoTermProjectiveRanks T 1 0)
      (g : P ⟶ T) [QuasiIso g]
      (hs₀ : Function.Surjective (g.f 0).hom) (hs₁ : Function.Surjective (g.f (-1)).hom)
      (hg : g.f 0 ≫ (HomologicalComplex.doubleXIso₁ q hRel (by decide)).hom =
        (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).hom ≫ ModuleCat.ofHom (b.liftBaseChange A)),
    letI : Module.Finite A (P.X (-1)) := hP.finite₁
    letI : Module.Projective A (P.X (-1)) := hP.projective₁
    letI := exteriorPower.invertible_of_rankAtStalk_eq hP.rank₁
    letI : Module.FinitePresentation A ((P.X (-1)).exteriorPower (n-1)) :=
      Module.finitePresentation_of_projective A (⋀[A]^(n-1) (P.X (-1)))
    let F := tilde.functor (CommRingCat.of A)
    let G := Scheme.Modules.pullback f
    let neg := (TensorProduct.lid A M).symm.toModuleIso ≪≫ (HomologicalComplex.doubleXIso₀ dP hRel).symm
    let pos := (TensorProduct.lid A V).symm.toModuleIso ≪≫ (HomologicalComplex.doubleXIso₁ dP hRel (by decide)).symm
    let β := affineLocalDeterminantTildeIso p i n hi hn hE f (P.X 0) (P.X (-1))
      (eV ≪≫ F.mapIso pos) (eM ≪≫ F.mapIso neg)
    let D := (ihom N).obj (𝟙_ Y.Modules)
    let σ : E ⊗ D ⟶ Q := (w.inv ⊗ₘ 𝟙 D) ≫ ((β_ N Q).hom ⊗ₘ 𝟙 D) ≫
      (α_ Q N D).hom ≫ (𝟙 Q ⊗ₘ (ihom.ev N).app (𝟙_ Y.Modules)) ≫ (ρ_ Q).hom
    let e := eqToIso (localDeterminantLine_eq p i n inferInstance hn hi hE)
    let aQ := eQ ≪≫ (F.mapIso (ModuleCat.exteriorPower.iso₁ W)).symm
    let eW := (HomologicalComplex.doubleXIso₁ q hRel (by decide)).toLinearEquiv.symm
    let zeroGen := ιMulti A 0 (fun _ => (0 : T.X (-1)))
    let out := (TensorProduct.rid A (⋀[A]^1 W)).toLinearMap.comp
      (TensorProduct.map ((eW.exteriorPower 1).symm.toLinearMap) (LinearMap.applyₗ (R := A) (M₂ := A) zeroGen))
    let map := out.comp (affineSurjectiveTwoTermDetIso hP hT g hs₀ hs₁).toLinearMap
    ∀ (σLine : localDeterminantLine p i n inferInstance hn hi hE ≅ Q),
      σLine.hom = e.hom ≫ σ →
      β.inv ≫ G.map σLine.hom ≫ aQ.hom = F.map (ModuleCat.ofHom map) := by
  cases n with
  | zero => omega
  | succ k =>
    intro ap Ω Ns Es N E hNs hEs hE0 hN a bs w hw hM hW d q b hd hex hb eM eV eQ ha hbs hRel dP P T hP hT g _ hs₀ hs₁ hg F G neg pos β D σ e aQ eW zeroGen out map σLine hσLine
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, eqToHom_refl, Category.comp_id] at hE hw hM hP ⊢
    have hw' : (𝟙 N ⊗ₘ bs) ≫ w.hom =
        ((SheafOfModules.exteriorPower Y.sheaf k).map a ⊗ₘ
          (SheafOfModules.exteriorPowerOneIso Y.sheaf).inv.app Es) ≫ SheafOfModules.exteriorPowerMul Es k 1 := by
      simpa only [eqToHom_refl, Category.comp_id] using hw
    letI : Ns.IsQuasicoherent := hNs
    letI : Es.IsQuasicoherent := hEs
    letI : ((SheafOfModules.exteriorPower Y.sheaf (k+1)).obj Es).IsQuasicoherent := by
      simpa only [Nat.succ_eq_add_one] using hE0
    letI : ((SheafOfModules.exteriorPower Y.sheaf k).obj Ns).IsFinitePresentation := by
      dsimp only [N] at hN
      rw [Nat.succ_sub_one] at hN
      exact hN
    have h := affine_source_factor_contraction p i hi k hE f M V Z W Q a bs w hw' hM hW d q b
      hd hex hb eM eV eQ ha hbs hP hT g hs₀ hs₁ hg
    rw [hσLine, Functor.map_comp]
    exact h
end HodgeAtoms
