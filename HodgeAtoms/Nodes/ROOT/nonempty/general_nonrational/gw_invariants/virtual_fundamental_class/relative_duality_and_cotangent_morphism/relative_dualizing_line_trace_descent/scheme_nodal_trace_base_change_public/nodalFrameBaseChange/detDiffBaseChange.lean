module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.omegaBaseChange
public import StacksFrontier.AlgebraicGeometry.Descent.FrobeniusVectPullback
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalFrameBaseChange.projectiveTwistBaseChange
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp pullbackCongr
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

/-- The exterior-power pullback comparison is compatible with the square comparison
`modulesPullbackSquareIso` for any commuting square of schemes. -/
theorem pullbackExteriorPowerComparison_square
    {C P C' P' : Scheme.{u}} {g' : C' ⟶ C} {i : C ⟶ P} {i' : C' ⟶ P'} {h : P' ⟶ P}
    (w : g' ≫ i = i' ≫ h) (n : ℕ) (Ω : P.Modules) :
    (pullback g').map ((pullbackExteriorPowerComparison i n).app Ω) ≫
        (pullbackExteriorPowerComparison g' n).app ((pullback i).obj Ω) ≫
        (SheafOfModules.exteriorPower C'.sheaf n).map
          ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app Ω) =
      (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app
          ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≫
        (pullback i').map ((pullbackExteriorPowerComparison h n).app Ω) ≫
        (pullbackExteriorPowerComparison i' n).app ((pullback h).obj Ω) := by
  let W_C' : C'.Modules ⥤ C'.Modules := SheafOfModules.exteriorPower C'.sheaf n
  let W_P : P.Modules ⥤ P.Modules := SheafOfModules.exteriorPower P.sheaf n
  have h1 := TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp g' i n Ω
  have h2 := TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_congr w n Ω
  have h3 := TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp i' h n Ω
  have h1' : (pullback g').map ((pullbackExteriorPowerComparison i n).app Ω) ≫
      (pullbackExteriorPowerComparison g' n).app ((pullback i).obj Ω) ≫
      W_C'.map ((pullbackComp g' i).hom.app Ω) =
      (pullbackComp g' i).hom.app (W_P.obj Ω) ≫
        (pullbackExteriorPowerComparison (g' ≫ i) n).app Ω := by
    have ha := congrArg (fun m => (pullbackComp g' i).hom.app (W_P.obj Ω) ≫ m ≫
      W_C'.map ((pullbackComp g' i).hom.app Ω)) h1.symm
    change (pullbackComp g' i).hom.app (W_P.obj Ω) ≫
        ((pullbackComp g' i).inv.app (W_P.obj Ω) ≫
          (pullback g').map ((pullbackExteriorPowerComparison i n).app Ω) ≫
          (pullbackExteriorPowerComparison g' n).app ((pullback i).obj Ω)) ≫
        W_C'.map ((pullbackComp g' i).hom.app Ω) =
      (pullbackComp g' i).hom.app (W_P.obj Ω) ≫
        ((pullbackExteriorPowerComparison (g' ≫ i) n).app Ω ≫
          W_C'.map ((pullbackComp g' i).inv.app Ω)) ≫
        W_C'.map ((pullbackComp g' i).hom.app Ω) at ha
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc] at ha
    rw [← W_C'.map_comp, Iso.inv_hom_id_app, W_C'.map_id] at ha
    exact ha.trans (congrArg (_ ≫ ·) (Category.comp_id _))
  have hsq1 : (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app Ω =
      (pullbackComp g' i).hom.app Ω ≫ (pullbackCongr w).hom.app Ω ≫
        (pullbackComp i' h).inv.app Ω := by
    rfl
  have hsq2 : (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app (W_P.obj Ω) =
      (pullbackComp g' i).hom.app (W_P.obj Ω) ≫ (pullbackCongr w).hom.app (W_P.obj Ω) ≫
        (pullbackComp i' h).inv.app (W_P.obj Ω) := by
    rfl
  change (pullback g').map ((pullbackExteriorPowerComparison i n).app Ω) ≫
      (pullbackExteriorPowerComparison g' n).app ((pullback i).obj Ω) ≫
      W_C'.map ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app Ω) = _
  rw [hsq1, hsq2, W_C'.map_comp, W_C'.map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((pullbackExteriorPowerComparison g' n).app ((pullback i).obj Ω))
    (W_C'.map ((pullbackComp g' i).hom.app Ω))]
  rw [← Category.assoc ((pullback g').map ((pullbackExteriorPowerComparison i n).app Ω))]
  rw [h1']
  simp only [Category.assoc]
  rw [← Category.assoc ((pullbackExteriorPowerComparison (g' ≫ i) n).app Ω)
    (W_C'.map ((pullbackCongr w).hom.app Ω))]
  rw [h2]
  simp only [Category.assoc]
  rw [h3]

/-- The induced base-change comparison on the top exterior power of pulled-back relative
differentials commutes with the projective-space differential twist isomorphisms. -/
theorem detDiff_baseChange_eΩ
    {R M R' M' : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [CommRing R'] [AddCommGroup M'] [Module R' M'] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    (b' : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R' M')
    (φ : R →+* R')
    (ψ : homogeneousSubmodule R M →+*ᵍ homogeneousSubmodule R' M')
    (hψ : HomogeneousIdeal.irrelevant (homogeneousSubmodule R' M') ≤
      HomogeneousIdeal.map ψ (HomogeneousIdeal.irrelevant (homogeneousSubmodule R M)))
    (hψb : ∀ j, ψ (SymmetricAlgebra.ι R M (b j)) = SymmetricAlgebra.ι R' M' (b' j))
    (sqP : IsPullback (Proj.map ψ hψ) (projToSpec R' M') (projToSpec R M)
      (Spec.map (CommRingCat.ofHom φ)))
    (hθ : ∀ m : ℤ, IsIso (Proj.pullbackTwistingSheafMap ψ hψ m))
    {C C' : Scheme.{u}} (i : C ⟶ Proj (homogeneousSubmodule R M))
    (i' : C' ⟶ Proj (homogeneousSubmodule R' M')) (g' : C' ⟶ C)
    (w : g' ≫ i = i' ≫ Proj.map ψ hψ) :
    let n := c + 1
    let P := Proj (homogeneousSubmodule R M)
    let P' := Proj (homogeneousSubmodule R' M')
    let h := Proj.map ψ hψ
    let Ω : P.Modules := (schemeDifferentialPair (projToSpec R M)).1
    let Ω' : P'.Modules := (schemeDifferentialPair (projToSpec R' M')).1
    let T := Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))
    let T' := Proj.twistingSheaf (homogeneousSubmodule R' M') (-(n + 1 : ℤ))
    let eΩ : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T :=
      (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose
    let eΩ' : (SheafOfModules.exteriorPower P'.sheaf n).obj Ω' ≅ T' :=
      (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose
    let θT : (pullback h).obj T ≅ T' :=
      @asIso _ _ _ _ (Proj.pullbackTwistingSheafMap ψ hψ (-(n + 1 : ℤ))) (hθ _)
    let e₀hom : (pullback g').obj ((pullback i).obj Ω) ⟶ (pullback i').obj Ω' :=
      (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app Ω ≫
        (pullback i').map (omegaBaseChangeIso φ ψ hψ sqP).hom
    let detE₀ : (pullback g').obj ((SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω)) ⟶
        (SheafOfModules.exteriorPower C'.sheaf n).obj ((pullback i').obj Ω') :=
      (pullbackExteriorPowerComparison g' n).app ((pullback i).obj Ω) ≫
        (SheafOfModules.exteriorPower C'.sheaf n).map e₀hom
    let c0 := (@asIso _ _ _ _ ((pullbackExteriorPowerComparison i n).app Ω) inferInstance).symm ≪≫
      (pullback i).mapIso eΩ
    let c0' := (@asIso _ _ _ _ ((pullbackExteriorPowerComparison i' n).app Ω') inferInstance).symm ≪≫
      (pullback i').mapIso eΩ'
    detE₀ ≫ c0'.hom =
      (pullback g').map c0.hom ≫
        (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app T ≫
        (pullback i').map θT.hom := by
  intro n P P' h Ω Ω' T T' eΩ eΩ' θT e₀hom detE₀ c0 c0'
  let W_C' : C'.Modules ⥤ C'.Modules := SheafOfModules.exteriorPower C'.sheaf n
  let χi : (pullback i).obj ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≅
      (SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω) :=
    @asIso _ _ _ _ ((pullbackExteriorPowerComparison i n).app Ω) inferInstance
  haveI : IsIso ((pullback g').map χi.hom) := ((pullback g').mapIso χi).isIso_hom
  rw [← cancel_epi ((pullback g').map χi.hom)]
  have hleft : (pullback g').map χi.hom ≫ (pullback g').map c0.hom =
      (pullback g').map ((pullback i).map eΩ.hom) :=
    ((pullback g').map_comp χi.hom c0.hom).symm.trans
      (congrArg (pullback g').map (Iso.hom_inv_id_assoc χi ((pullback i).map eΩ.hom)))
  rw [← Category.assoc ((pullback g').map χi.hom) ((pullback g').map c0.hom), hleft]
  have hsq := pullbackExteriorPowerComparison_square w n Ω
  have hnat_ext : (pullback i').map ((SheafOfModules.exteriorPower P'.sheaf n).map
      (omegaBaseChangeIso φ ψ hψ sqP).hom) ≫ (pullbackExteriorPowerComparison i' n).app Ω' =
      (pullbackExteriorPowerComparison i' n).app ((pullback h).obj Ω) ≫
        W_C'.map ((pullback i').map (omegaBaseChangeIso φ ψ hψ sqP).hom) :=
    (pullbackExteriorPowerComparison i' n).naturality (omegaBaseChangeIso φ ψ hψ sqP).hom
  have htwist : ((pullbackExteriorPowerComparison h n).app Ω ≫
        (SheafOfModules.exteriorPower P'.sheaf n).map (omegaBaseChangeIso φ ψ hψ sqP).hom) ≫
      eΩ'.hom = (pullback h).map eΩ.hom ≫ θT.hom := by
    have ht := congrArg Iso.hom
      (projectiveSpaceDifferentialTwist_baseChange n b b' φ ψ hψ hψb sqP hθ).symm
    change (pullbackExteriorPowerComparison h n).app Ω ≫
        (SheafOfModules.exteriorPower P'.sheaf n).map (omegaBaseChangeIso φ ψ hψ sqP).hom ≫
        eΩ'.hom = (pullback h).map eΩ.hom ≫ θT.hom at ht
    exact (Category.assoc _ _ _).trans ht
  have hnat_sq : (pullback g').map ((pullback i).map eΩ.hom) ≫
      (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app T =
      (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app
        ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≫
        (pullback i').map ((pullback h).map eΩ.hom) :=
    (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.naturality eΩ.hom
  have hcancel : (pullbackExteriorPowerComparison i' n).app Ω' ≫ c0'.hom =
      (pullback i').map eΩ'.hom :=
    Iso.hom_inv_id_assoc
      (@asIso _ _ _ _ ((pullbackExteriorPowerComparison i' n).app Ω') inferInstance)
      ((pullback i').map eΩ'.hom)
  calc
    (pullback g').map χi.hom ≫ detE₀ ≫ c0'.hom
      = ((pullback g').map ((pullbackExteriorPowerComparison i n).app Ω) ≫
          (pullbackExteriorPowerComparison g' n).app ((pullback i).obj Ω) ≫
          W_C'.map ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app Ω)) ≫
          W_C'.map ((pullback i').map (omegaBaseChangeIso φ ψ hψ sqP).hom) ≫
          c0'.hom := by
          change (pullback g').map ((pullbackExteriorPowerComparison i n).app Ω) ≫
            ((pullbackExteriorPowerComparison g' n).app ((pullback i).obj Ω) ≫
              W_C'.map ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app Ω ≫
                (pullback i').map (omegaBaseChangeIso φ ψ hψ sqP).hom)) ≫ c0'.hom = _
          rw [W_C'.map_comp]
          simp only [Category.assoc]
    _ = ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app
            ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≫
          (pullback i').map ((pullbackExteriorPowerComparison h n).app Ω) ≫
          (pullbackExteriorPowerComparison i' n).app ((pullback h).obj Ω)) ≫
          W_C'.map ((pullback i').map (omegaBaseChangeIso φ ψ hψ sqP).hom) ≫
          c0'.hom := by
          rw [hsq]
    _ = (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app
          ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≫
        (pullback i').map ((pullbackExteriorPowerComparison h n).app Ω) ≫
        ((pullback i').map ((SheafOfModules.exteriorPower P'.sheaf n).map
            (omegaBaseChangeIso φ ψ hψ sqP).hom) ≫
          (pullbackExteriorPowerComparison i' n).app Ω') ≫
        c0'.hom := by
          simp only [Category.assoc]
          rw [← reassoc_of% hnat_ext]
    _ = (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app
          ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≫
        (pullback i').map (((pullbackExteriorPowerComparison h n).app Ω ≫
          (SheafOfModules.exteriorPower P'.sheaf n).map (omegaBaseChangeIso φ ψ hψ sqP).hom) ≫
          eΩ'.hom) := by
          let f1 : (pullback h).obj ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ⟶
              (SheafOfModules.exteriorPower P'.sheaf n).obj ((pullback h).obj Ω) :=
            (pullbackExteriorPowerComparison h n).app Ω
          let f2 : (SheafOfModules.exteriorPower P'.sheaf n).obj ((pullback h).obj Ω) ⟶
              (SheafOfModules.exteriorPower P'.sheaf n).obj Ω' :=
            (SheafOfModules.exteriorPower P'.sheaf n).map (omegaBaseChangeIso φ ψ hψ sqP).hom
          let f3 : (SheafOfModules.exteriorPower P'.sheaf n).obj Ω' ⟶ T' := eΩ'.hom
          have hstep : (pullback i').map f1 ≫
              ((pullback i').map f2 ≫ (pullbackExteriorPowerComparison i' n).app Ω') ≫
              c0'.hom = (pullback i').map ((f1 ≫ f2) ≫ f3) := by
            rw [Category.assoc, hcancel]
            exact ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ (pullback i').map f3) ((pullback i').map_comp f1 f2).symm)).trans
              ((pullback i').map_comp (f1 ≫ f2) f3).symm
          exact congrArg (_ ≫ ·) hstep
    _ = (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app
          ((SheafOfModules.exteriorPower P.sheaf n).obj Ω) ≫
        (pullback i').map ((pullback h).map eΩ.hom) ≫
        (pullback i').map θT.hom := by
          rw [htwist, (pullback i').map_comp]
    _ = (pullback g').map ((pullback i).map eΩ.hom) ≫
        (Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app T ≫
        (pullback i').map θT.hom := by
          rw [← Category.assoc ((Stacks.AlgebraicGeometry.modulesPullbackSquareIso w).hom.app _)
            ((pullback i').map ((pullback h).map eΩ.hom))]
          rw [← hnat_sq, Category.assoc]

end HodgeAtoms
