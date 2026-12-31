module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the lax monoidal unit and tensor comparisons of moduleDirectImage φ satisfy right unitality on sheaves of S-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_right_unitality"]
theorem moduleDirectImageLaxMonoidalRightUnitality
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf S)) :
    (ρ_ ((moduleDirectImage φ).obj M)).hom =
      ((moduleDirectImage φ).obj M ◁ moduleDirectImageLaxMonoidalEpsilon φ) ≫
        moduleDirectImageLaxMonoidalMu φ M (𝟙_ (SheafOfModules.{w} (ringCatSheaf S))) ≫
        (moduleDirectImage φ).map (ρ_ M).hom := by
  -- Morphisms out of a tensor product of sheaves of modules are determined by their
  -- restriction to the sectionwise tensor product of the underlying presheaves.
  apply TauCeti.SheafOfModules.tensor_hom_ext (R := R)
  -- The inclusion of sheaves into presheaves is lax monoidal with unit the identity, so the
  -- left-hand side is the right unitor of the underlying presheaf of modules.
  have hL := Functor.LaxMonoidal.right_unitality
    (SheafOfModules.forget (ringCatSheaf R)) ((moduleDirectImage φ).obj M)
  simp only [TauCeti.SheafOfModules.forget_ε] at hL
  have hId :
      ((SheafOfModules.forget (ringCatSheaf R)).obj ((moduleDirectImage φ).obj M) ◁
        𝟙 (𝟙_ (PresheafOfModules (ringCatSheaf R).obj))) = 𝟙 _ :=
    MonoidalCategory.whiskerLeft_id _ _
  set_option backward.isDefEq.respectTransparency false in
  rw [hId, Category.id_comp] at hL
  set_option backward.isDefEq.respectTransparency false in
  rw [← hL, Functor.map_comp, Functor.map_comp]
  -- Naturality of `forget.μ` in the right factor. `≫` is right-associative, so use the
  -- associated form.
  set_option backward.isDefEq.respectTransparency false in
  rw [← Functor.LaxMonoidal.μ_natural_right_assoc
      (F := SheafOfModules.forget (ringCatSheaf R))
      (X' := (moduleDirectImage φ).obj M)
      (f := moduleDirectImageLaxMonoidalEpsilon φ)]
  -- The tensor comparison, read on underlying presheaves, is the sectionwise presheaf map.
  let ψ :
      ((moduleDirectImage φ).obj M).val ⊗
        ((moduleDirectImage φ).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).val ⟶
      ((moduleDirectImage φ).obj (M ⊗ 𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))).val :=
    { app V := moduleDirectImageLaxMonoidalMuPresheafApp φ M (𝟙_ _) V
      naturality {_ _} g := moduleDirectImageLaxMonoidalMuPresheafNaturality φ M (𝟙_ _) g }
  set_option backward.isDefEq.respectTransparency false in
  have hμval :
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
          ((moduleDirectImage φ).obj M)
          ((moduleDirectImage φ).obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map
          (moduleDirectImageLaxMonoidalMu φ M (𝟙_ (SheafOfModules.{w} (ringCatSheaf S)))) = ψ := by
    rw [TauCeti.SheafOfModules.forget_μ_comp_map, moduleDirectImageLaxMonoidalMu,
      Iso.inv_hom_id_assoc]
    -- Both adjunctions have counit `sheafificationIso.hom`, so their transposes agree.
    rw [Adjunction.homEquiv_counit, ← TauCeti.SheafOfModules.sheafificationIso_hom,
      ← TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app,
      ← Adjunction.homEquiv_counit
        (TauCeti.SheafOfModules.sheafificationForgetAdjunction R),
      Equiv.apply_symm_apply]
  set_option backward.isDefEq.respectTransparency false in
  conv_rhs =>
    rhs
    rw [← Category.assoc, hμval]
  -- The remaining identity is sectionwise: both sides are morphisms of presheaves of modules.
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m r₀
  let r : R.obj.obj V := r₀
  let B := ((moduleDirectImage φ).obj M).val
  let ε : (𝟙_ (PresheafOfModules (ringCatSheaf R).obj)) ⟶ _ :=
    (moduleDirectImageLaxMonoidalEpsilon φ).val
  let p := ((moduleDirectImage φ).map (ρ_ M).hom).val
  set_option backward.isDefEq.respectTransparency false in
  have hLeft :
      (ρ_ B).hom.app' V (m ⊗ₜ[R.obj.obj V] r) = r • m :=
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply (R := R.obj.obj V) (M := B.obj V) m r
  set_option backward.isDefEq.respectTransparency false in
  have hWhisker :
      (B ◁ ε).app' V (m ⊗ₜ[R.obj.obj V] r) = m ⊗ₜ[R.obj.obj V] ε.app V r :=
    ModuleCat.MonoidalCategory.whiskerLeft_apply (R := R.obj.obj V) (B.obj V) (ε.app' V) m r
  set_option backward.isDefEq.respectTransparency false in
  have hPure :
      ψ.app V (m ⊗ₜ[R.obj.obj V] ε.app V r) =
        moduleDirectImageLaxMonoidalMuBilinearFun φ M (𝟙_ _) V m (ε.app V r) :=
    TensorProduct.lift.tmul (f' := moduleDirectImageLaxMonoidalMuBilinear φ M (𝟙_ _) V)
      m (ε.app V r)
  set_option backward.isDefEq.respectTransparency false in
  have hAction :
      r • m =
        p.app V (moduleDirectImageLaxMonoidalMuBilinearFun φ M (𝟙_ _) V m (ε.app V r)) := by
    let : BraidedCategory (Sheaf J (Type w)) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : BraidedCategory (Sheaf K (Type w)) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let F := φ.geometric.R
    let : PreservesLimitsOfSize.{0, 0} F := φ.geometric.adj.rightAdjoint_preservesLimits
    let : PreservesFiniteProducts F := inferInstance
    let : F.Braided := Functor.Braided.ofChosenFiniteProducts F
    let U : SheafOfModules.{w} (ringCatSheaf S) := 𝟙_ _
    let underlying := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})
    let X := underlying.obj M
    let A := (sheafCompose K (forget CommRingCat.{w})).obj S
    have hUnitor := Functor.LaxMonoidal.right_unitality
      (SheafOfModules.forget (ringCatSheaf S)) M
    simp only [TauCeti.SheafOfModules.forget_ε, MonoidalCategory.whiskerLeft_id,
      Category.id_comp] at hUnitor
    have hAdj :
        TauCeti.SheafOfModules.sheafificationForgetAdjunction S =
          PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj) := by
      apply Adjunction.ext_counit
      ext P
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app,
        TauCeti.SheafOfModules.sheafificationIso_hom]
    rw [TauCeti.SheafOfModules.forget_μ_comp_map, hAdj, Adjunction.homEquiv_unit] at hUnitor
    -- The sheaf tensor map followed by the right unitor is the scalar action with
    -- the module section in the first factor.
    have hUnderlying :
        moduleTensorBilinearSheafMap S M U ≫ underlying.map (ρ_ M).hom =
          (β_ X A).hom ≫ moduleSheafScalarAction S M := by
      apply InducedCategory.hom_ext
      ext W x
      let s : S.obj.obj W := x.2
      let y : M.val.obj W := x.1
      have hApp := congrArg
        (fun g : M.val ⊗ U.val ⟶ M.val => g.app' W (x.1 ⊗ₜ[S.obj.obj W] x.2))
        hUnitor.symm
      have hScalar : (ρ_ M.val).hom.app' W (y ⊗ₜ[S.obj.obj W] s) = s • y :=
        ModuleCat.MonoidalCategory.rightUnitor_hom_apply (R := S.obj.obj W) (M := M.val.obj W) y s
      exact hApp.trans hScalar
    have hPush :
        Functor.LaxMonoidal.μ F X A ≫ F.map (moduleTensorBilinearSheafMap S M U) ≫
          F.map (underlying.map (ρ_ M).hom) =
        (β_ (F.obj X) (F.obj A)).hom ≫ Functor.LaxMonoidal.μ F A X ≫
          F.map (moduleSheafScalarAction S M) := by
      rw [← F.map_comp, hUnderlying, F.map_comp, ← Functor.LaxBraided.braided_assoc]
    have hεapp : ε.app V r = ((moduleDirectImageRingMap φ).hom.app V).hom r := rfl
    have hεappX : ε.app V r =
        (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
          (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
            φ.structureMap)).hom.app V).hom r :=
      hεapp.trans
        (congrArg (fun f => RingCat.Hom.hom (f.hom.app V) r)
          (moduleDirectImageRingMap_def φ))
    rw [hεappX]
    exact (ConcreteCategory.congr_hom (CC := fun X => X)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hPush) V)
      (m, (((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map
        (((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S)
          φ.structureMap)).hom.app V).hom r)).symm
  set_option backward.isDefEq.respectTransparency false in
  change (ρ_ B).hom.app' V (m ⊗ₜ[R.obj.obj V] r) =
    p.app V (ψ.app V ((B ◁ ε).app' V (m ⊗ₜ[R.obj.obj V] r)))
  exact hLeft.trans (hAction.trans
    (congrArg (fun x => p.app V x) ((congrArg (fun x => ψ.app V x) hWhisker).trans hPure)).symm)

end CategoryTheory.Sheaf
