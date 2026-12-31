module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_mu
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the lax monoidal tensor comparison moduleDirectImageLaxMonoidalMu φ satisfies the associativity coherence pentagon on sheaves of S-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_associativity"]
theorem moduleDirectImageLaxMonoidalAssociativity
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    (L M N : SheafOfModules.{w} (ringCatSheaf S)) :
    (moduleDirectImageLaxMonoidalMu φ L M ▷ (moduleDirectImage φ).obj N) ≫
      moduleDirectImageLaxMonoidalMu φ (L ⊗ M) N ≫
      (moduleDirectImage φ).map (α_ L M N).hom =
    (α_ ((moduleDirectImage φ).obj L) ((moduleDirectImage φ).obj M) ((moduleDirectImage φ).obj N)).hom ≫
      ((moduleDirectImage φ).obj L ◁ moduleDirectImageLaxMonoidalMu φ M N) ≫
      moduleDirectImageLaxMonoidalMu φ L (M ⊗ N) := by
  let muPresheaf : ∀ (A B : SheafOfModules.{w} (ringCatSheaf S)),
      ((moduleDirectImage φ).obj A).val ⊗ ((moduleDirectImage φ).obj B).val ⟶
        ((moduleDirectImage φ).obj (A ⊗ B)).val := fun A B =>
    { app V := moduleDirectImageLaxMonoidalMuPresheafApp φ A B V
      naturality {_ _} g := moduleDirectImageLaxMonoidalMuPresheafNaturality φ A B g }
  have sheafAdjEqR :
      TauCeti.SheafOfModules.sheafificationForgetAdjunction R =
        PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj) := by
    apply Adjunction.ext_counit
    ext P
    rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app,
      TauCeti.SheafOfModules.sheafificationIso_hom]
  have sheafAdjEqS :
      TauCeti.SheafOfModules.sheafificationForgetAdjunction S =
        PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj) := by
    apply Adjunction.ext_counit
    ext P
    rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_counit_app,
      TauCeti.SheafOfModules.sheafificationIso_hom]
  have muForget : ∀ (A B : SheafOfModules.{w} (ringCatSheaf S)),
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
          ((moduleDirectImage φ).obj A) ((moduleDirectImage φ).obj B) ≫
        (SheafOfModules.forget (ringCatSheaf R)).map (moduleDirectImageLaxMonoidalMu φ A B) =
      muPresheaf A B := fun A B => by
    have hμ :
        (((moduleDirectImage φ).obj A).tensorUnderlyingIso ((moduleDirectImage φ).obj B)).inv ≫
          moduleDirectImageLaxMonoidalMu φ A B =
        ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv
          (((moduleDirectImage φ).obj A).val ⊗ ((moduleDirectImage φ).obj B).val)
          ((moduleDirectImage φ).obj (A ⊗ B))).symm
          (muPresheaf A B) := by
      rw [sheafAdjEqR, moduleDirectImageLaxMonoidalMu, Iso.inv_hom_id_assoc]
      congr 1
    refine (TauCeti.SheafOfModules.forget_μ_comp_map
      (moduleDirectImageLaxMonoidalMu φ A B)).trans ?_
    refine (congrArg
      ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv
        (((moduleDirectImage φ).obj A).val ⊗ ((moduleDirectImage φ).obj B).val)
        ((moduleDirectImage φ).obj (A ⊗ B))) hμ).trans ?_
    exact ((TauCeti.SheafOfModules.sheafificationForgetAdjunction R).homEquiv
      (((moduleDirectImage φ).obj A).val ⊗ ((moduleDirectImage φ).obj B).val)
      ((moduleDirectImage φ).obj (A ⊗ B))).apply_symm_apply _
  have tensorHomExt3 :
      ∀ {A B C P : SheafOfModules.{w} (ringCatSheaf R)} {f g : (A ⊗ B) ⊗ C ⟶ P},
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) A B ▷
            (SheafOfModules.forget (ringCatSheaf R)).obj C) ≫
          Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) (A ⊗ B) C ≫
            (SheafOfModules.forget (ringCatSheaf R)).map f =
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) A B ▷
            (SheafOfModules.forget (ringCatSheaf R)).obj C) ≫
          Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) (A ⊗ B) C ≫
            (SheafOfModules.forget (ringCatSheaf R)).map g) → f = g := by
    intro A B C P f g h
    apply TauCeti.SheafOfModules.tensor_hom_ext
    rw [TauCeti.SheafOfModules.forget_μ_comp_map, TauCeti.SheafOfModules.forget_μ_comp_map] at h ⊢
    set f' := ((A ⊗ B).tensorUnderlyingIso C).inv ≫ f
    set g' := ((A ⊗ B).tensorUnderlyingIso C).inv ≫ g
    rw [sheafAdjEqR] at h ⊢
    let Sf := PresheafOfModules.sheafification (𝟙 (ringCatSheaf R).obj)
    let mathAdj := PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)
    have hIso : IsIso (Sf.map
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) A B ▷
          (SheafOfModules.forget (ringCatSheaf R)).obj C)) := by
      rw [TauCeti.SheafOfModules.forget_μ, sheafAdjEqR]
      simp only [comp_whiskerRight, Functor.map_comp]
      infer_instance
    have hmap := congrArg Sf.map h
    simp only [Functor.map_comp] at hmap
    have hEq : Sf.map (mathAdj.homEquiv _ _ f') = Sf.map (mathAdj.homEquiv _ _ g') :=
      (cancel_epi (Sf.map
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) A B ▷
          (SheafOfModules.forget (ringCatSheaf R)).obj C))).1 hmap
    have hf : Sf.map (mathAdj.homEquiv _ _ f') ≫ mathAdj.counit.app P = f' :=
      (mathAdj.homEquiv _ _).left_inv f'
    have hg : Sf.map (mathAdj.homEquiv _ _ g') ≫ mathAdj.counit.app P = g' :=
      (mathAdj.homEquiv _ _).left_inv g'
    have hfg' : f' = g' := by
      rw [← hf, ← hg, hEq]
    exact congrArg (mathAdj.homEquiv _ _) hfg'
  apply tensorHomExt3
  have hL :
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) ((moduleDirectImage φ).obj L)
          ((moduleDirectImage φ).obj M) ▷
        (SheafOfModules.forget (ringCatSheaf R)).obj ((moduleDirectImage φ).obj N)) ≫
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
        ((moduleDirectImage φ).obj L ⊗ (moduleDirectImage φ).obj M)
        ((moduleDirectImage φ).obj N) ≫
      (SheafOfModules.forget (ringCatSheaf R)).map
        ((moduleDirectImageLaxMonoidalMu φ L M ▷ (moduleDirectImage φ).obj N) ≫
          moduleDirectImageLaxMonoidalMu φ (L ⊗ M) N ≫
          (moduleDirectImage φ).map (α_ L M N).hom) =
      (muPresheaf L M ▷ ((moduleDirectImage φ).obj N).val) ≫
        muPresheaf (L ⊗ M) N ≫
        ((moduleDirectImage φ).map (α_ L M N).hom).val := by
    have hμ₂_assoc {E : PresheafOfModules (ringCatSheaf R).obj}
        (g : ((moduleDirectImage φ).obj ((L ⊗ M) ⊗ N)).val ⟶ E) :
        Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
            ((moduleDirectImage φ).obj (L ⊗ M)) ((moduleDirectImage φ).obj N) ≫
          (SheafOfModules.forget (ringCatSheaf R)).map
            (moduleDirectImageLaxMonoidalMu φ (L ⊗ M) N) ≫ g =
        muPresheaf (L ⊗ M) N ≫ g := by
      rw [← Category.assoc, muForget]
    simp only [Functor.map_comp]
    rw [← Functor.LaxMonoidal.μ_natural_left_assoc]
    rw [hμ₂_assoc]
    rw [← MonoidalCategory.comp_whiskerRight_assoc]
    rw [muForget]
    rfl
  have hR :
      (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) ((moduleDirectImage φ).obj L)
          ((moduleDirectImage φ).obj M) ▷
        (SheafOfModules.forget (ringCatSheaf R)).obj ((moduleDirectImage φ).obj N)) ≫
      Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R))
        ((moduleDirectImage φ).obj L ⊗ (moduleDirectImage φ).obj M)
        ((moduleDirectImage φ).obj N) ≫
      (SheafOfModules.forget (ringCatSheaf R)).map
        ((α_ ((moduleDirectImage φ).obj L) ((moduleDirectImage φ).obj M)
            ((moduleDirectImage φ).obj N)).hom ≫
          ((moduleDirectImage φ).obj L ◁ moduleDirectImageLaxMonoidalMu φ M N) ≫
          moduleDirectImageLaxMonoidalMu φ L (M ⊗ N)) =
      (α_ ((moduleDirectImage φ).obj L).val ((moduleDirectImage φ).obj M).val
          ((moduleDirectImage φ).obj N).val).hom ≫
        (((moduleDirectImage φ).obj L).val ◁ muPresheaf M N) ≫
        muPresheaf L (M ⊗ N) := by
    simp only [Functor.map_comp]
    rw [Functor.LaxMonoidal.associativity_assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [muForget, muForget]
    rfl
  rw [hL, hR]
  -- Reduce to pointwise equality on pure tensors `(m₁ ⊗ₜ m₂) ⊗ₜ m₃`
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro m₁ m₂ m₃
  -- Evaluate both sides on `(m₁ ⊗ₜ m₂) ⊗ₜ m₃` in terms of `moduleDirectImageLaxMonoidalMuBilinearFun`
  have hmu_eval : ∀ (A B : SheafOfModules.{w} (ringCatSheaf S))
      (a : ((moduleDirectImage φ).obj A).val.obj V)
      (b : ((moduleDirectImage φ).obj B).val.obj V),
      (moduleDirectImageLaxMonoidalMuPresheafApp φ A B V) (a ⊗ₜ[R.obj.obj V] b) =
        moduleDirectImageLaxMonoidalMuBilinearFun φ A B V a b := by
    intro A B a b
    change (TensorProduct.lift (moduleDirectImageLaxMonoidalMuBilinear φ A B V))
      (a ⊗ₜ[R.obj.obj V] b) = _
    erw [TensorProduct.lift.tmul]
    rfl
  simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply]
  change (((moduleDirectImage φ).map (α_ L M N).hom).val.app V)
      ((moduleDirectImageLaxMonoidalMuPresheafApp φ (L ⊗ M) N V)
        (((moduleDirectImageLaxMonoidalMuPresheafApp φ L M V) (m₁ ⊗ₜ[R.obj.obj V] m₂))
          ⊗ₜ[R.obj.obj V] m₃)) =
    (moduleDirectImageLaxMonoidalMuPresheafApp φ L (M ⊗ N) V)
      (m₁ ⊗ₜ[R.obj.obj V]
        ((moduleDirectImageLaxMonoidalMuPresheafApp φ M N V) (m₂ ⊗ₜ[R.obj.obj V] m₃)))
  rw [hmu_eval, hmu_eval, hmu_eval, hmu_eval]
  -- Now work in the Cartesian monoidal categories of sheaves of types
  let _ : MonoidalCategory (Sheaf K (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : MonoidalCategory (Sheaf J (Type w)) := SemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  let _ : PreservesFiniteProducts φ.geometric.R := inferInstance
  let _ : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  let U := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  -- First, `moduleTensorBilinearSheafMap S` satisfies the associativity pentagon in `Sheaf K (Type w)`
  have hb_eval : ∀ (A B : SheafOfModules.{w} (ringCatSheaf S)) (W : Dᵒᵖ)
      (a : A.val.obj W) (b : B.val.obj W),
      ((moduleTensorBilinearSheafMap S A B).hom.app W) (a, b) =
        (Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf S)) A B).app W
          (a ⊗ₜ[S.obj.obj W] b) := by
    intro A B W a b
    rw [TauCeti.SheafOfModules.forget_μ, sheafAdjEqS]
    rfl
  have hb_assoc :
      (moduleTensorBilinearSheafMap S L M ▷ U.obj N) ≫
        moduleTensorBilinearSheafMap S (L ⊗ M) N ≫
        U.map (α_ L M N).hom =
      (α_ (U.obj L) (U.obj M) (U.obj N)).hom ≫
        (U.obj L ◁ moduleTensorBilinearSheafMap S M N) ≫
        moduleTensorBilinearSheafMap S L (M ⊗ N) := by
    apply Sheaf.hom_ext
    ext W x
    rcases x with ⟨⟨l, m⟩, n⟩
    have hforAssoc := Functor.LaxMonoidal.associativity
      (SheafOfModules.forget (ringCatSheaf S)) L M N
    have hpt := congrArg (fun f => (f.app W) ((l ⊗ₜ[S.obj.obj W] m) ⊗ₜ[S.obj.obj W] n)) hforAssoc
    simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at hpt
    change (U.map (α_ L M N).hom).hom.app W
      ((moduleTensorBilinearSheafMap S (L ⊗ M) N).hom.app W
        ((moduleTensorBilinearSheafMap S L M).hom.app W (l, m), n)) =
      (moduleTensorBilinearSheafMap S L (M ⊗ N)).hom.app W
        (l, (moduleTensorBilinearSheafMap S M N).hom.app W (m, n))
    rw [hb_eval, hb_eval, hb_eval, hb_eval]
    exact hpt
  -- Push `hb_assoc` forward along the Cartesian monoidal functor `φ.geometric.R`
  let μR (A B : SheafOfModules.{w} (ringCatSheaf S)) :
      φ.geometric.R.obj (U.obj A) ⊗ φ.geometric.R.obj (U.obj B) ⟶
        φ.geometric.R.obj (U.obj (A ⊗ B)) :=
    Functor.LaxMonoidal.μ φ.geometric.R (U.obj A) (U.obj B) ≫
      φ.geometric.R.map (moduleTensorBilinearSheafMap S A B)
  have hR_assoc :
      (μR L M ▷ φ.geometric.R.obj (U.obj N)) ≫
        μR (L ⊗ M) N ≫
        φ.geometric.R.map (U.map (α_ L M N).hom) =
      (α_ (φ.geometric.R.obj (U.obj L)) (φ.geometric.R.obj (U.obj M))
          (φ.geometric.R.obj (U.obj N))).hom ≫
        (φ.geometric.R.obj (U.obj L) ◁ μR M N) ≫
        μR L (M ⊗ N) := by
    dsimp only [μR]
    calc
      ((Functor.LaxMonoidal.μ φ.geometric.R (U.obj L) (U.obj M) ≫
          φ.geometric.R.map (moduleTensorBilinearSheafMap S L M)) ▷
          φ.geometric.R.obj (U.obj N)) ≫
        (Functor.LaxMonoidal.μ φ.geometric.R (U.obj (L ⊗ M)) (U.obj N) ≫
          φ.geometric.R.map (moduleTensorBilinearSheafMap S (L ⊗ M) N)) ≫
        φ.geometric.R.map (U.map (α_ L M N).hom)
      _ = (Functor.LaxMonoidal.μ φ.geometric.R (U.obj L) (U.obj M) ▷
            φ.geometric.R.obj (U.obj N)) ≫
          Functor.LaxMonoidal.μ φ.geometric.R (U.obj L ⊗ U.obj M) (U.obj N) ≫
          φ.geometric.R.map
            ((moduleTensorBilinearSheafMap S L M ▷ U.obj N) ≫
              moduleTensorBilinearSheafMap S (L ⊗ M) N ≫
              U.map (α_ L M N).hom) := by
        simp only [comp_whiskerRight, Category.assoc, Functor.map_comp]
        rw [Functor.LaxMonoidal.μ_natural_left_assoc φ.geometric.R
          (moduleTensorBilinearSheafMap S L M) (U.obj N)]
      _ = (Functor.LaxMonoidal.μ φ.geometric.R (U.obj L) (U.obj M) ▷
            φ.geometric.R.obj (U.obj N)) ≫
          Functor.LaxMonoidal.μ φ.geometric.R (U.obj L ⊗ U.obj M) (U.obj N) ≫
          φ.geometric.R.map
            ((α_ (U.obj L) (U.obj M) (U.obj N)).hom ≫
              (U.obj L ◁ moduleTensorBilinearSheafMap S M N) ≫
              moduleTensorBilinearSheafMap S L (M ⊗ N)) := by
        rw [hb_assoc]
      _ = (α_ (φ.geometric.R.obj (U.obj L)) (φ.geometric.R.obj (U.obj M))
            (φ.geometric.R.obj (U.obj N))).hom ≫
          (φ.geometric.R.obj (U.obj L) ◁
            (Functor.LaxMonoidal.μ φ.geometric.R (U.obj M) (U.obj N) ≫
              φ.geometric.R.map (moduleTensorBilinearSheafMap S M N))) ≫
          Functor.LaxMonoidal.μ φ.geometric.R (U.obj L) (U.obj (M ⊗ N)) ≫
          φ.geometric.R.map (moduleTensorBilinearSheafMap S L (M ⊗ N)) := by
        simp only [Functor.map_comp, whiskerLeft_comp, Category.assoc]
        rw [Functor.LaxMonoidal.associativity_assoc φ.geometric.R (U.obj L) (U.obj M) (U.obj N)]
        rw [← Functor.LaxMonoidal.μ_natural_right_assoc φ.geometric.R
          (U.obj L) (moduleTensorBilinearSheafMap S M N)]
  -- Evaluate `hR_assoc` at `V` on `((m₁, m₂), m₃)`
  have hpt := congrArg (fun f => (f.hom.app V) ((m₁, m₂), m₃)) hR_assoc
  exact hpt

end CategoryTheory.Sheaf
