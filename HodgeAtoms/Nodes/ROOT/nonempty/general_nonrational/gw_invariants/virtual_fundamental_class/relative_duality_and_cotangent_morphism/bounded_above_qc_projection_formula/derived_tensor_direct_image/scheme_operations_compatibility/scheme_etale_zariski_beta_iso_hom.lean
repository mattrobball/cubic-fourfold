module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_open_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

/-- The section formula defines a natural transformation between the two direct images. -/
@[blueprint "scheme_etale_zariski_beta_iso_hom"]
theorem schemeEtaleZariskiBetaIsoHom {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    let fZ := zariskiLiftedRingedToposMorphism.{u,u + 1} f
    let fE := inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX
    let εX := etaleZariskiRingedToposMorphism X
    let εS := etaleZariskiRingedToposMorphism S
    let c := Classical.choose (schemeEtaleZariskiOpenPullback f)
    let e : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
    let chartX := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let Gₓ := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
      chartX.v chartX.isEtale
    let O := Opens.map f.base ⋙ Gₓ
    let K := etaleTopology (schemeStack X).toSchPseudofunctor
    ∃ b : (RingedToposMorphism.comp fZ εX).geometric.R ⟶
        (RingedToposMorphism.comp εS fE).geometric.R,
      ∀ (F : Sheaf K (Type (u + 1))) (U : AsSmall.{u + 1} S.Opens)
        (x : F.obj.obj (op (O.obj (e.inverse.obj U)))),
        (b.app F).hom.app (op U) x =
          ObjectProperty.homMk ((c.hom.app (e.inverse.obj U)) ≫
            yonedaEquiv.symm x) := by
  intro hX hS fZ fE εX εS c e chartX Gₓ O K
  let chartS := ((schemeEtaleComparisonFunctor S).obj
    (Scheme.Etale.mk (𝟙 S))).object
  let Gₛ := zariskiRestrictionSiteFunctor (schemeStack S).toSchPseudofunctor S
    chartS.v chartS.isEtale
  let KS := etaleTopology (schemeStack S).toSchPseudofunctor
  let P := sectionPairFunctor (schemeStackMap f) hS hX
  letI : Gₓ.IsContinuous (Opens.grothendieckTopology X) K :=
    openRestriction_isContinuous (schemeStack X).toSchPseudofunctor X Gₓ
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  letI : (AsSmall.equiv.inverse ⋙ Gₓ).IsContinuous
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X)) K :=
    Functor.isContinuous_comp AsSmall.equiv.inverse Gₓ
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X))
      (Opens.grothendieckTopology X) K
  letI : (Opens.map f.base ⋙ AsSmall.equiv.functor).IsContinuous
      (Opens.grothendieckTopology S)
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X)) :=
    Functor.isContinuous_comp (Opens.map f.base) AsSmall.equiv.functor
      (Opens.grothendieckTopology S) (Opens.grothendieckTopology X)
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X))
  letI : (e.inverse ⋙ (Opens.map f.base ⋙ AsSmall.equiv.functor)).IsContinuous
      (e.inverse.inducedTopology (Opens.grothendieckTopology S))
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X)) :=
    Functor.isContinuous_comp e.inverse (Opens.map f.base ⋙ AsSmall.equiv.functor)
      (e.inverse.inducedTopology (Opens.grothendieckTopology S))
      (Opens.grothendieckTopology S)
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X))
  letI : Gₛ.IsContinuous (Opens.grothendieckTopology S) KS :=
    openRestriction_isContinuous (schemeStack S).toSchPseudofunctor S Gₛ
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  letI : (e.inverse ⋙ Gₛ).IsContinuous
      (e.inverse.inducedTopology (Opens.grothendieckTopology S)) KS :=
    Functor.isContinuous_comp e.inverse Gₛ
      (e.inverse.inducedTopology (Opens.grothendieckTopology S))
      (Opens.grothendieckTopology S) KS
  let cmp (F : Sheaf K (Type (u + 1))) :
      (RingedToposMorphism.comp fZ εX).geometric.R.obj F ⟶
        (RingedToposMorphism.comp εS fE).geometric.R.obj F :=
    InducedCategory.homMk {
        app := fun U => TypeCat.ofHom (fun x =>
          ObjectProperty.homMk ((c.hom.app (e.inverse.obj U.unop)) ≫
            yonedaEquiv.symm x))
        naturality := by
          intro U V i
          ext x
          have hA : ((fZ.comp εX).geometric.R.obj F).obj.map i =
              (fZ.geometric.R.obj (εX.geometric.R.obj F)).obj.map i := rfl
          have h1 := Functor.sheafPushforwardContinuous_obj_obj_map
            (e.inverse ⋙ (Opens.map f.base ⋙ AsSmall.equiv.functor)) (Type (u + 1))
            (e.inverse.inducedTopology (Opens.grothendieckTopology S))
            (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X))
            (((AsSmall.equiv.inverse ⋙ Gₓ).sheafPushforwardContinuous
                (Type (u + 1)) (AsSmall.equiv.inverse.inducedTopology
                  (Opens.grothendieckTopology X)) K).obj F) i
          have h2 := Functor.sheafPushforwardContinuous_obj_obj_map
            (AsSmall.equiv.inverse ⋙ Gₓ) (Type (u + 1))
            (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X)) K F
            ((e.inverse ⋙ (Opens.map f.base ⋙ AsSmall.equiv.functor)).map i.unop).op
          have hR1 : ((fZ.comp εX).geometric.R.obj F).obj.map i =
              F.obj.map ((Opens.map f.base ⋙ Gₓ).map (e.inverse.map i.unop)).op :=
            hA.trans (h1.trans (h2.trans (by rfl)))
          have hA2 : ((εS.comp fE).geometric.R.obj F).obj.map i =
              (εS.geometric.R.obj (fE.geometric.R.obj F)).obj.map i := rfl
          have hE'' : (fE.geometric.R.obj F).obj.map
              ((e.inverse ⋙ Gₛ).map i.unop).op =
                ((Presheaf.restrictedYoneda P).obj F).map
                  ((e.inverse ⋙ Gₛ).map i.unop).op := by
            rfl
          have hmap : ((Presheaf.restrictedYoneda P).obj F).map
              ((e.inverse ⋙ Gₛ).map i.unop).op =
              TypeCat.ofHom fun g => P.map (Gₛ.map (e.inverse.map i.unop)) ≫ g :=
            Presheaf.restrictedYoneda_obj_map P F
              ((e.inverse ⋙ Gₛ).map i.unop).op
          have h1''' := Functor.sheafPushforwardContinuous_obj_obj_map
            (e.inverse ⋙ Gₛ) (Type (u + 1))
            (e.inverse.inducedTopology (Opens.grothendieckTopology S)) KS (fE.geometric.R.obj F) i
          have hR2 : ((εS.comp fE).geometric.R.obj F).obj.map i =
              TypeCat.ofHom fun g => P.map (Gₛ.map (e.inverse.map i.unop)) ≫ g :=
            hA2.trans (h1'''.trans (hE''.trans hmap))
          rw [hR1, hR2]
          show ObjectProperty.homMk (c.hom.app (e.inverse.obj V.unop) ≫
              yonedaEquiv.symm (F.obj.map ((Opens.map f.base ⋙ Gₓ).map (e.inverse.map i.unop)).op x)) =
            P.map (Gₛ.map (e.inverse.map i.unop)) ≫
              ObjectProperty.homMk (c.hom.app (e.inverse.obj U.unop) ≫ yonedaEquiv.symm x)
          have hc : c.hom.app (e.inverse.obj V.unop) ≫
              yoneda.map ((Opens.map f.base ⋙ Gₓ).map (e.inverse.map i.unop)) =
                (Gₛ ⋙ sectionPairFunctor (schemeStackMap f) hS hX ⋙
                  sheafToPresheaf (etaleTopology (schemeStack X).toSchPseudofunctor) (Type (u + 1))).map
                  (e.inverse.map i.unop) ≫ c.hom.app (e.inverse.obj U.unop) :=
            (c.hom.naturality (e.inverse.map i.unop)).symm
          rw [← yonedaEquiv_symm_naturality_left
            ((Opens.map f.base ⋙ Gₓ).map (e.inverse.map i.unop)) F.obj x,
            ← Category.assoc, hc, Category.assoc]
          rfl }
  let b : (RingedToposMorphism.comp fZ εX).geometric.R ⟶
      (RingedToposMorphism.comp εS fE).geometric.R :=
    { app := cmp
    , naturality := by
          intro F G g
          ext U x
          have hR1 := Functor.sheafPushforwardContinuous_map_hom_app
            (e.inverse ⋙ (Opens.map f.base ⋙ AsSmall.equiv.functor)) (Type (u + 1))
            (e.inverse.inducedTopology (Opens.grothendieckTopology S))
            (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X))
            (εX.geometric.R.map g) U
          have hR1' := Functor.sheafPushforwardContinuous_map_hom_app
            (AsSmall.equiv.inverse ⋙ Gₓ) (Type (u + 1))
            (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X)) K
            g (op ((e.inverse ⋙ (Opens.map f.base ⋙ AsSmall.equiv.functor)).obj U.unop))
          have h1f : ((fZ.comp εX).geometric.R.map g).hom.app U =
              g.hom.app (op (O.obj (e.inverse.obj U.unop))) :=
            hR1.trans hR1'
          have hR2 := Functor.sheafPushforwardContinuous_map_hom_app
            (e.inverse ⋙ Gₛ) (Type (u + 1))
            (e.inverse.inducedTopology (Opens.grothendieckTopology S)) KS
            (fE.geometric.R.map g) U
          have h2f : ((εS.comp fE).geometric.R.map g).hom.app U =
              TypeCat.ofHom fun φ => φ ≫ g :=
            hR2.trans (Presheaf.restrictedYoneda_map_app P g
              (op ((e.inverse ⋙ Gₛ).obj U.unop)))
          simp only [ObjectProperty.FullSubcategory.comp_hom,
            NatTrans.comp_app, h1f, h2f]
          show (cmp G).hom.app U
              (g.hom.app (op (O.obj (e.inverse.obj (unop U)))) x) =
            (cmp F).hom.app U x ≫ g
          have hF : (cmp F).hom.app U x =
              ObjectProperty.homMk (c.hom.app (e.inverse.obj U.unop) ≫ yonedaEquiv.symm x) :=
            rfl
          have hG : (cmp G).hom.app U (g.hom.app (op (O.obj (e.inverse.obj (unop U)))) x) =
              ObjectProperty.homMk (c.hom.app (e.inverse.obj U.unop) ≫
                yonedaEquiv.symm (g.hom.app (op (O.obj (e.inverse.obj (unop U)))) x)) :=
            rfl
          rw [hF, hG]
          have hnr := yonedaEquiv_symm_naturality_right (O.obj (e.inverse.obj (unop U))) g.hom x
          rw [← hnr, ← Category.assoc]
          apply ObjectProperty.hom_ext
          rfl }
  refine ⟨b, ?_⟩
  intro F U x
  rfl

end HodgeAtoms.SchemeEtaleZariski
