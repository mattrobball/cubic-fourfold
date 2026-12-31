module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.ringedDirectImageBridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleToposBridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_space.spaceEtaleSetSquare

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackCommRingSheafULift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedToposHomOfRestriction
import StacksFrontier.Deformation.ToposThickening.Helpers.ObstructionDescentKey
import StacksFrontier.Deformation.ToposThickening.Trivialization.AdjunctionForget

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open HodgeAtoms TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

private theorem forget_pullbackCommRingSheafULift_hom
    {C : Type (u + 1)} [Category.{u, u + 1} C] (J : GrothendieckTopology C)
    [J.HasSheafCompose uliftFunctor.{u + 1, u}]
    [J.HasSheafCompose (forget RingCat.{u})]
    [J.HasSheafCompose (forget RingCat.{u + 1})]
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [J.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [J.HasSheafCompose (forget CommRingCat.{u})]
    [J.HasSheafCompose (forget CommRingCat.{u + 1})]
    (O : Sheaf J CommRingCat.{u}) :
    (sheafCompose J (forget CommRingCat.{u + 1})).map
      (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafULift.{u, u, u + 1} J O).hom =
    𝟙 ((sheafCompose J uliftFunctor.{u + 1, u}).obj
      ((sheafCompose J (forget CommRingCat.{u})).obj O)) := by
  apply Sheaf.hom_ext
  ext U x
  rfl

private theorem forget_pullbackCommRingSheafULift_inv
    {C : Type (u + 1)} [Category.{u, u + 1} C] (J : GrothendieckTopology C)
    [J.HasSheafCompose uliftFunctor.{u + 1, u}]
    [J.HasSheafCompose (forget RingCat.{u})]
    [J.HasSheafCompose (forget RingCat.{u + 1})]
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [J.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [J.HasSheafCompose (forget CommRingCat.{u})]
    [J.HasSheafCompose (forget CommRingCat.{u + 1})]
    (O : Sheaf J CommRingCat.{u}) :
    (sheafCompose J (forget CommRingCat.{u + 1})).map
      (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafULift.{u, u, u + 1} J O).inv =
    𝟙 ((sheafCompose J uliftFunctor.{u + 1, u}).obj
      ((sheafCompose J (forget CommRingCat.{u})).obj O)) := by
  apply Sheaf.hom_ext
  ext U x
  rfl

section Compose123
variable
    {CS : Type (u + 1)} [Category.{u, u + 1} CS] (KS : GrothendieckTopology CS)
    {CX : Type (u + 1)} [Category.{u, u + 1} CX] (KX : GrothendieckTopology CX)
    {DS : Type (u + 1)} [Category.{u + 1, u + 1} DS] (JS : GrothendieckTopology DS)
    {DX : Type (u + 1)} [Category.{u + 1, u + 1} DX] (JX : GrothendieckTopology DX)
    [KS.HasSheafCompose uliftFunctor.{u + 1, u}] [KX.HasSheafCompose uliftFunctor.{u + 1, u}]
    [KS.HasSheafCompose (forget RingCat.{u})] [KS.HasSheafCompose (forget RingCat.{u + 1})]
    [KX.HasSheafCompose (forget RingCat.{u})] [KX.HasSheafCompose (forget RingCat.{u + 1})]
    [JS.HasSheafCompose (forget RingCat.{u + 1})] [JX.HasSheafCompose (forget RingCat.{u + 1})]
    [KS.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [KS.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [KX.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [KX.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [JS.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [JX.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [KS.HasSheafCompose (forget CommRingCat.{u})] [KS.HasSheafCompose (forget CommRingCat.{u + 1})]
    [KX.HasSheafCompose (forget CommRingCat.{u})] [KX.HasSheafCompose (forget CommRingCat.{u + 1})]
    [JS.HasSheafCompose (forget CommRingCat.{u + 1})]
    [JX.HasSheafCompose (forget CommRingCat.{u + 1})]
    (LspU : Sheaf KS (Type u) ⥤ Sheaf KX (Type u)) [PreservesFiniteProducts LspU]
    (uX : Stacks.MorphismOfTopoi (Sheaf JX (Type (u + 1))) (Sheaf KX (Type (u + 1))))
    (uS : Stacks.MorphismOfTopoi (Sheaf JS (Type (u + 1))) (Sheaf KS (Type (u + 1))))
    (qEtM : Stacks.MorphismOfTopoi (Sheaf JX (Type (u + 1))) (Sheaf JS (Type (u + 1))))
    [PreservesFiniteProducts uX.inverseImage] [PreservesFiniteProducts uS.inverseImage]
    [PreservesFiniteProducts qEtM.inverseImage]

private noncomputable def e1Ring (OSu : Sheaf KS CommRingCat.{u}) :
    uX.inverseImageRing.obj
        ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj
          (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KX LspU OSu)) ≅
      Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf JX
        ((LspU ⋙ sheafCompose KX uliftFunctor.{u + 1, u}) ⋙ uX.inverseImage) OSu :=
  haveI : PreservesFiniteProducts (LspU ⋙ sheafCompose KX uliftFunctor.{u + 1, u}) := inferInstance
  uX.inverseImageRing.mapIso
      (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafULift.{u, u, u + 1} KX
        (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KX LspU OSu)).symm ≪≫
    uX.inverseImageRing.mapIso
      (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate KX KX LspU
        (sheafCompose KX uliftFunctor.{u + 1, u}) OSu) ≪≫
    Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate KX JX
      (LspU ⋙ sheafCompose KX uliftFunctor.{u + 1, u}) uX.inverseImage OSu

private noncomputable def e3Ring (OSu : Sheaf KS CommRingCat.{u}) :
    Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf JX
        (sheafCompose KS uliftFunctor.{u + 1, u} ⋙ (uS.inverseImage ⋙ qEtM.inverseImage)) OSu ≅
      qEtM.inverseImageRing.obj (uS.inverseImageRing.obj
        (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KS
          (sheafCompose KS uliftFunctor.{u + 1, u}) OSu)) :=
  (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate KS JX
      (sheafCompose KS uliftFunctor.{u + 1, u}) (uS.inverseImage ⋙ qEtM.inverseImage) OSu).symm ≪≫
    (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate JS JX uS.inverseImage
      qEtM.inverseImage
      (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KS
        (sheafCompose KS uliftFunctor.{u + 1, u}) OSu)).symm

private theorem e1Ring_forget (OSu : Sheaf KS CommRingCat.{u}) :
    (sheafCompose JX (forget CommRingCat.{u + 1})).map (e1Ring KS KX JX LspU uX OSu).hom =
      𝟙 (((LspU ⋙ sheafCompose KX uliftFunctor.{u + 1, u}) ⋙ uX.inverseImage).obj
        ((sheafCompose KS (forget CommRingCat.{u})).obj OSu)) := by
  let UX := sheafCompose KX uliftFunctor.{u + 1, u}
  have : PreservesFiniteProducts (LspU ⋙ UX) := inferInstance
  let e1a := (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafULift.{u, u, u + 1} KX
    (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KX LspU OSu)).symm
  let e1b := Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate KX KX LspU UX OSu
  let e1c := Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate KX JX (LspU ⋙ UX) uX.inverseImage OSu
  let e1Ring := uX.inverseImageRing.mapIso e1a ≪≫ uX.inverseImageRing.mapIso e1b ≪≫ e1c
  let OSuSet : Sheaf KS (Type u) := (sheafCompose KS (forget CommRingCat.{u})).obj OSu
  let O1 : Sheaf JX (Type (u + 1)) := ((LspU ⋙ UX) ⋙ uX.inverseImage).obj OSuSet
  have hcomp2 : ∀ {A B C : Sheaf JX (Type (u + 1))} {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ C},
      f₁ = f₂ → g₁ = g₂ → f₁ ≫ g₁ = f₂ ≫ g₂ := fun hf hg => by subst hf; subst hg; rfl
  have he1 : (sheafCompose JX (forget CommRingCat.{u + 1})).map e1Ring.hom = 𝟙 O1 := by
      have h1_step : (sheafCompose JX (forget CommRingCat.{u + 1})).map e1Ring.hom =
          (sheafCompose JX (forget CommRingCat.{u + 1})).map (uX.inverseImageRing.map e1a.hom) ≫
          ((sheafCompose JX (forget CommRingCat.{u + 1})).map (uX.inverseImageRing.map e1b.hom) ≫
            (sheafCompose JX (forget CommRingCat.{u + 1})).map e1c.hom) :=
        ((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp (uX.inverseImageRing.map e1a.hom) _).trans
          (congrArg _ ((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp
            (uX.inverseImageRing.map e1b.hom) e1c.hom))
      have h1a : (sheafCompose JX (forget CommRingCat.{u + 1})).map
          (uX.inverseImageRing.map e1a.hom) = 𝟙 O1 :=
        (Stacks.Sheaves.ToposPullback.underlyingRingSheaf_map_pullbackCommRingSheafMap
          JX uX.inverseImage e1a.hom).trans
          ((congrArg uX.inverseImage.map (forget_pullbackCommRingSheafULift_inv KX _)).trans
            (uX.inverseImage.map_id _))
      have h1b : (sheafCompose JX (forget CommRingCat.{u + 1})).map
          (uX.inverseImageRing.map e1b.hom) = 𝟙 O1 :=
        (Stacks.Sheaves.ToposPullback.underlyingRingSheaf_map_pullbackCommRingSheafMap
          JX uX.inverseImage e1b.hom).trans
          ((congrArg uX.inverseImage.map
            (Stacks.Sheaves.ToposPullback.forget_map_pullbackCommRingSheafIterate_hom
              KX KX LspU UX OSu)).trans
            (uX.inverseImage.map_id _))
      have h1c : (sheafCompose JX (forget CommRingCat.{u + 1})).map e1c.hom = 𝟙 O1 :=
        Stacks.Sheaves.ToposPullback.forget_map_pullbackCommRingSheafIterate_hom
          KX JX (LspU ⋙ UX) uX.inverseImage OSu
      exact h1_step.trans
        ((hcomp2 h1a ((hcomp2 h1b h1c).trans (Category.id_comp (𝟙 O1)))).trans
          (Category.id_comp (𝟙 O1)))
  exact he1

private theorem e3a_inv_forget (OSu : Sheaf KS CommRingCat.{u}) :
    (sheafCompose JX (forget CommRingCat.{u + 1})).map
      (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate KS JX
        (sheafCompose KS uliftFunctor.{u + 1, u}) (uS.inverseImage ⋙ qEtM.inverseImage) OSu).inv =
      𝟙 ((sheafCompose KS uliftFunctor.{u + 1, u} ⋙ (uS.inverseImage ⋙ qEtM.inverseImage)).obj
        ((sheafCompose KS (forget CommRingCat.{u})).obj OSu)) := by
  have hf := Stacks.Sheaves.ToposPullback.forget_map_pullbackCommRingSheafIterate_hom
      KS JX (sheafCompose KS uliftFunctor.{u + 1, u}) (uS.inverseImage ⋙ qEtM.inverseImage) OSu
  exact (Stacks.SheafOfModules.map_inv_eq_of_map_hom_eq (sheafCompose JX (forget CommRingCat.{u + 1}))
    (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate KS JX
        (sheafCompose KS uliftFunctor.{u + 1, u}) (uS.inverseImage ⋙ qEtM.inverseImage) OSu)
    (Iso.refl _) hf)

private theorem e3b_inv_forget (OSu : Sheaf KS CommRingCat.{u}) :
    (sheafCompose JX (forget CommRingCat.{u + 1})).map
      (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate JS JX uS.inverseImage
        qEtM.inverseImage (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KS
          (sheafCompose KS uliftFunctor.{u + 1, u}) OSu)).inv =
      𝟙 ((sheafCompose KS uliftFunctor.{u + 1, u} ⋙ (uS.inverseImage ⋙ qEtM.inverseImage)).obj
        ((sheafCompose KS (forget CommRingCat.{u})).obj OSu)) := by
  have hf := Stacks.Sheaves.ToposPullback.forget_map_pullbackCommRingSheafIterate_hom
      JS JX uS.inverseImage qEtM.inverseImage
      (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KS
          (sheafCompose KS uliftFunctor.{u + 1, u}) OSu)
  exact (Stacks.SheafOfModules.map_inv_eq_of_map_hom_eq (sheafCompose JX (forget CommRingCat.{u + 1}))
    (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate JS JX uS.inverseImage
        qEtM.inverseImage (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KS
          (sheafCompose KS uliftFunctor.{u + 1, u}) OSu))
    (Iso.refl _) hf)

private theorem e3Ring_forget (OSu : Sheaf KS CommRingCat.{u}) :
    (sheafCompose JX (forget CommRingCat.{u + 1})).map (e3Ring KS JS JX uS qEtM OSu).hom =
      𝟙 ((sheafCompose KS uliftFunctor.{u + 1, u} ⋙ (uS.inverseImage ⋙ qEtM.inverseImage)).obj
        ((sheafCompose KS (forget CommRingCat.{u})).obj OSu)) := by
  have h3_step : (sheafCompose JX (forget CommRingCat.{u + 1})).map (e3Ring KS JS JX uS qEtM OSu).hom =
      (sheafCompose JX (forget CommRingCat.{u + 1})).map
        (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate KS JX
          (sheafCompose KS uliftFunctor.{u + 1, u}) (uS.inverseImage ⋙ qEtM.inverseImage) OSu).inv ≫
      (sheafCompose JX (forget CommRingCat.{u + 1})).map
        (Stacks.Sheaves.ToposPullback.pullbackCommRingSheafIterate JS JX uS.inverseImage
          qEtM.inverseImage (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KS
            (sheafCompose KS uliftFunctor.{u + 1, u}) OSu)).inv :=
    (sheafCompose JX (forget CommRingCat.{u + 1})).map_comp _ _
  refine h3_step.trans ?_
  rw [e3a_inv_forget KS JS JX uS qEtM OSu, e3b_inv_forget KS JS JX uS qEtM OSu]
  exact Category.id_comp _

private theorem exists_composeRingIso123
    (η : (LspU ⋙ sheafCompose KX uliftFunctor.{u + 1, u}) ⋙ uX.inverseImage ≅
      sheafCompose KS uliftFunctor.{u + 1, u} ⋙ (uS.inverseImage ⋙ qEtM.inverseImage))
    (OSu : Sheaf KS CommRingCat.{u}) :
    ∃ (e : uX.inverseImageRing.obj
        ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj
          (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KX LspU OSu)) ≅
      qEtM.inverseImageRing.obj (uS.inverseImageRing.obj
        (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KS
          (sheafCompose KS uliftFunctor.{u + 1, u}) OSu))),
      (sheafCompose JX (forget CommRingCat.{u + 1})).map e.hom =
        η.hom.app ((sheafCompose KS (forget CommRingCat.{u})).obj OSu) := by
  have : PreservesFiniteLimits qEtM.inverseImage := qEtM.preservesFiniteLimits
  have : PreservesFiniteProducts qEtM.inverseImage := inferInstance
  have : PreservesFiniteLimits uS.inverseImage := uS.preservesFiniteLimits
  have : PreservesFiniteProducts uS.inverseImage := inferInstance
  have : PreservesFiniteLimits uX.inverseImage := uX.preservesFiniteLimits
  have : PreservesFiniteProducts uX.inverseImage := inferInstance
  let e2Ring := Stacks.Sheaves.ToposPullback.pullbackCommRingSheafCongr JX η OSu
  refine ⟨e1Ring KS KX JX LspU uX OSu ≪≫ e2Ring ≪≫ e3Ring KS JS JX uS qEtM OSu, ?_⟩
  have he2 : (sheafCompose JX (forget CommRingCat.{u + 1})).map e2Ring.hom =
      η.hom.app ((sheafCompose KS (forget CommRingCat.{u})).obj OSu) :=
    Stacks.Sheaves.ToposPullback.pullbackCommRingSheafCongrMap_forget JX η.hom OSu
  have hcomp2 : ∀ {A B C : Sheaf JX (Type (u + 1))} {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ C},
      f₁ = f₂ → g₁ = g₂ → f₁ ≫ g₁ = f₂ ≫ g₂ := fun hf hg => by subst hf; subst hg; rfl
  have h123_step : (sheafCompose JX (forget CommRingCat.{u + 1})).map
      (e1Ring KS KX JX LspU uX OSu ≪≫ e2Ring ≪≫ e3Ring KS JS JX uS qEtM OSu).hom =
      (sheafCompose JX (forget CommRingCat.{u + 1})).map (e1Ring KS KX JX LspU uX OSu).hom ≫
      ((sheafCompose JX (forget CommRingCat.{u + 1})).map e2Ring.hom ≫
        (sheafCompose JX (forget CommRingCat.{u + 1})).map (e3Ring KS JS JX uS qEtM OSu).hom) :=
    ((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp (e1Ring KS KX JX LspU uX OSu).hom
      (e2Ring ≪≫ e3Ring KS JS JX uS qEtM OSu).hom).trans
      (congrArg _ ((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp e2Ring.hom
        (e3Ring KS JS JX uS qEtM OSu).hom))
  exact h123_step.trans
    ((hcomp2 (e1Ring_forget KS KX JX LspU uX OSu)
      ((hcomp2 he2 (e3Ring_forget KS JS JX uS qEtM OSu)).trans
        (Category.comp_id (η.hom.app ((sheafCompose KS (forget CommRingCat.{u})).obj OSu))))).trans
      (Category.id_comp (η.hom.app ((sheafCompose KS (forget CommRingCat.{u})).obj OSu))))

end Compose123

private theorem exists_counit_iso
    {C : Type (u + 1)} [Category.{u, u + 1} C] (K : GrothendieckTopology C)
    {D : Type (u + 1)} [Category.{u + 1, u + 1} D] (J : GrothendieckTopology D)
    [K.HasSheafCompose (forget RingCat.{u + 1})] [J.HasSheafCompose (forget RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [J.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [K.HasSheafCompose (forget CommRingCat.{u + 1})]
    [J.HasSheafCompose (forget CommRingCat.{u + 1})]
    (f : Stacks.MorphismOfTopoi (Sheaf J (Type (u + 1))) (Sheaf K (Type (u + 1))))
    (O' : Sheaf K CommRingCat.{u + 1}) (O : Sheaf J CommRingCat.{u + 1})
    (σ : O' ≅ f.pushforwardRing.obj O) [IsIso (f.ringAdjunction.counit.app O)] :
    ∃ (e : f.inverseImageRing.obj O' ≅ O),
      (sheafCompose J (forget CommRingCat.{u + 1})).map e.hom =
      (f.adj.homEquiv ((sheafCompose K (forget CommRingCat.{u + 1})).obj O')
        ((sheafCompose J (forget CommRingCat.{u + 1})).obj O)).symm
        ((sheafCompose K (forget CommRingCat.{u + 1})).map σ.hom) := by
  refine ⟨f.inverseImageRing.mapIso σ ≪≫ asIso (f.ringAdjunction.counit.app O), ?_⟩
  apply (f.adj.homEquiv ((sheafCompose K (forget CommRingCat.{u + 1})).obj O')
    ((sheafCompose J (forget CommRingCat.{u + 1})).obj O)).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine (f.ringAdjunction_homEquiv_forget _ _ _).symm.trans ?_
  congr 1
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit,
    f.ringAdjunction.right_triangle_components, Category.comp_id]

/-- The underlying sheaf-of-sets map of the explicit composite
`f.inverseImageRing.mapIso σ ≪≫ asIso (f.ringAdjunction.counit.app O)` is the adjunct of
the underlying map of `σ`. -/
private theorem forget_map_counitIsoComp
    {C : Type (u + 1)} [Category.{u, u + 1} C] (K : GrothendieckTopology C)
    {D : Type (u + 1)} [Category.{u + 1, u + 1} D] (J : GrothendieckTopology D)
    [K.HasSheafCompose (forget RingCat.{u + 1})] [J.HasSheafCompose (forget RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [J.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [K.HasSheafCompose (forget CommRingCat.{u + 1})]
    [J.HasSheafCompose (forget CommRingCat.{u + 1})]
    (f : Stacks.MorphismOfTopoi (Sheaf J (Type (u + 1))) (Sheaf K (Type (u + 1))))
    (O' : Sheaf K CommRingCat.{u + 1}) (O : Sheaf J CommRingCat.{u + 1})
    (σ : O' ≅ f.pushforwardRing.obj O) [IsIso (f.ringAdjunction.counit.app O)] :
    (sheafCompose J (forget CommRingCat.{u + 1})).map
        (f.inverseImageRing.mapIso σ ≪≫ asIso (f.ringAdjunction.counit.app O)).hom =
      (f.adj.homEquiv ((sheafCompose K (forget CommRingCat.{u + 1})).obj O')
        ((sheafCompose J (forget CommRingCat.{u + 1})).obj O)).symm
        ((sheafCompose K (forget CommRingCat.{u + 1})).map σ.hom) := by
  apply (f.adj.homEquiv _ _).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  refine (f.ringAdjunction_homEquiv_forget _ _ _).symm.trans ?_
  congr 1
  dsimp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit,
    f.ringAdjunction.right_triangle_components, Category.comp_id]

private theorem exists_ringedInverse_adj
    {C D : Type (u + 1)} [Category.{u + 1} C] [Category.{u + 1} D]
    {JS : GrothendieckTopology C} {JX : GrothendieckTopology D}
    [JS.HasSheafCompose (forget RingCat.{u + 1})] [JX.HasSheafCompose (forget RingCat.{u + 1})]
    [JS.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [JX.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [JS.HasSheafCompose (forget CommRingCat.{u + 1})]
    [JX.HasSheafCompose (forget CommRingCat.{u + 1})]
    (gm : GeometricMorphism JS JX)
    (O₁ : Sheaf JS CommRingCat.{u + 1}) (O₂ : Sheaf JX CommRingCat.{u + 1})
    (β : O₁ ⟶ (Sheaf.ringedDirectImage gm).obj O₂) :
    let M := geometricMorphismToMorphismOfTopoi gm
    ∃ (e : M.inverseImageRing.obj O₁ ≅ (Sheaf.ringedInverseImage gm).obj O₁),
      (sheafCompose JX (forget CommRingCat.{u + 1})).map
        (e.hom ≫
          ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).homEquiv O₁ O₂).symm β) =
      (gm.adj.homEquiv ((sheafCompose JS (forget CommRingCat.{u + 1})).obj O₁)
        ((sheafCompose JX (forget CommRingCat.{u + 1})).obj O₂)).symm
        ((sheafCompose JS (forget CommRingCat.{u + 1})).map β) := by
  intro M
  let dirIso : Sheaf.ringedDirectImage gm ≅ M.pushforwardRing :=
    ringedDirectImageIsoPushforwardRing gm
  let invIso : Sheaf.ringedInverseImage gm ≅ M.inverseImageRing :=
    Adjunction.leftAdjointUniq
      ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).ofNatIsoRight dirIso)
      M.ringAdjunction
  let φ := ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).homEquiv O₁ O₂).symm β
  refine ⟨(invIso.app O₁).symm, ?_⟩
  apply (gm.adj.homEquiv ((sheafCompose JS (forget CommRingCat.{u + 1})).obj O₁)
    ((sheafCompose JX (forget CommRingCat.{u + 1})).obj O₂)).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
  have hqM := M.ringAdjunction_homEquiv_forget O₁ O₂ ((invIso.app O₁).inv ≫ φ)
  refine hqM.symm.trans ?_
  have htr : M.ringAdjunction.homEquiv O₁ O₂ ((invIso.app O₁).inv ≫ φ) =
      β ≫ dirIso.hom.app O₂ := by
    let adj1 := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).ofNatIsoRight dirIso
    have h2 : adj1.homEquiv O₁ O₂ φ = β ≫ dirIso.hom.app O₂ :=
      (Adjunction.homEquiv_ofNatIsoRight_apply _ dirIso φ).trans
        (congrArg (· ≫ dirIso.hom.app O₂) (Equiv.apply_symm_apply _ _))
    rw [M.ringAdjunction.homEquiv_unit, CategoryTheory.Functor.map_comp, ← Category.assoc]
    have hu : M.ringAdjunction.unit.app O₁ ≫ M.pushforwardRing.map ((invIso.app O₁).inv) =
        adj1.unit.app O₁ := by
      have h := congrArg (fun t => t.app O₁)
        (Adjunction.unit_leftAdjointUniq_hom adj1 M.ringAdjunction)
      change adj1.unit.app O₁ ≫ M.pushforwardRing.map (invIso.app O₁).hom =
          M.ringAdjunction.unit.app O₁ at h
      rw [← h, Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
        CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    rw [hu]
    exact (adj1.homEquiv_unit _ _ φ).symm.trans h2
  rw [htr, CategoryTheory.Functor.map_comp]
  have hdir := ringedDirectImageIsoPushforwardRing_forget gm O₂
  exact (congrArg _ hdir).trans (Category.comp_id _)

section RingSquareAbs
variable
    {CS : Type (u + 1)} [Category.{u, u + 1} CS] (KS : GrothendieckTopology CS)
    {CX : Type (u + 1)} [Category.{u, u + 1} CX] (KX : GrothendieckTopology CX)
    {DS : Type (u + 1)} [Category.{u + 1, u + 1} DS] (JS : GrothendieckTopology DS)
    {DX : Type (u + 1)} [Category.{u + 1, u + 1} DX] (JX : GrothendieckTopology DX)
    [KS.HasSheafCompose uliftFunctor.{u + 1, u}] [KX.HasSheafCompose uliftFunctor.{u + 1, u}]
    [KS.HasSheafCompose (forget RingCat.{u})] [KS.HasSheafCompose (forget RingCat.{u + 1})]
    [KX.HasSheafCompose (forget RingCat.{u})] [KX.HasSheafCompose (forget RingCat.{u + 1})]
    [JS.HasSheafCompose (forget RingCat.{u + 1})] [JX.HasSheafCompose (forget RingCat.{u + 1})]
    [KS.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [KS.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [KX.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [KX.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [JS.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [JX.HasSheafCompose (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})]
    [KS.HasSheafCompose (forget CommRingCat.{u})] [KS.HasSheafCompose (forget CommRingCat.{u + 1})]
    [KX.HasSheafCompose (forget CommRingCat.{u})] [KX.HasSheafCompose (forget CommRingCat.{u + 1})]
    [JS.HasSheafCompose (forget CommRingCat.{u + 1})]
    [JX.HasSheafCompose (forget CommRingCat.{u + 1})]
    (LspU : Sheaf KS (Type u) ⥤ Sheaf KX (Type u)) [PreservesFiniteProducts LspU]
    (uX : Stacks.MorphismOfTopoi (Sheaf JX (Type (u + 1))) (Sheaf KX (Type (u + 1))))
    (uS : Stacks.MorphismOfTopoi (Sheaf JS (Type (u + 1))) (Sheaf KS (Type (u + 1))))
    (qEtM : Stacks.MorphismOfTopoi (Sheaf JX (Type (u + 1))) (Sheaf JS (Type (u + 1))))
    [PreservesFiniteProducts uX.inverseImage] [PreservesFiniteProducts uS.inverseImage]
    [PreservesFiniteProducts qEtM.inverseImage]

private theorem ringSquare_abstract
    (gm : GeometricMorphism JS JX)
    (η : (LspU ⋙ sheafCompose KX uliftFunctor.{u + 1, u}) ⋙ uX.inverseImage ≅
      sheafCompose KS uliftFunctor.{u + 1, u} ⋙ (uS.inverseImage ⋙ gm.L))
    (OSu : Sheaf KS CommRingCat.{u}) (OXu : Sheaf KX CommRingCat.{u})
    (φ0 : Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KX LspU OSu ⟶ OXu)
    (OSP : Sheaf JS CommRingCat.{u + 1}) (OXP : Sheaf JX CommRingCat.{u + 1})
    (σX : (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj OXu ≅
      uX.pushforwardRing.obj OXP)
    (σS : (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KS).obj OSu ≅
      uS.pushforwardRing.obj OSP)
    [IsIso (uX.ringAdjunction.counit.app OXP)] [IsIso (uS.ringAdjunction.counit.app OSP)]
    (β : OSP ⟶ (Sheaf.ringedDirectImage gm).obj OXP)
    (hset :
      let OSuSet : Sheaf KS (Type u) := (sheafCompose KS (forget CommRingCat.{u})).obj OSu
      let OXuSet : Sheaf KX (Type u) := (sheafCompose KX (forget CommRingCat.{u})).obj OXu
      let OSPSet : Sheaf JS (Type (u + 1)) := (sheafCompose JS (forget CommRingCat.{u + 1})).obj OSP
      let OXPSet : Sheaf JX (Type (u + 1)) := (sheafCompose JX (forget CommRingCat.{u + 1})).obj OXP
      let US := sheafCompose KS uliftFunctor.{u + 1, u}
      let UX := sheafCompose KX uliftFunctor.{u + 1, u}
      let fSharpInvSet : LspU.obj OSuSet ⟶ OXuSet := (sheafCompose KX (forget CommRingCat.{u})).map φ0
      let σXSet : UX.obj OXuSet ⟶ uX.pushforward.obj OXPSet :=
        (sheafCompose KX (forget CommRingCat.{u + 1})).map σX.hom
      let σSSet : US.obj OSuSet ⟶ uS.pushforward.obj OSPSet :=
        (sheafCompose KS (forget CommRingCat.{u + 1})).map σS.hom
      let βSet : OSPSet ⟶ gm.R.obj OXPSet :=
        (sheafCompose JS (forget CommRingCat.{u + 1})).map β
      uX.inverseImage.map (UX.map fSharpInvSet) ≫
          (uX.adj.homEquiv (UX.obj OXuSet) OXPSet).symm σXSet =
        η.hom.app OSuSet ≫
          gm.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSPSet).symm σSSet) ≫
          (gm.adj.homEquiv OSPSet OXPSet).symm βSet) :
    ∃ (eSrc : uX.inverseImageRing.obj
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj
            (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KX LspU OSu)) ≅
        (Sheaf.ringedInverseImage gm).obj OSP)
      (eTgt : uX.inverseImageRing.obj
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj OXu) ≅ OXP),
      uX.inverseImageRing.map ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map φ0) ≫
          eTgt.hom =
        eSrc.hom ≫
          ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).homEquiv OSP OXP).symm β := by
  have : PreservesFiniteLimits gm.L := gm.preservesFiniteLimits
  have : PreservesFiniteProducts gm.L := inferInstance
  obtain ⟨e123, he123⟩ := exists_composeRingIso123 KS KX JS JX LspU uX uS
    (geometricMorphismToMorphismOfTopoi gm) η OSu
  obtain ⟨eTgt, heTgt⟩ := exists_counit_iso KX JX uX _ OXP σX
  obtain ⟨eS, heS⟩ := exists_counit_iso KS JS uS _ OSP
    ((Stacks.Sheaves.ToposPullback.pullbackCommRingSheafULift.{u, u, u + 1} KS OSu) ≪≫ σS)
  obtain ⟨eInv, heInv⟩ := exists_ringedInverse_adj gm OSP OXP β
  let qEtM := geometricMorphismToMorphismOfTopoi gm
  let φP : (Sheaf.ringedInverseImage gm).obj OSP ⟶ OXP :=
    ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).homEquiv OSP OXP).symm β
  let eSrc := e123 ≪≫ qEtM.inverseImageRing.mapIso eS ≪≫ eInv
  refine ⟨eSrc, eTgt, ?_⟩
  apply (sheafCompose JX (forget CommRingCat.{u + 1})).map_injective
  let OSuSet : Sheaf KS (Type u) := (sheafCompose KS (forget CommRingCat.{u})).obj OSu
  let OXuSet : Sheaf KX (Type u) := (sheafCompose KX (forget CommRingCat.{u})).obj OXu
  let OSPSet : Sheaf JS (Type (u + 1)) := (sheafCompose JS (forget CommRingCat.{u + 1})).obj OSP
  let OXPSet : Sheaf JX (Type (u + 1)) := (sheafCompose JX (forget CommRingCat.{u + 1})).obj OXP
  let US := sheafCompose KS uliftFunctor.{u + 1, u}
  let UX := sheafCompose KX uliftFunctor.{u + 1, u}
  let fSharpInvSet : LspU.obj OSuSet ⟶ OXuSet := (sheafCompose KX (forget CommRingCat.{u})).map φ0
  let σXSet : UX.obj OXuSet ⟶ uX.pushforward.obj OXPSet :=
    (sheafCompose KX (forget CommRingCat.{u + 1})).map σX.hom
  let σSSet : US.obj OSuSet ⟶ uS.pushforward.obj OSPSet :=
    (sheafCompose KS (forget CommRingCat.{u + 1})).map σS.hom
  let βSet : OSPSet ⟶ gm.R.obj OXPSet :=
    (sheafCompose JS (forget CommRingCat.{u + 1})).map β
  have hσS' : (sheafCompose KS (forget CommRingCat.{u + 1})).map
      ((Stacks.Sheaves.ToposPullback.pullbackCommRingSheafULift.{u, u, u + 1} KS OSu) ≪≫ σS).hom =
      σSSet :=
    ((sheafCompose KS (forget CommRingCat.{u + 1})).map_comp _ _).trans
      ((congrArg (· ≫ (sheafCompose KS (forget CommRingCat.{u + 1})).map σS.hom)
        (forget_pullbackCommRingSheafULift_hom KS OSu)).trans (Category.id_comp _))
  have hcomp2 : ∀ {A B C : Sheaf JX (Type (u + 1))} {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ C},
      f₁ = f₂ → g₁ = g₂ → f₁ ≫ g₁ = f₂ ≫ g₂ := fun hf hg => by subst hf; subst hg; rfl
  have hLHS : (sheafCompose JX (forget CommRingCat.{u + 1})).map
      (uX.inverseImageRing.map ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map φ0) ≫
        eTgt.hom) =
      uX.inverseImage.map (UX.map fSharpInvSet) ≫
        (uX.adj.homEquiv (UX.obj OXuSet) OXPSet).symm σXSet :=
    ((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp
      (uX.inverseImageRing.map ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map φ0))
      eTgt.hom).trans
      (hcomp2
        (Stacks.Sheaves.ToposPullback.underlyingRingSheaf_map_pullbackCommRingSheafMap
          JX uX.inverseImage
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map φ0))
        heTgt)
  have hRHS : (sheafCompose JX (forget CommRingCat.{u + 1})).map (eSrc.hom ≫ φP) =
      η.hom.app OSuSet ≫
        gm.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSPSet).symm σSSet) ≫
        (gm.adj.homEquiv OSPSet OXPSet).symm βSet := by
    have hassoc : eSrc.hom ≫ φP =
        e123.hom ≫ (qEtM.inverseImageRing.mapIso eS).hom ≫ (eInv.hom ≫ φP) := by
      dsimp only [eSrc, Iso.trans_hom]
      simp only [Category.assoc]
    have heSmap : (sheafCompose JX (forget CommRingCat.{u + 1})).map
        ((qEtM.inverseImageRing.mapIso eS).hom) =
        gm.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSPSet).symm σSSet) :=
      (Stacks.Sheaves.ToposPullback.underlyingRingSheaf_map_pullbackCommRingSheafMap
        JX gm.L eS.hom).trans (congrArg gm.L.map (heS.trans (congrArg
          ((uS.adj.homEquiv (US.obj OSuSet) OSPSet).symm) hσS')))
    exact (congrArg (sheafCompose JX (forget CommRingCat.{u + 1})).map hassoc).trans
      (((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp e123.hom
          ((qEtM.inverseImageRing.mapIso eS).hom ≫ (eInv.hom ≫ φP))).trans
        (hcomp2 he123
          (((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp
              (qEtM.inverseImageRing.mapIso eS).hom (eInv.hom ≫ φP)).trans
            (hcomp2 heSmap heInv))))
  exact hLHS.trans (hset.trans hRHS.symm)

private theorem ringSquare_abstract_eTgt
    (gm : GeometricMorphism JS JX)
    (η : (LspU ⋙ sheafCompose KX uliftFunctor.{u + 1, u}) ⋙ uX.inverseImage ≅
      sheafCompose KS uliftFunctor.{u + 1, u} ⋙ (uS.inverseImage ⋙ gm.L))
    (OSu : Sheaf KS CommRingCat.{u}) (OXu : Sheaf KX CommRingCat.{u})
    (φ0 : Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KX LspU OSu ⟶ OXu)
    (OSP : Sheaf JS CommRingCat.{u + 1}) (OXP : Sheaf JX CommRingCat.{u + 1})
    (σX : (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj OXu ≅
      uX.pushforwardRing.obj OXP)
    (σS : (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KS).obj OSu ≅
      uS.pushforwardRing.obj OSP)
    [IsIso (uX.ringAdjunction.counit.app OXP)] [IsIso (uS.ringAdjunction.counit.app OSP)]
    (β : OSP ⟶ (Sheaf.ringedDirectImage gm).obj OXP)
    (hset :
      let OSuSet : Sheaf KS (Type u) := (sheafCompose KS (forget CommRingCat.{u})).obj OSu
      let OXuSet : Sheaf KX (Type u) := (sheafCompose KX (forget CommRingCat.{u})).obj OXu
      let OSPSet : Sheaf JS (Type (u + 1)) := (sheafCompose JS (forget CommRingCat.{u + 1})).obj OSP
      let OXPSet : Sheaf JX (Type (u + 1)) := (sheafCompose JX (forget CommRingCat.{u + 1})).obj OXP
      let US := sheafCompose KS uliftFunctor.{u + 1, u}
      let UX := sheafCompose KX uliftFunctor.{u + 1, u}
      let fSharpInvSet : LspU.obj OSuSet ⟶ OXuSet := (sheafCompose KX (forget CommRingCat.{u})).map φ0
      let σXSet : UX.obj OXuSet ⟶ uX.pushforward.obj OXPSet :=
        (sheafCompose KX (forget CommRingCat.{u + 1})).map σX.hom
      let σSSet : US.obj OSuSet ⟶ uS.pushforward.obj OSPSet :=
        (sheafCompose KS (forget CommRingCat.{u + 1})).map σS.hom
      let βSet : OSPSet ⟶ gm.R.obj OXPSet :=
        (sheafCompose JS (forget CommRingCat.{u + 1})).map β
      uX.inverseImage.map (UX.map fSharpInvSet) ≫
          (uX.adj.homEquiv (UX.obj OXuSet) OXPSet).symm σXSet =
        η.hom.app OSuSet ≫
          gm.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSPSet).symm σSSet) ≫
          (gm.adj.homEquiv OSPSet OXPSet).symm βSet) :
    ∃ (eSrc : uX.inverseImageRing.obj
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj
            (Stacks.Sheaves.ToposPullback.pullbackCommRingSheaf KX LspU OSu)) ≅
        (Sheaf.ringedInverseImage gm).obj OSP),
      uX.inverseImageRing.map ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map φ0) ≫
          (uX.inverseImageRing.mapIso σX ≪≫ asIso (uX.ringAdjunction.counit.app OXP)).hom =
        eSrc.hom ≫
          ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).homEquiv OSP OXP).symm β := by
  have : PreservesFiniteLimits gm.L := gm.preservesFiniteLimits
  have : PreservesFiniteProducts gm.L := inferInstance
  obtain ⟨e123, he123⟩ := exists_composeRingIso123 KS KX JS JX LspU uX uS
    (geometricMorphismToMorphismOfTopoi gm) η OSu
  let eTgt := uX.inverseImageRing.mapIso σX ≪≫ asIso (uX.ringAdjunction.counit.app OXP)
  have heTgt : (sheafCompose JX (forget CommRingCat.{u + 1})).map eTgt.hom =
      (uX.adj.homEquiv ((sheafCompose KX (forget CommRingCat.{u + 1})).obj
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj OXu))
        ((sheafCompose JX (forget CommRingCat.{u + 1})).obj OXP)).symm
        ((sheafCompose KX (forget CommRingCat.{u + 1})).map σX.hom) :=
    forget_map_counitIsoComp KX JX uX _ OXP σX
  obtain ⟨eS, heS⟩ := exists_counit_iso KS JS uS _ OSP
    ((Stacks.Sheaves.ToposPullback.pullbackCommRingSheafULift.{u, u, u + 1} KS OSu) ≪≫ σS)
  obtain ⟨eInv, heInv⟩ := exists_ringedInverse_adj gm OSP OXP β
  let qEtM := geometricMorphismToMorphismOfTopoi gm
  let φP : (Sheaf.ringedInverseImage gm).obj OSP ⟶ OXP :=
    ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm).homEquiv OSP OXP).symm β
  let eSrc := e123 ≪≫ qEtM.inverseImageRing.mapIso eS ≪≫ eInv
  refine ⟨eSrc, ?_⟩
  apply (sheafCompose JX (forget CommRingCat.{u + 1})).map_injective
  let OSuSet : Sheaf KS (Type u) := (sheafCompose KS (forget CommRingCat.{u})).obj OSu
  let OXuSet : Sheaf KX (Type u) := (sheafCompose KX (forget CommRingCat.{u})).obj OXu
  let OSPSet : Sheaf JS (Type (u + 1)) := (sheafCompose JS (forget CommRingCat.{u + 1})).obj OSP
  let OXPSet : Sheaf JX (Type (u + 1)) := (sheafCompose JX (forget CommRingCat.{u + 1})).obj OXP
  let US := sheafCompose KS uliftFunctor.{u + 1, u}
  let UX := sheafCompose KX uliftFunctor.{u + 1, u}
  let fSharpInvSet : LspU.obj OSuSet ⟶ OXuSet := (sheafCompose KX (forget CommRingCat.{u})).map φ0
  let σXSet : UX.obj OXuSet ⟶ uX.pushforward.obj OXPSet :=
    (sheafCompose KX (forget CommRingCat.{u + 1})).map σX.hom
  let σSSet : US.obj OSuSet ⟶ uS.pushforward.obj OSPSet :=
    (sheafCompose KS (forget CommRingCat.{u + 1})).map σS.hom
  let βSet : OSPSet ⟶ gm.R.obj OXPSet :=
    (sheafCompose JS (forget CommRingCat.{u + 1})).map β
  have hσS' : (sheafCompose KS (forget CommRingCat.{u + 1})).map
      ((Stacks.Sheaves.ToposPullback.pullbackCommRingSheafULift.{u, u, u + 1} KS OSu) ≪≫ σS).hom =
      σSSet :=
    ((sheafCompose KS (forget CommRingCat.{u + 1})).map_comp _ _).trans
      ((congrArg (· ≫ (sheafCompose KS (forget CommRingCat.{u + 1})).map σS.hom)
        (forget_pullbackCommRingSheafULift_hom KS OSu)).trans (Category.id_comp _))
  have hcomp2 : ∀ {A B C : Sheaf JX (Type (u + 1))} {f₁ f₂ : A ⟶ B} {g₁ g₂ : B ⟶ C},
      f₁ = f₂ → g₁ = g₂ → f₁ ≫ g₁ = f₂ ≫ g₂ := fun hf hg => by subst hf; subst hg; rfl
  have hLHS : (sheafCompose JX (forget CommRingCat.{u + 1})).map
      (uX.inverseImageRing.map ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map φ0) ≫
        eTgt.hom) =
      uX.inverseImage.map (UX.map fSharpInvSet) ≫
        (uX.adj.homEquiv (UX.obj OXuSet) OXPSet).symm σXSet :=
    ((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp
      (uX.inverseImageRing.map ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map φ0))
      eTgt.hom).trans
      (hcomp2
        (Stacks.Sheaves.ToposPullback.underlyingRingSheaf_map_pullbackCommRingSheafMap
          JX uX.inverseImage
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map φ0))
        heTgt)
  have hRHS : (sheafCompose JX (forget CommRingCat.{u + 1})).map (eSrc.hom ≫ φP) =
      η.hom.app OSuSet ≫
        gm.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSPSet).symm σSSet) ≫
        (gm.adj.homEquiv OSPSet OXPSet).symm βSet := by
    have hassoc : eSrc.hom ≫ φP =
        e123.hom ≫ (qEtM.inverseImageRing.mapIso eS).hom ≫ (eInv.hom ≫ φP) := by
      dsimp only [eSrc, Iso.trans_hom]
      simp only [Category.assoc]
    have heSmap : (sheafCompose JX (forget CommRingCat.{u + 1})).map
        ((qEtM.inverseImageRing.mapIso eS).hom) =
        gm.L.map ((uS.adj.homEquiv (US.obj OSuSet) OSPSet).symm σSSet) :=
      (Stacks.Sheaves.ToposPullback.underlyingRingSheaf_map_pullbackCommRingSheafMap
        JX gm.L eS.hom).trans (congrArg gm.L.map (heS.trans (congrArg
          ((uS.adj.homEquiv (US.obj OSuSet) OSPSet).symm) hσS')))
    exact (congrArg (sheafCompose JX (forget CommRingCat.{u + 1})).map hassoc).trans
      (((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp e123.hom
          ((qEtM.inverseImageRing.mapIso eS).hom ≫ (eInv.hom ≫ φP))).trans
        (hcomp2 he123
          (((sheafCompose JX (forget CommRingCat.{u + 1})).map_comp
              (qEtM.inverseImageRing.mapIso eS).hom (eInv.hom ≫ φP)).trans
            (hcomp2 heSmap heInv))))
  exact hLHS.trans (hset.trans hRHS.symm)

end RingSquareAbs

/-- For a single scheme morphism `q : X ⟶ S` over `B` in a big fppf site containing `B, X, S`,
the universe-lifted Space inverse-image structure map transported along `spaceEtaleToStackToposHom`
is isomorphic to the project small étale inverse-image structure map of `schemeStackMap q`. -/
theorem spaceEtale_ringSquare
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
    let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
    let φSpace := (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).fSharpInverseImage
    let φProj := Sheaf.RingedToposMorphism.structureMap
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))
    ∃ (eSrc : uX.inverseImageRing.obj
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj
            ((Stacks.Sheaves.ToposPushforward.inverseImageCommRingFunctor
                (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom).obj
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
                (Stacks.AlgebraicGeometry.schemeSpace Sobj)).O)) ≅
        (Sheaf.ringedInverseImage
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
            (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).geometric).obj
          (EtaleRing (schemeStack S)))
      (eTgt : uX.inverseImageRing.obj
          (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift Bsite B hSB
            (Stacks.AlgebraicGeometry.schemeSpace Xobj)) ≅
        EtaleRing (schemeStack X)),
      uX.inverseImageRing.map φSpace ≫ eTgt.hom = eSrc.hom ≫ φProj := by
  intro Xobj Sobj qOver qSpace KX uX φSpace φProj
  let KS := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
    (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj
  let JX := etaleTopology (schemeStack X).toSchPseudofunctor
  let JS := etaleTopology (schemeStack S).toSchPseudofunctor
  let uS := spaceEtaleToStackToposHom rS Bsite hSB hSS
  let qEt := inducedEtaleGeometricMorphism
    (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
    (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
  have : PreservesFiniteLimits qEt.L := qEt.preservesFiniteLimits
  have : PreservesFiniteProducts qEt.L := inferInstance
  have := spaceEtaleToStackToposHom_ringCounit_isIso rX Bsite hSB hSX (EtaleRing (schemeStack X))
  have := spaceEtaleToStackToposHom_ringCounit_isIso rS Bsite hSB hSS (EtaleRing (schemeStack S))
  have : PreservesFiniteLimits uX.inverseImage := uX.preservesFiniteLimits
  have : PreservesFiniteProducts uX.inverseImage := inferInstance
  have : PreservesFiniteLimits uS.inverseImage := uS.preservesFiniteLimits
  have : PreservesFiniteProducts uS.inverseImage := inferInstance
  have hset := spaceEtaleToposEta_setSquare q rX rS hr Bsite hSB hSX hSS
  exact ringSquare_abstract KS
    (Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj)
    JS JX
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom.inverseImage
    uX uS qEt
    (spaceEtaleToposEta q rX rS hr Bsite hSB hSX hSS)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj)).O
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj)).O
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).fSharpInverseImage
    (EtaleRing (schemeStack S)) (EtaleRing (schemeStack X))
    (spaceEtaleStructureSheafIso rX Bsite hSB hSX) (spaceEtaleStructureSheafIso rS Bsite hSB hSS)
    (structureSheafRingMap (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))
    hset

/-- The target ring comparison of `spaceEtale_ringSquare`, defined explicitly as the inverse
image ring map of `spaceEtaleStructureSheafIso` followed by the counit of the ring adjunction. -/
noncomputable def spaceEtale_eTgt
    {B X : Scheme.{u}} (rX : X ⟶ B)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) :
    (spaceEtaleToStackToposHom rX Bsite hSB hSX).inverseImageRing.obj
        (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift Bsite B hSB
          (Stacks.AlgebraicGeometry.schemeSpace
            (Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX))) ≅
      EtaleRing (schemeStack X) := by
  have := spaceEtaleToStackToposHom_ringCounit_isIso rX Bsite hSB hSX (EtaleRing (schemeStack X))
  exact (spaceEtaleToStackToposHom rX Bsite hSB hSX).inverseImageRing.mapIso
      (spaceEtaleStructureSheafIso rX Bsite hSB hSX) ≪≫
    asIso ((spaceEtaleToStackToposHom rX Bsite hSB hSX).ringAdjunction.counit.app _)

/-- The ring square of `spaceEtale_ringSquare` for the explicit target comparison
`spaceEtale_eTgt`, together with the characterization of its underlying sheaf-of-sets map
as the adjunct of `spaceEtaleStructureSheafIso`. -/
theorem spaceEtale_ringSquare_eTgt
    {B X S : Scheme.{u}} (q : X ⟶ S) (rX : X ⟶ B) (rS : S ⟶ B) (hr : q ≫ rS = rX)
    (Bsite : Stacks.AlgebraicGeometry.BigFppfSite.{u})
    (hSB : Bsite.Contains B) (hSX : Bsite.Contains X) (hSS : Bsite.Contains S) :
    let Xobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSX rX
    let Sobj := Stacks.AlgebraicGeometry.siteObject Bsite B hSB hSS rS
    let qOver : Xobj ⟶ Sobj := Over.homMk (ObjectProperty.homMk q) (congrArg ObjectProperty.homMk hr)
    let qSpace := Stacks.AlgebraicGeometry.schemeSpaceMap qOver
    let KX := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj).obj
    let JX := etaleTopology (schemeStack X).toSchPseudofunctor
    let uX := spaceEtaleToStackToposHom rX Bsite hSB hSX
    let φSpace := (Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).map
      (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).fSharpInverseImage
    let φProj := Sheaf.RingedToposMorphism.structureMap
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))
    ∃ (eSrc : uX.inverseImageRing.obj
          ((Stacks.AlgebraicGeometry.SheafOfModules.sheafULift.{u, u + 1, u} KX).obj
            ((Stacks.Sheaves.ToposPushforward.inverseImageCommRingFunctor
                (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom).obj
              (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
                (Stacks.AlgebraicGeometry.schemeSpace Sobj)).O)) ≅
        (Sheaf.ringedInverseImage
          (inducedEtaleRingedToposMorphism
            (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
            (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)).geometric).obj
          (EtaleRing (schemeStack S))),
      uX.inverseImageRing.map φSpace ≫ (spaceEtale_eTgt rX Bsite hSB hSX).hom =
        eSrc.hom ≫ φProj ∧
      (sheafCompose JX (forget CommRingCat.{u + 1})).map (spaceEtale_eTgt rX Bsite hSB hSX).hom =
        (uX.adj.homEquiv
          ((sheafCompose KX (forget CommRingCat.{u + 1})).obj
            (Stacks.AlgebraicGeometry.Space.smallEtaleStructureSheafULift Bsite B hSB
              (Stacks.AlgebraicGeometry.schemeSpace Xobj)))
          ((sheafCompose JX (forget CommRingCat.{u + 1})).obj (EtaleRing (schemeStack X)))).symm
          ((sheafCompose KX (forget CommRingCat.{u + 1})).map
            (spaceEtaleStructureSheafIso rX Bsite hSB hSX).hom) := by
  intro Xobj Sobj qOver qSpace KX JX uX φSpace φProj
  let KS := Stacks.AlgebraicGeometry.Space.SmallEtale.topology Bsite B hSB
    (Stacks.AlgebraicGeometry.schemeSpace Sobj).obj
  let JS := etaleTopology (schemeStack S).toSchPseudofunctor
  let uS := spaceEtaleToStackToposHom rS Bsite hSB hSS
  let qEt := inducedEtaleGeometricMorphism
    (HodgeAtoms.schemeStackMap q : StackInGroupoids.Hom (schemeStack X) (schemeStack S))
    (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X)
  have := spaceEtaleToStackToposHom_ringCounit_isIso rX Bsite hSB hSX (EtaleRing (schemeStack X))
  have := spaceEtaleToStackToposHom_ringCounit_isIso rS Bsite hSB hSS (EtaleRing (schemeStack S))
  have hset := spaceEtaleToposEta_setSquare q rX rS hr Bsite hSB hSX hSS
  obtain ⟨eSrc, hsq⟩ := ringSquare_abstract_eTgt KS KX JS JX
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).toToposHom.inverseImage
    uX uS qEt
    (spaceEtaleToposEta q rX rS hr Bsite hSB hSX hSS)
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Sobj)).O
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedTopos Bsite B hSB
      (Stacks.AlgebraicGeometry.schemeSpace Xobj)).O
    (Stacks.AlgebraicGeometry.Space.smallEtaleRingedToposHom Bsite B hSB qSpace).fSharpInverseImage
    (EtaleRing (schemeStack S)) (EtaleRing (schemeStack X))
    (spaceEtaleStructureSheafIso rX Bsite hSB hSX)
    (spaceEtaleStructureSheafIso rS Bsite hSB hSS)
    (structureSheafRingMap (HodgeAtoms.schemeStackMap q)
      (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford X))
    hset
  exact ⟨eSrc, hsq, forget_map_counitIsoComp KX JX uX _ _
    (spaceEtaleStructureSheafIso rX Bsite hSB hSX)⟩

end HodgeAtoms.Stack
