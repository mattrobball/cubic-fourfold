module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_ambient_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
import Mathlib.CategoryTheory.Bicategory.Basic

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The ambient chart construction of `exists_flatAmbientChart`, with the space
representation and its étale presentation exposed, and with the comparison isomorphism
between the source of the étale atlas and the ambient morphism `r : P₁ ⟶ P`. -/
theorem exists_flatAmbientChart_atlas
    {B B' : StackInGroupoids.{u}} {P : Scheme.{u}}
    (toTarget : (schemeStack P).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget)
    (i : StackInGroupoids.Hom B' B)
    {prop : MorphismProperty Scheme.{u}} (baseFlat : IsRepresentableWith (HoldsViaSome prop) i) :
    ∃ (RP : SpaceRep i toTarget) (π : EtalePresentation RP.space),
      let P₁ := π.U
      ∃ (r : P₁ ⟶ P) (_ : prop r)
        (aP : (schemeStack P₁).toSchPseudofunctor ⟶
          TauCeti.Stack.twoFiberProduct.{u + 1, u} toTarget i)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) aP)
        (_ : aP ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} toTarget i ≅
          HodgeAtoms.schemeStackMap r)
        (toTarget' : (schemeStack P₁).toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
        (_ : toTarget' = aP.vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} toTarget i)),
        IsRepresentableWith (HoldsViaSome @Smooth) toTarget' ∧
        r = yoneda.preimage (π.a ≫ RP.toBase) ∧
        aP = ((HodgeAtoms.Stack.ofPresheafHom π.a).vcomp
          RP.bicategoricalEquivalence.hom).vcomp
          (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i toTarget) := by
  obtain ⟨RP, hRP⟩ := baseFlat.2.2 P toTarget
  obtain ⟨π, hflat⟩ := (holdsViaSome_iff_exists _).mp hRP
  let r : π.U ⟶ P := yoneda.preimage (π.a ≫ RP.toBase)
  have hrflat : prop r := hflat
  have hrmap : yoneda.map r = π.a ≫ RP.toBase := yoneda.map_preimage _
  let X0 : (schemeStack π.U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} i toTarget :=
    (HodgeAtoms.Stack.ofPresheafHom π.a).vcomp RP.bicategoricalEquivalence.hom
  have hπet : IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.Stack.ofPresheafHom π.a) :=
    (HodgeAtoms.Stack.etalePresentation_representable π).1
  have hRPet : IsRepresentableWith (HoldsViaSome @Etale)
      RP.bicategoricalEquivalence.hom := by
    refine HodgeAtoms.Stack.isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (fun S => inferInstance) (fun S => inferInstance)
      RP.bicategoricalEquivalence.hom ?_ _ (fun S => inferInstance)
    intro b
    exact CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_app
      RP.bicategoricalEquivalence ⟨b⟩
  have hX0et : IsRepresentableWith (HoldsViaSome @Etale) X0 :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ _ hπet hRPet
  have hX0smooth : IsRepresentableWith (HoldsViaSome @Smooth) X0 := by
    obtain ⟨hF, hG, h⟩ := hX0et
    refine ⟨hF, hG, fun S s => ?_⟩
    obtain ⟨RS, hRS⟩ := h S s
    obtain ⟨πs, hπs⟩ := (holdsViaSome_iff_exists _).mp hRS
    exact ⟨RS, (holdsViaSome_iff_exists _).mpr ⟨πs, inferInstance⟩⟩
  let aP : (schemeStack π.U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} toTarget i :=
    X0.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i toTarget)
  have hswapet : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i toTarget) :=
    HodgeAtoms.Stack.isRepresentableWith_swap_twoFiberProduct i toTarget
      (fun S => inferInstance)
  have haPet : IsRepresentableWith (HoldsViaSome @Etale) aP :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ _ hX0et hswapet
  have haPsmooth : IsRepresentableWith (HoldsViaSome @Smooth) aP := by
    obtain ⟨hF, hG, h⟩ := haPet
    refine ⟨hF, hG, fun S s => ?_⟩
    obtain ⟨RS, hRS⟩ := h S s
    obtain ⟨πs, hπs⟩ := (holdsViaSome_iff_exists _).mp hRS
    exact ⟨RS, (holdsViaSome_iff_exists _).mpr ⟨πs, inferInstance⟩⟩
  let toTarget' : (schemeStack π.U).toSchPseudofunctor ⟶
      B'.toSchPseudofunctor :=
    aP.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} toTarget i)
  have hsndsmooth : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} toTarget i) :=
    HodgeAtoms.Stack.twoFibreProductSnd_isRepresentableWith toTarget i hsmooth
  have htargetsmooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget' :=
    HodgeAtoms.Stack.compositionRepresentableSmooth _ _ haPsmooth hsndsmooth
  -- the comparison of the source of the atlas with the ambient morphism `r`
  let e1 : aP ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} toTarget i ≅
      X0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i toTarget :=
    Bicategory.associator X0 (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i toTarget)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} toTarget i) ≪≫
      Bicategory.whiskerLeftIso X0
        (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} i toTarget)
  let e2 : X0 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i toTarget ≅
      HodgeAtoms.Stack.ofPresheafHom π.a ≫ HodgeAtoms.Stack.ofPresheafHom RP.toBase :=
    Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom π.a)
        RP.bicategoricalEquivalence.hom
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i toTarget) ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom π.a)
        RP.bicategoricalEquivalenceToBase
  let e2b : HodgeAtoms.Stack.ofPresheafHom π.a ≫ HodgeAtoms.Stack.ofPresheafHom RP.toBase ≅
      HodgeAtoms.Stack.ofPresheafHom (π.a ≫ RP.toBase) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        (fun {x₁ x₂} m => by
          cases x₁ with | up x₁ => cases x₂ with | up x₂ =>
          cases x₁ with | mk x₁ => cases x₂ with | mk x₂ =>
          have h := Discrete.eq_of_hom m; subst h; rfl)))
      (fun _ => by apply Cat.Hom₂.ext; ext _; rfl)
  let e3 : HodgeAtoms.Stack.ofPresheafHom (π.a ≫ RP.toBase) ≅
      HodgeAtoms.schemeStackMap r :=
    eqToIso (congrArg (fun α => HodgeAtoms.Stack.ofPresheafHom α) hrmap.symm)
  refine ⟨RP, π, r, hrflat, aP, haPet, e1 ≪≫ e2 ≪≫ e2b ≪≫ e3, toTarget', rfl,
    htargetsmooth, rfl, rfl⟩

end HodgeAtoms.Stack

