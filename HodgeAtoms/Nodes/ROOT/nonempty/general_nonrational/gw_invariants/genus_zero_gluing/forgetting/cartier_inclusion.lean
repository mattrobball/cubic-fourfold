module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Associator

public section

open CategoryTheory TauCeti.AlgebraicGeometry MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

universe u

/-- For a Deligne–Mumford stack `X`, invertible sheaves of modules `P` and `N` on its
étale site, and a monomorphism `f : P ⟶ N`, the induced map
`P ⊗ N∨ ⟶ O_X` given by `f ⊗ id` followed by evaluation is a monomorphism. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_inclusion_of_mono"]
theorem forgettingCartier_inclusion_of_mono
    {X : StackInGroupoids.{u}} (_hX : IsDeligneMumford X)
    (P N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    [TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) P]
    [TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N]
    (f : P ⟶ N) [Mono f] :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let S := TauCeti.SheafOfModules.ringCatSheaf R
    let bridge (M N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S) :
        TauCeti.SheafOfModules.tensorProduct R M N ≅ M ⊗ N :=
      TauCeti.SheafOfModules.tensorProductIso R M N ≪≫
        (SheafOfModules.tensorUnderlyingIso M N).symm
    let eEvalN : N ⊗ N.dual ≅ SheafOfModules.unit S :=
      letI : IsIso ((ihom.ev N).app (SheafOfModules.unit S)) :=
        SheafOfModules.isIso_evaluation_dual_of_isInvertible.{u + 1} (R := R) N
      asIso ((ihom.ev N).app (SheafOfModules.unit S))
    Mono ((bridge P N.dual).hom ≫ (f ▷ N.dual) ≫ eEvalN.hom) := by
  dsimp only
  let R := structureSheafCommRing X.toSchPseudofunctor
  let S := TauCeti.SheafOfModules.ringCatSheaf R
  let unitC : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S := SheafOfModules.unit S
  let bridge (M N : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S) :
      TauCeti.SheafOfModules.tensorProduct R M N ≅ M ⊗ N :=
    TauCeti.SheafOfModules.tensorProductIso R M N ≪≫
      (SheafOfModules.tensorUnderlyingIso M N).symm
  have hEvalN : IsIso ((ihom.ev N).app (SheafOfModules.unit S)) :=
    SheafOfModules.isIso_evaluation_dual_of_isInvertible.{u + 1} (R := R) N
  let eEvalN : N ⊗ N.dual ≅ unitC :=
    asIso ((ihom.ev N).app unitC)
  let eN : N.dual ⊗ N ≅ unitC :=
    β_ N.dual N ≪≫ eEvalN
  have hconj : ∀ {X Y : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S}
      (g : X ⟶ Y) {A : SheafOfModules.{u + 1, u + 1, u + 1, u + 1} S}
      (e : A ≅ unitC),
      (g ▷ A) ≫ (whiskerLeftIso Y e ≪≫ ρ_ Y).hom =
        (whiskerLeftIso X e ≪≫ ρ_ X).hom ≫ g := by
    intro X Y g A e
    change (g ▷ A) ≫ ((Y ◁ e.hom) ≫ (ρ_ Y).hom) =
      ((X ◁ e.hom) ≫ (ρ_ X).hom) ≫ g
    have hnat : (g ▷ A) ≫ (Y ◁ e.hom) = (X ◁ e.hom) ≫ (g ▷ unitC) := by
      rw [← tensorHom_id g A, ← id_tensorHom Y e.hom, ← id_tensorHom X e.hom,
        ← tensorHom_id g unitC]
      simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have hru : (g ▷ unitC) ≫ (ρ_ Y).hom = (ρ_ X).hom ≫ g := by
      simpa only [unitC, S, TauCeti.SheafOfModules.tensorUnit_eq] using rightUnitor_naturality g
    calc
      (g ▷ A) ≫ ((Y ◁ e.hom) ≫ (ρ_ Y).hom)
          = ((g ▷ A) ≫ (Y ◁ e.hom)) ≫ (ρ_ Y).hom := by rw [Category.assoc]
      _ = ((X ◁ e.hom) ≫ (g ▷ unitC)) ≫ (ρ_ Y).hom := by rw [hnat]
      _ = (X ◁ e.hom) ≫ ((g ▷ unitC) ≫ (ρ_ Y).hom) := by rw [Category.assoc]
      _ = (X ◁ e.hom) ≫ ((ρ_ X).hom ≫ g) := by rw [hru]
      _ = ((X ◁ e.hom) ≫ (ρ_ X).hom) ≫ g := by rw [Category.assoc]
  have hmono_f : Mono (f ▷ (N.dual ⊗ N)) := by
    let v : N ⊗ (N.dual ⊗ N) ≅ N := whiskerLeftIso N eN ≪≫ ρ_ N
    let u : P ⊗ (N.dual ⊗ N) ≅ P := whiskerLeftIso P eN ≪≫ ρ_ P
    have hf : (f ▷ (N.dual ⊗ N)) ≫ v.hom = u.hom ≫ f := hconj f eN
    have hmono_uf : Mono (u.hom ≫ f) := inferInstance
    haveI : Mono ((f ▷ (N.dual ⊗ N)) ≫ v.hom) := by
      rw [hf]
      exact hmono_uf
    have hEq : ((f ▷ (N.dual ⊗ N)) ≫ v.hom) ≫ v.inv = f ▷ (N.dual ⊗ N) := by
      rw [Category.assoc, v.hom_inv_id, Category.comp_id]
    rw [← hEq]
    infer_instance
  have hmono1 : Mono ((f ▷ N.dual) ▷ N) := by
    rw [whiskerRight_tensor_symm f N.dual N]
    infer_instance
  have hMonoTensor : Mono (f ▷ N.dual) := by
    refine ⟨fun {Z} a b hab => ?_⟩
    have h1 : (a ▷ N) ≫ ((f ▷ N.dual) ▷ N) =
        (b ▷ N) ≫ ((f ▷ N.dual) ▷ N) := by
      have := congrArg (fun t => t ▷ N) hab
      simpa only [comp_whiskerRight] using this
    haveI : Mono ((f ▷ N.dual) ▷ N) := hmono1
    have h2 : a ▷ N = b ▷ N := Mono.right_cancellation (a ▷ N) (b ▷ N) h1
    have h4 : a ▷ (N ⊗ N.dual) = b ▷ (N ⊗ N.dual) := by
      have h3 : ((a ▷ N) ▷ N.dual) = ((b ▷ N) ▷ N.dual) := by rw [h2]
      rw [whiskerRight_tensor_symm a N N.dual,
          whiskerRight_tensor_symm b N N.dual] at h3
      have h5 := congrArg (fun t => (α_ Z N N.dual).inv ≫ t ≫
        (α_ (P ⊗ N.dual) N N.dual).hom) h3
      simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc,
        Category.id_comp, Category.comp_id] using h5
    let w : Z ⊗ (N ⊗ N.dual) ≅ Z := whiskerLeftIso Z eEvalN ≪≫ ρ_ Z
    have hconja : w.hom ≫ a =
        (a ▷ (N ⊗ N.dual)) ≫ (whiskerLeftIso (P ⊗ N.dual) eEvalN ≪≫
          ρ_ (P ⊗ N.dual)).hom := (hconj a eEvalN).symm
    have hconjb : (b ▷ (N ⊗ N.dual)) ≫ (whiskerLeftIso (P ⊗ N.dual) eEvalN ≪≫
          ρ_ (P ⊗ N.dual)).hom = w.hom ≫ b := hconj b eEvalN
    have h6 : w.hom ≫ a = w.hom ≫ b := by
      calc
        w.hom ≫ a
            = (a ▷ (N ⊗ N.dual)) ≫ (whiskerLeftIso (P ⊗ N.dual) eEvalN ≪≫
                ρ_ (P ⊗ N.dual)).hom := hconja
        _ = (b ▷ (N ⊗ N.dual)) ≫ (whiskerLeftIso (P ⊗ N.dual) eEvalN ≪≫
                ρ_ (P ⊗ N.dual)).hom := by rw [h4]
        _ = w.hom ≫ b := hconjb
    have := congrArg (fun t => w.inv ≫ t) h6
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using this
  change Mono ((bridge P N.dual).hom ≫ (f ▷ N.dual) ≫ eEvalN.hom)
  haveI : Mono (f ▷ N.dual) := hMonoTensor
  infer_instance

end HodgeAtoms.Stack
