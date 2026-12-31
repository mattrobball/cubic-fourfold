module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_ring
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

/-- Transport a general-base toric variety over `Spec ℂ` to `HodgeAtoms.ToricVariety` along the
canonical isomorphism between `TauCeti.SplitTorus.groupScheme ℂ (Fin r)` and
`HodgeAtoms.splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift (Fin r))`. -/
@[blueprint "toric_variety_over_to_complex"]
noncomputable def HodgeAtoms.ToricVarietyOver.toComplex
    (X : HodgeAtoms.ToricVarietyOver (Spec (CommRingCat.of ℂ))) :
    HodgeAtoms.ToricVariety := by
  let f : (ULift.{0} (Fin X.rank) → ℤ) ≃ₗ[ℤ] (Fin X.rank → ℤ) :=
    LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift.symm
  let eULift : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ≅
      TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin X.rank)) :=
    { hom := TauCeti.SplitTorus.ofLinearMap ℂ f.toLinearMap
      inv := TauCeti.SplitTorus.ofLinearMap ℂ f.symm.toLinearMap
      hom_inv_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id]
      inv_hom_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp, LinearEquiv.comp_coe,
          LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap,
          TauCeti.SplitTorus.ofLinearMap_id] }
  let e : TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank) ≅
      HodgeAtoms.splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin X.rank)) :=
    eULift ≪≫ (HodgeAtoms.splitTorusOverSpecIso ℂ (ULift.{0} (Fin X.rank))).symm
  let eX : (TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X ≅
      (HodgeAtoms.splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin X.rank))).X :=
    (Grp.forget _).mapIso e
  haveI : IsMonHom eX.hom :=
    show IsMonHom e.hom.hom.hom from inferInstance
  letI : ModObj
      ((HodgeAtoms.splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin X.rank))).X)
      X.X := X.action
  refine
    { rank := X.rank
      X := X.X
      integral := X.integral
      separated := X.separated
      locallyOfFiniteType := X.locallyOfFiniteType
      quasiCompact := X.quasiCompact
      normal_local_ring := X.normal.isIntegrallyClosed_stalk
      embedding := eX.hom ≫ X.embedding
      embedding_isOpenImmersion := ?_
      embedding_dense := ?_
      action := Mod.scalarRestriction eX.hom X.X
      action_extends_multiplication := ?_ }
  · have : IsIso eX.hom.left :=
      ((Over.forget _).mapIso eX).isIso_hom
    have : IsOpenImmersion X.embedding.left := X.embedding_isOpenImmersion
    change IsOpenImmersion (eX.hom.left ≫ X.embedding.left)
    infer_instance
  · have hsurj : Function.Surjective eX.hom.left.base := by
      intro y
      refine ⟨eX.inv.left.base y, ?_⟩
      have h : eX.inv.left ≫ eX.hom.left = 𝟙 _ := by simp
      exact congrArg (fun k : Scheme.Hom _ _ => k.base y) h
    change DenseRange (X.embedding.left.base ∘ eX.hom.left.base)
    exact X.embedding_dense.comp hsurj.denseRange X.embedding.left.base.hom.continuous
  · change ((TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X ◁ (eX.hom ≫ X.embedding)) ≫
        (eX.hom ▷ X.X) ≫ X.action.smul =
      μ[(TauCeti.SplitTorus.groupScheme ℂ (Fin X.rank)).X] ≫ eX.hom ≫ X.embedding
    rw [whiskerLeft_comp, Category.assoc, whisker_exchange_assoc,
      X.action_extends_multiplication, ← Category.assoc, ← tensorHom_def',
      IsMonHom.mul_hom_assoc]
