module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightProjectorSplitting
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.dmSmallHasCoproducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Products

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum

namespace HodgeAtoms

universe u v

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option quotPrecheck false in
local notation "Dsm" X:max => DerivedCategory (DifferentialStackModules X)

set_option quotPrecheck false in
local notation "Weights" r:max => TauCeti.SplitTorus.characterGroup (Fin r)

/-- For a weight decomposition of an object of a derived category indexed by the character group
of the rank-one split torus, the map from the binary biproduct of the trivial-character summand
and the coproduct of the nontrivial-character summands to the object is an isomorphism, once the
full family of weight inclusions induces a direct sum isomorphism. -/
theorem isIso_biprodDesc_one_movingIncl {X : StackInGroupoids.{u}}
    (hY : IsDeligneMumford X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (projector : TauCeti.SplitTorus.characterGroup (Fin 1) → (K ⟶ K))
    (W : SplitTorusWeightProjectorSplitting 1 hY K projector) :
    letI := dmSmallHasCoproducts X
    letI : HasBinaryBiproduct (W.summand 1) W.movingCoproduct.cocone.pt :=
      HasBinaryBiproduct.of_hasBinaryCoproduct _ _
    IsIso (biprod.desc (W.split 1).i W.movingIncl) := by
  letI := dmSmallHasCoproducts X
  letI : HasBinaryBiproduct (W.summand 1) W.movingCoproduct.cocone.pt :=
    HasBinaryBiproduct.of_hasBinaryCoproduct _ _
  classical
  let β := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin 1))
  let f : β → DerivedCategory.{u + 1} (DifferentialStackModules X) :=
    fun χ => W.summand χ.down
  let movingIdx := ULift.{u + 1}
    {χ : TauCeti.SplitTorus.characterGroup (Fin 1) // χ ≠ 1}
  let movingFamily : movingIdx → DerivedCategory.{u + 1} (DifferentialStackModules X) :=
    fun χ => W.summand χ.down.1
  let L : (∐ f) ⟶ K :=
    Sigma.desc (f := f) (fun χ : β => (W.split χ.down).i)
  have hL : IsIso L := W.directSum_isIso
  let u : (∐ f) ⟶ W.summand 1 ⊞ W.movingCoproduct.cocone.pt :=
    Sigma.desc (f := f) (fun χ : β =>
      if hχ : χ.down = 1 then
        eqToHom (congrArg W.summand hχ) ≫ biprod.inl
      else
        W.movingCoproduct.cocone.ι.app ⟨⟨⟨χ.down, hχ⟩⟩⟩ ≫ biprod.inr)
  let movingCocone : Cocone (Discrete.functor movingFamily) :=
    Cofan.mk (f := movingFamily) (∐ f) (fun χ : movingIdx => Sigma.ι f ⟨χ.down.1⟩)
  let movingMap : W.movingCoproduct.cocone.pt ⟶ (∐ f) :=
    W.movingCoproduct.isColimit.desc movingCocone
  let v : W.summand 1 ⊞ W.movingCoproduct.cocone.pt ⟶ (∐ f) :=
    biprod.desc (Sigma.ι f (⟨(1 : TauCeti.SplitTorus.characterGroup (Fin 1))⟩ : β))
      movingMap
  have hinlv :
      biprod.inl ≫ v = Sigma.ι f
        (⟨(1 : TauCeti.SplitTorus.characterGroup (Fin 1))⟩ : β) := by
    simp only [v, biprod.inl_desc]
  have hinrv : biprod.inr ≫ v = movingMap := by
    simp only [v, biprod.inr_desc]
  have hfac (χ : movingIdx) :
      W.movingCoproduct.cocone.ι.app ⟨χ⟩ ≫ movingMap =
        Sigma.ι f ⟨χ.down.1⟩ := by
    simp only [movingMap]
    rw [W.movingCoproduct.isColimit.fac movingCocone ⟨χ⟩]
    rfl
  have h_uv : u ≫ v = 𝟙 (∐ f) := by
    refine Sigma.hom_ext (f := f) (g₁ := u ≫ v) (g₂ := 𝟙 (∐ f)) ?_
    intro χ
    rw [Category.comp_id, ← Category.assoc]
    simp only [u, Sigma.ι_comp_desc]
    rcases χ with ⟨c⟩
    by_cases h : c = 1
    · rw [dite_eq_left h]
      rw [Category.assoc, hinlv]
      refine Sigma.eqToHom_comp_ι f ?_
      rw [h]
    · rw [dite_eq_right h]
      rw [Category.assoc]
      simp only [v, biprod.inr_desc]
      exact hfac ⟨⟨c, h⟩⟩
  have h_vu : v ≫ u = 𝟙 (W.summand 1 ⊞ W.movingCoproduct.cocone.pt) := by
    apply biprod.hom_ext'
    · rw [Category.comp_id, ← Category.assoc, hinlv]
      simp only [u, Sigma.ι_comp_desc]
      rw [dite_eq_left trivial]
      simp only [eqToHom_refl, Category.id_comp]
    · rw [Category.comp_id, ← Category.assoc, hinrv]
      apply W.movingCoproduct.isColimit.hom_ext
      intro j
      rcases j with ⟨⟨⟨c, hc⟩⟩⟩
      rw [← Category.assoc]
      rw [show W.movingCoproduct.cocone.ι.app ⟨⟨⟨c, hc⟩⟩⟩ ≫ movingMap =
          Sigma.ι f ⟨c⟩ from hfac ⟨⟨c, hc⟩⟩]
      simp only [u, Sigma.ι_comp_desc]
      rw [dite_eq_right hc]
      rfl
  have hvL : v ≫ L = biprod.desc (W.split 1).i W.movingIncl := by
    apply biprod.hom_ext'
    · rw [← Category.assoc, hinlv]
      simp only [L, Sigma.ι_comp_desc, biprod.inl_desc]
    · rw [← Category.assoc, hinrv]
      simp only [biprod.inr_desc]
      apply W.movingCoproduct.isColimit.hom_ext
      intro j
      rcases j with ⟨⟨⟨c, hc⟩⟩⟩
      rw [← Category.assoc]
      rw [show W.movingCoproduct.cocone.ι.app ⟨⟨⟨c, hc⟩⟩⟩ ≫ movingMap =
          Sigma.ι f ⟨c⟩ from hfac ⟨⟨c, hc⟩⟩]
      rw [show Sigma.ι f ⟨c⟩ ≫ L = (W.split c).i from by
        simp only [L, Sigma.ι_comp_desc]]
      exact (W.movingι_incl ⟨⟨c, hc⟩⟩).symm
  haveI hIv : IsIso v := ⟨⟨u, h_vu, h_uv⟩⟩
  haveI hIL : IsIso L := hL
  rw [← hvL]
  infer_instance

/-- For a weight-summand decomposition of a complex `K` in the small étale derived category of
modules on a Deligne–Mumford stack, the sum of the inclusion of the weight-zero summand and the
inclusion of the moving summand is an isomorphism. -/
theorem splitTorusWeightSummands_biprod_desc_isIso {S : Scheme.{u}}
    {F : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)}
    {hF : IsDeligneMumford (StackOver.ofSlice F.val F.property.1 F.property.2).X}
    {K : Dsm (StackOver.ofSlice F.val F.property.1 F.property.2).X}
    {δ : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin 1))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin 1))) F) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin 1)))
        ⟨(StackOver.ofSlice F.val F.property.1 F.property.2).X,
         (StackOver.ofSlice F.val F.property.1 F.property.2).toBase⟩ hF)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin 1))).X
        ⟨(StackOver.ofSlice F.val F.property.1 F.property.2).X,
         (StackOver.ofSlice F.val F.property.1 F.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin 1)))
        ⟨(StackOver.ofSlice F.val F.property.1 F.property.2).X,
         (StackOver.ofSlice F.val F.property.1 F.property.2).toBase⟩ hF)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin 1))).X)
        (StackOver.ofSlice F.val F.property.1 F.property.2).toBase))}
    (W : SplitTorusWeightSummandsObjData 1 F hF K δ) :
    IsIso (biprod.desc (W.split 1).i W.movingIncl) := by
  let X := (StackOver.ofSlice F.val F.property.1 F.property.2).X
  letI : HasCoproducts.{u + 1} (Dsm X) := dmSmallHasCoproducts X
  let index := ULift.{u + 1} (Weights 1)
  let full : index → Dsm X := fun χ => W.summand χ.down
  let L : (∐ full) ⟶ K :=
    Limits.Sigma.desc (fun χ : index => (W.split χ.down).i)
  have hL : IsIso L := W.directSum_isIso
  classical
  let movingIndex := ULift.{u + 1} {χ : Weights 1 // χ ≠ 1}
  let movingPt := W.movingCoproduct.cocone.pt
  let movingCocone : Cofan (fun x : movingIndex => W.summand x.down.1) :=
    Cofan.mk (∐ full) (fun x => Limits.Sigma.ι full (ULift.up x.down.1))
  let movingMap : movingPt ⟶ (∐ full) :=
    W.movingCoproduct.isColimit.desc movingCocone
  let u : (∐ full) ⟶ (W.summand 1 ⊞ movingPt) :=
    Limits.Sigma.desc (fun χ : index =>
      if h : χ.down = 1 then
        eqToHom (congrArg W.summand h) ≫ biprod.inl
      else
        W.movingCoproduct.cocone.ι.app (⟨ULift.up ⟨χ.down, h⟩⟩ : Discrete movingIndex) ≫
          biprod.inr)
  let v : (W.summand 1 ⊞ movingPt) ⟶ (∐ full) :=
    biprod.desc (Limits.Sigma.ι full (ULift.up 1)) movingMap
  have hu_v : u ≫ v = 𝟙 (∐ full) := by
    apply Limits.Sigma.hom_ext
    intro χ
    rw [Category.comp_id, ← Category.assoc]
    dsimp only [u]
    rw [Limits.Sigma.ι_comp_desc]
    rcases χ with ⟨c⟩
    by_cases h : c = 1
    · rw [dite_eq_left h]
      dsimp only [v]
      rw [Category.assoc, biprod.inl_desc]
      subst h
      simp
    · rw [dite_eq_right h]
      dsimp only [v]
      rw [Category.assoc, biprod.inr_desc]
      dsimp only [movingMap]
      rw [W.movingCoproduct.isColimit.fac movingCocone ⟨ULift.up ⟨c, h⟩⟩]
      have hleg : movingCocone.ι.app (⟨ULift.up ⟨c, h⟩⟩ : Discrete movingIndex) =
          Limits.Sigma.ι full (ULift.up c) := rfl
      rw [hleg]
  have hv_u : v ≫ u = 𝟙 (W.summand 1 ⊞ movingPt) := by
    apply biprod.hom_ext'
    · rw [Category.comp_id, ← Category.assoc]
      dsimp only [v]
      rw [biprod.inl_desc]
      dsimp only [u]
      rw [Limits.Sigma.ι_comp_desc]
      simp
    · rw [Category.comp_id, ← Category.assoc]
      dsimp only [v]
      rw [biprod.inr_desc]
      apply W.movingCoproduct.isColimit.hom_ext
      intro j
      rcases j with ⟨x⟩
      rcases x with ⟨y⟩
      rcases y with ⟨χ, hχ⟩
      rw [← Category.assoc]
      dsimp only [movingMap]
      rw [W.movingCoproduct.isColimit.fac movingCocone ⟨ULift.up ⟨χ, hχ⟩⟩]
      have hleg : movingCocone.ι.app (⟨ULift.up ⟨χ, hχ⟩⟩ : Discrete movingIndex) =
          Limits.Sigma.ι full (ULift.up χ) := rfl
      rw [hleg]
      dsimp only [u]
      rw [Limits.Sigma.ι_comp_desc]
      simp only [dite_eq_right hχ]
      rfl
  have hvL : v ≫ L = biprod.desc (W.split 1).i W.movingIncl := by
    apply biprod.hom_ext'
    · rw [← Category.assoc]
      dsimp only [v]
      rw [biprod.inl_desc]
      rw [biprod.inl_desc]
      dsimp only [L]
      rw [Limits.Sigma.ι_comp_desc]
    · rw [← Category.assoc]
      dsimp only [v]
      rw [biprod.inr_desc]
      rw [biprod.inr_desc]
      apply W.movingCoproduct.isColimit.hom_ext
      intro j
      rcases j with ⟨x⟩
      rw [← Category.assoc]
      dsimp only [movingMap]
      rw [W.movingCoproduct.isColimit.fac movingCocone ⟨x⟩]
      have hleg : movingCocone.ι.app (⟨x⟩ : Discrete movingIndex) =
          Limits.Sigma.ι full (ULift.up x.down.1) := rfl
      rw [hleg]
      rw [W.movingι_incl x]
      dsimp only [L]
      rw [Limits.Sigma.ι_comp_desc]
  have hv : IsIso v := ⟨⟨u, hv_u, hu_v⟩⟩
  rw [← hvL]
  exact CategoryTheory.IsIso.comp_isIso' hv hL

end HodgeAtoms
