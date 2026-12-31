module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.Data.Fintype.Order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_section_data_descent
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import TauCeti.CategoryTheory.Bicategory.FunctorBicategory.Precomposition
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Section transport between a base pseudofunctor and its slice extension: an indexed family
of strong transformations over the hom-universe lift transports through a fibrewise
equivalence to the absolute target, under slice-inclusion and compatibility hypotheses. -/
@[blueprint "marked_sections_absolute_section_data"]
theorem markedSectionsAbsoluteSectionData
    (S : Scheme.{0})
    (M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (U₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1})
    (p₀ : U₀ ⟶ M₀.comp catULift.{1})
    (J : Type) (s : J → (M₀.comp catULift.{1} ⟶ U₀))
    (hsect : ∀ j : J, Nonempty (s j ≫ p₀ ≅ 𝟙 (M₀.comp catULift.{1}))) :
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let lift : Cat.{0, 1} ⥤ᵖ Cat.{1, 1} := catULift.{1}
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    ∀ (M U : StackInGroupoids.{0})
        (hMabs : M.toSchPseudofunctor = Mabs)
        (π : StackInGroupoids.Hom U M)
        (iM : M₀ ⟶ abs.comp Mabs)
        (jM : M₀.comp lift ⟶ abs.comp (Mabs.comp lift))
        (iU : U₀ ⟶ abs.comp (sliceExtension U₀))
        (eU : sliceExtension U₀ ⟶ U.toSchPseudofunctor.comp catULift.{1}),
      (let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
       let πAbs : U.toSchPseudofunctor ⟶ Mabs :=
         cast (congrArg (fun W => U.toSchPseudofunctor ⟶ W) hMabs) π'
       let lifted := liftStrongTrans.{1} iM
       let jU := iU ≫ abs.whiskerLeft eU
       IsSliceInclusion.{1, 0, 0, 1} M₀ iM ∧ IsSliceInclusion.{1, 0, 1, 1} U₀ iU ∧
       (∃ eM : ∀ T, jM.app T ≅ lifted.app T,
         ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
           (M₀.comp lift).map f ◁ (eM b).hom ≫ (lifted.naturality f).hom =
             (jM.naturality f).hom ≫ (eM a).hom ▷ (abs.comp (Mabs.comp lift)).map f) ∧
       (∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
       Nonempty (jU ≫ abs.whiskerLeft (liftStrongTrans.{1} πAbs) ≅ p₀ ≫ jM)) →
      ∃ (σ : J → StackInGroupoids.Hom M U),
        let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
        let σ' : J → (M.toSchPseudofunctor ⟶ U.toSchPseudofunctor) := σ
        let σAbs : J → (Mabs ⟶ U.toSchPseudofunctor) :=
          fun j => cast (congrArg (fun W => W ⟶ U.toSchPseudofunctor) hMabs) (σ' j)
        let lifted := liftStrongTrans.{1} iM
        let jU := iU ≫ abs.whiskerLeft eU
        ∀ j : J,
          Nonempty (jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (σAbs j)) ≅
            s j ≫ jU) ∧
          Nonempty (σ' j ≫ π' ≅ 𝟙 M.toSchPseudofunctor) := by
  intro Mabs _lift abs M U hMabs π iM jM iU eU h
  obtain ⟨hiM, hiU, heM, heU, hsquare⟩ := h
  obtain ⟨eM, heMnat⟩ := heM
  obtain ⟨hsq⟩ := hsquare
  -- Transport lemmas along `hMabs`, from muse-1216-znvq (f816dbb6c2cd, lines 75-140).
  have transportIso : ∀ {W W' : SchPseudofunctor.{0}} (e : W = W')
      {α α' : W.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}}
      (θ : α ≅ α'),
      cast (congrArg (fun X : SchPseudofunctor.{0} =>
        X.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}) e) α ≅
        cast (congrArg (fun X : SchPseudofunctor.{0} =>
          X.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}) e) α' := by
    intro W W' e α α' θ
    cases e
    exact θ
  have transportComp : ∀ {W W' : SchPseudofunctor.{0}} (e : W = W')
      (α : W.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1})
      (β : U.toSchPseudofunctor ⟶ W) (β' : U.toSchPseudofunctor ⟶ W'),
      cast (congrArg (fun X : SchPseudofunctor.{0} => U.toSchPseudofunctor ⟶ X) e) β = β' →
      Nonempty (α ≫ liftStrongTrans.{1} β ≅ 𝟙 (W.comp catULift.{1})) →
      Nonempty ((cast (congrArg (fun X : SchPseudofunctor.{0} =>
          X.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}) e) α) ≫
        liftStrongTrans.{1} β' ≅ 𝟙 (W'.comp catULift.{1})) := by
    intro W W' e α β β' hβ hα
    cases e
    cases hβ
    exact hα
  have transportLift : ∀ {W W' : SchPseudofunctor.{0}} (e : W = W')
      (σ : W ⟶ U.toSchPseudofunctor),
      liftStrongTrans.{1}
          (cast (congrArg (fun X : SchPseudofunctor.{0} => X ⟶ U.toSchPseudofunctor) e) σ) =
        cast (congrArg (fun X : SchPseudofunctor.{0} =>
          X.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}) e)
          (liftStrongTrans.{1} σ) := by
    intro W W' e σ
    cases e
    rfl
  have transportCastCastU : ∀ {W W' : SchPseudofunctor.{0}} (e : W = W')
      (β : U.toSchPseudofunctor ⟶ W),
      cast (congrArg (fun X : SchPseudofunctor.{0} => U.toSchPseudofunctor ⟶ X) e.symm)
          (cast (congrArg (fun X : SchPseudofunctor.{0} => U.toSchPseudofunctor ⟶ X) e) β) =
        β := by
    intro W W' e β
    cases e
    rfl
  have transportCastCastF : ∀ {W W' : SchPseudofunctor.{0}} (e : W = W')
      (α : W'.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}),
      cast (congrArg (fun X : SchPseudofunctor.{0} =>
          X.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}) e)
          (cast (congrArg (fun X : SchPseudofunctor.{0} =>
            X.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}) e.symm) α) =
        α := by
    intro W W' e α
    cases e
    rfl
  have whiskIso : ∀ {P₁ P₂ : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{1, 1}} {η θ : P₁ ⟶ P₂}
      (e : η ≅ θ), abs.whiskerLeft η ≅ abs.whiskerLeft θ :=
    fun e => ⟨abs.whiskerLeft₂ e.hom, abs.whiskerLeft₂ e.inv,
      by rw [← Pseudofunctor.whiskerLeft₂_comp, Iso.hom_inv_id,
        Pseudofunctor.whiskerLeft₂_id],
      by rw [← Pseudofunctor.whiskerLeft₂_comp, Iso.inv_hom_id,
        Pseudofunctor.whiskerLeft₂_id]⟩
  let πAbs : U.toSchPseudofunctor ⟶ Mabs :=
    cast (congrArg (fun W => U.toSchPseudofunctor ⟶ W) hMabs) π
  have hUG : ∀ T : Scheme.{0}ᵒᵖ,
      IsGroupoid ((U.toSchPseudofunctor.comp catULift.{1}).obj ⟨T⟩) := fun T => by
    have : IsGroupoid (U.toSchPseudofunctor.obj ⟨T⟩) := U.isGroupoid T.unop
    exact isGroupoid_of_reflects_iso
      (ULiftHom.equiv (C := U.toSchPseudofunctor.obj ⟨T⟩)).inverse
  have key1 : ∀ j : J, ∃ τ : (sliceExtension M₀).comp catULift.{1} ⟶
        U.toSchPseudofunctor.comp catULift.{1},
      Nonempty (jM ≫ abs.whiskerLeft τ ≅ s j ≫ (iU ≫ abs.whiskerLeft eU)) ∧
      Nonempty (τ ≫ liftStrongTrans.{1} πAbs ≅
        𝟙 ((sliceExtension M₀).comp catULift.{1})) := by
    intro j
    obtain ⟨τ, ⟨hτ⟩⟩ := exists_extension_of_liftedSliceInclusion hUG hiM jM eM heMnat
      (s j ≫ (iU ≫ abs.whiskerLeft eU))
    refine ⟨τ, ⟨hτ⟩, iso_of_liftedSliceInclusion_restriction hiM jM eM heMnat ⟨?_⟩⟩
    calc jM ≫ abs.whiskerLeft (τ ≫ liftStrongTrans.{1} πAbs)
        ≅ jM ≫ (abs.whiskerLeft τ ≫ abs.whiskerLeft (liftStrongTrans.{1} πAbs)) :=
          Bicategory.whiskerLeftIso jM (abs.whiskerLeftComp _ _)
      _ ≅ (jM ≫ abs.whiskerLeft τ) ≫ abs.whiskerLeft (liftStrongTrans.{1} πAbs) :=
          (Bicategory.associator _ _ _).symm
      _ ≅ (s j ≫ (iU ≫ abs.whiskerLeft eU)) ≫ abs.whiskerLeft (liftStrongTrans.{1} πAbs) :=
          Bicategory.whiskerRightIso hτ _
      _ ≅ s j ≫ ((iU ≫ abs.whiskerLeft eU) ≫ abs.whiskerLeft (liftStrongTrans.{1} πAbs)) :=
          Bicategory.associator _ _ _
      _ ≅ s j ≫ (p₀ ≫ jM) := Bicategory.whiskerLeftIso (s j) hsq
      _ ≅ (s j ≫ p₀) ≫ jM := (Bicategory.associator _ _ _).symm
      _ ≅ 𝟙 (M₀.comp catULift.{1}) ≫ jM := Bicategory.whiskerRightIso (hsect j).some _
      _ ≅ jM := Bicategory.leftUnitor _
      _ ≅ jM ≫ 𝟙 _ := (Bicategory.rightUnitor _).symm
      _ ≅ jM ≫ abs.whiskerLeft (𝟙 ((sliceExtension M₀).comp catULift.{1})) :=
          Bicategory.whiskerLeftIso jM (abs.whiskerLeftId _).symm
  have key : ∀ j : J, ∃ σj : StackInGroupoids.Hom M U,
      Nonempty ((σj : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor) ≫ π ≅
        𝟙 M.toSchPseudofunctor) ∧
      Nonempty (jM ≫ abs.whiskerLeft (liftStrongTrans.{1}
        (cast (congrArg (fun W => W ⟶ U.toSchPseudofunctor) hMabs)
          (σj : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor))) ≅
        s j ≫ (iU ≫ abs.whiskerLeft eU)) := by
    intro j
    obtain ⟨τj, hτj1, hτj2⟩ := key1 j
    obtain ⟨hτj1⟩ := hτj1
    obtain ⟨hτj2⟩ := hτj2
    let τM : M.toSchPseudofunctor.comp catULift.{1} ⟶
        U.toSchPseudofunctor.comp catULift.{1} :=
      cast (congrArg (fun X : SchPseudofunctor.{0} =>
        X.comp catULift.{1} ⟶ U.toSchPseudofunctor.comp catULift.{1}) hMabs.symm) τj
    have hτM : Nonempty (τM ≫ liftStrongTrans.{1} π ≅
        𝟙 (M.toSchPseudofunctor.comp catULift.{1})) :=
      transportComp hMabs.symm τj πAbs π (transportCastCastU hMabs π) ⟨hτj2⟩
    obtain ⟨σj, hliftσ, hσπ⟩ :=
      markedSectionsAbsoluteSectionDataDescent M U π τM hτM
    refine ⟨σj, hσπ, ⟨?_⟩⟩
    have hliftAbs : liftStrongTrans.{1}
          (cast (congrArg (fun W => W ⟶ U.toSchPseudofunctor) hMabs)
            (σj : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor)) ≅ τj :=
      (eqToIso (transportLift hMabs
        (σj : M.toSchPseudofunctor ⟶ U.toSchPseudofunctor))) ≪≫
      (transportIso hMabs hliftσ.some) ≪≫
      (eqToIso (transportCastCastF hMabs τj))
    exact (Bicategory.whiskerLeftIso jM (whiskIso hliftAbs)) ≪≫ hτj1
  choose σs hσπ hkey1 using key
  refine ⟨σs, fun j => ⟨hkey1 j, hσπ j⟩⟩

end HodgeAtoms.Stack
