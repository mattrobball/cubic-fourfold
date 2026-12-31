module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal
public import Mathlib.CategoryTheory.Elements
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.«def».chow.torus_character_line.elements_equivalence
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_forget
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

/-! # The total category of the quotient of a scheme as a category of elements -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

variable {S : Scheme.{u}} {Tgrp : Grp (Over S)}
variable [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Grp.X Tgrp
local notation "BG" => quotientSlice T (Over.mk (𝟙 S))
local notation "Ω" => sliceExtensionTotalComparison (quotientSlice T (Over.mk (𝟙 S)))

/-- The equivariant map carried by an object of the total category of the quotient of `P`. -/
private def totalEv (P : Over S) [ModObj T P] {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) F)
    (hA : A.action = (schemeActionPoints Tgrp P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (a : StackActionQuotientTotal Tgrp A) :
    (torsorTotalSpace Tgrp).obj a.base ⟶ ({ X := P, mod := inferInstance } : Mod (Over S) T) :=
  ((coherentEquivariantMaps_scheme_equiv Tgrp P A hA
    ((torsorTotalSpace Tgrp).obj a.base)).functor.obj a.fiber).as

omit [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
/-- The equivariant maps of the two ends of a morphism of the total category are compatible. -/
private theorem totalEv_hom (P : Over S) [ModObj T P]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) F)
    (hA : A.action = (schemeActionPoints Tgrp P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {a b : StackActionQuotientTotal Tgrp A} (φ : a ⟶ b) :
    totalEv P A hA a = (torsorTotalSpace Tgrp).map φ.base ≫ totalEv P A hA b :=
  (Discrete.eq_of_hom ((coherentEquivariantMaps_scheme_equiv Tgrp P A hA
    ((torsorTotalSpace Tgrp).obj a.base)).functor.map φ.fiber)).trans
    (coherentEquivariantMaps_scheme_equiv_precomp Tgrp P A hA _ b.fiber)

omit [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
/-- A morphism of torsors compatible with the equivariant maps lifts to the total category. -/
private theorem exists_total_hom (P : Over S) [ModObj T P]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) F)
    (hA : A.action = (schemeActionPoints Tgrp P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    {a b : StackActionQuotientTotal Tgrp A} (k : a.base ⟶ b.base)
    (h : totalEv P A hA a = (torsorTotalSpace Tgrp).map k ≫ totalEv P A hA b) :
    ∃ φ : a ⟶ b, φ.base = k :=
  ⟨⟨k, (coherentEquivariantMaps_scheme_equiv Tgrp P A hA
    ((torsorTotalSpace Tgrp).obj a.base)).functor.preimage (eqToHom (Discrete.ext (h.trans
      (coherentEquivariantMaps_scheme_equiv_precomp Tgrp P A hA _ b.fiber).symm)))⟩, rfl⟩

omit [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
/-- Every torsor with an equivariant map to `P` is an object of the total category. -/
private theorem exists_total_obj (P : Over S) [ModObj T P]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) F)
    (hA : A.action = (schemeActionPoints Tgrp P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (t : (BG).CoGrothendieck)
    (e : (torsorTotalSpace Tgrp).obj t ⟶
      ({ X := P, mod := inferInstance } : Mod (Over S) T)) :
    ∃ (a : StackActionQuotientTotal Tgrp A) (i : a.base ≅ t),
      totalEv P A hA a = (torsorTotalSpace Tgrp).map i.hom ≫ e := by
  let E := coherentEquivariantMaps_scheme_equiv Tgrp P A hA ((torsorTotalSpace Tgrp).obj t)
  refine ⟨⟨t, E.inverse.obj (Discrete.mk e)⟩, Iso.refl t, ?_⟩
  refine (Discrete.eq_of_hom (E.counitIso.app (Discrete.mk e)).hom).trans ?_
  exact ((congrArg (· ≫ e) ((torsorTotalSpace Tgrp).map_id t)).trans (Category.id_comp e)).symm

omit [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom] in
/-- A morphism of the total category is determined by the morphism of torsors. -/
private theorem total_forget_faithful (P : Over S) [ModObj T P]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) F)
    (hA : A.action = (schemeActionPoints Tgrp P ⋙ discreteCat.{u, u + 1}).toPseudofunctor') :
    (Pseudofunctor.CoGrothendieck.forget
      (((torsorTotalSpace Tgrp).op ⋙ coherentEquivariantMapsFunctor Tgrp A).toPseudofunctor.comp
        (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')).Faithful :=
  ⟨fun {a _} _ _ h => Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
    ((coherentEquivariantMaps_scheme_equiv Tgrp P A hA
      ((torsorTotalSpace Tgrp).obj a.base)).functor.map_injective (Subsingleton.elim _ _))⟩

/-- A presheaf on the test objects of `BG` whose elements are the equivariant maps from the total
spaces of the torsors to `P` has the total category of the quotient of `P` as its category of
elements. -/
theorem exists_quotient_elements_equivalence (P : Over S) [ModObj T P]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) X.val)
    (hA : A.action = (schemeActionPoints Tgrp P ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (Sec : (sliceExtension BG).CoGrothendieckᵒᵖ ⥤ Type v)
    (ε : ∀ y : (sliceExtension BG).CoGrothendieck, Sec.obj (op y) →
      ((torsorTotalSpace Tgrp).obj ((Ω).obj y) ⟶
        ({ X := P, mod := inferInstance } : Mod (Over S) T)))
    (hε : ∀ y, Function.Bijective (ε y))
    (hnat : ∀ {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) (s : Sec.obj (op y)),
      ε y' (Sec.map f.op s) = (torsorTotalSpace Tgrp).map ((Ω).map f) ≫ ε y s) :
    ∃ e : (stackActionQuotient Tgrp X A).X.toSchPseudofunctor.CoGrothendieckᵒᵖ ≌ Sec.Elements,
      e.functor ⋙ Functor.Elements.π Sec =
        (Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget Tgrp X A).left).op := by
  let pres := stackActionQuotientSlicePresentation Tgrp X A
  let Fb : StackActionQuotientTotal Tgrp A ⥤ (BG).CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.forget
      (((torsorTotalSpace Tgrp).op ⋙ coherentEquivariantMapsFunctor Tgrp A).toPseudofunctor.comp
        (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
  have : (sliceExtensionTotalComparison pres.1).IsEquivalence :=
    sliceExtensionTotalComparison_isEquivalence pres.1
  let Ψ := sliceExtensionTotalComparison pres.1 ⋙ pres.2.val.functor
  have h₂ : pres.2.val.functor.IsEquivalence := pres.2.val.isEquivalence_functor
  have hΨ : Ψ.IsEquivalence := Functor.isEquivalence_trans (sliceExtensionTotalComparison pres.1) _
  have hΩ : (Ω).IsEquivalence := sliceExtensionTotalComparison_isEquivalence _
  have hFb : Fb.Faithful := total_forget_faithful P A hA
  let G : (stackActionQuotient Tgrp X A).X.toSchPseudofunctor.CoGrothendieck ⥤
      (sliceExtension BG).CoGrothendieck :=
    Pseudofunctor.CoGrothendieck.map (stackActionQuotientForget Tgrp X A).left
  let θ : G ⋙ Ω ≅ Ψ ⋙ Fb :=
    stackActionQuotientForgetTotalIso Tgrp X A ≪≫
      Functor.isoWhiskerLeft (sliceExtensionTotalComparison pres.1)
        (stackActionQuotientSliceForgetTotalIso Tgrp X A)
  exact exists_elements_equivalence_of_markings G (Ω) hΩ Ψ hΨ Fb hFb θ
    (torsorTotalSpace Tgrp) ({ X := P, mod := inferInstance } : Mod (Over S) T)
    (totalEv P A hA) (totalEv_hom P A hA) (exists_total_hom P A hA) (exists_total_obj P A hA)
    Sec ε hε hnat

end HodgeAtoms.Stack
