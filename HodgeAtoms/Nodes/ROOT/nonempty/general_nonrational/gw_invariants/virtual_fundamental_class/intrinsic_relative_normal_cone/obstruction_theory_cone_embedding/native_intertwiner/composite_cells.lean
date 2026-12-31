module

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.paste

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map mapCompIso ι)

namespace HodgeAtoms.Stack

universe v₁ v₂ u₁ u₂ w₁ w₂ x₁ x₂

section components

variable {C : Type u₁} [Category.{v₁} C]
  {E F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w₁, x₁}} (α : E ⟶ F) (β : F ⟶ G)

/-- The comparison of a map of total categories along a composite with the composite of the maps
is the identity on each object. -/
theorem coGrothendieck_mapCompIso_hom_app (x : E.CoGrothendieck) :
    (mapCompIso α β).hom.app x = 𝟙 ((map β).obj ((map α).obj x)) := rfl

/-- The inverse of the comparison of maps along a composite is the identity on each object. -/
theorem coGrothendieck_mapCompIso_inv_app (x : E.CoGrothendieck) :
    (mapCompIso α β).inv.app x = 𝟙 ((map β).obj ((map α).obj x)) := rfl

end components

variable {S : Type u₁} [Category.{v₁} S] {C : Type u₂} [Category.{v₂} C]
  {E E' F : Pseudofunctor (LocallyDiscrete Sᵒᵖ) Cat.{w₁, x₁}} {φ : E ⟶ E'}
  {B G H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w₂, x₂}} {f : G ⟶ H}
  {a : E.CoGrothendieck ⥤ G.CoGrothendieck} {b : E'.CoGrothendieck ⥤ H.CoGrothendieck}
  (τ : map φ ⋙ b ≅ a ⋙ map f)

/-- The prescribed comparison of projections to the base, evaluated at an object. -/
theorem totalProjectionCell {C' : Type u₂} [Category.{v₂} C']
    {K : Pseudofunctor (LocallyDiscrete C'ᵒᵖ) Cat.{w₂, x₂}}
    {πE : E ⟶ F} {πE' : E' ⟶ F} {bc : F.CoGrothendieck ⥤ K.CoGrothendieck}
    {pG : G.CoGrothendieck ⥤ K.CoGrothendieck} {pH : H.CoGrothendieck ⥤ K.CoGrothendieck}
    (projE' : map πE' ⋙ bc ≅ b ⋙ pH) (h : map f ⋙ pH = pG) (projE : map πE ⋙ bc ≅ a ⋙ pG)
    (x : E.CoGrothendieck) :
    (Functor.isoWhiskerRight (mapCompIso φ πE') bc ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (map φ) projE' ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight τ pH ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft a (eqToIso h) ≪≫ projE.symm).hom.app x =
    projE'.hom.app ((map φ).obj x) ≫ pH.map (τ.hom.app x) ≫
      (eqToIso h).hom.app (a.obj x) ≫ projE.inv.app x :=
  (projectionCell_app (mapCompIso φ πE') projE' τ h projE x).trans
    ((congrArg (fun k => bc.map k ≫ projE'.hom.app ((map φ).obj x) ≫ pH.map (τ.hom.app x) ≫
        (eqToIso h).hom.app (a.obj x) ≫ projE.inv.app x)
      (coGrothendieck_mapCompIso_hom_app φ πE' x)).trans
      ((congrArg (· ≫ _) (bc.map_id _)).trans (Category.id_comp _)))

/-- The prescribed comparison of zero sections, evaluated at an object. -/
theorem totalZeroCell {zE : F ⟶ E} {zE' : F ⟶ E'} {bc : F.CoGrothendieck ⥤ B.CoGrothendieck}
    {zG : B ⟶ G} {zH : B ⟶ H} (zeroE : map zE ⋙ a ≅ bc ⋙ map zG)
    (κ : map (zG ≫ f) ≅ map zH) (zeroE' : map zE' ⋙ b ≅ bc ⋙ map zH) (x : F.CoGrothendieck) :
    (Functor.isoWhiskerRight (mapCompIso zE φ) b ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (map zE) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight zeroE (map f) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft bc ((mapCompIso zG f).symm ≪≫ κ) ≪≫ zeroE'.symm).hom.app x ≫
        zeroE'.hom.app x =
    τ.hom.app ((map zE).obj x) ≫ (map f).map (zeroE.hom.app x) ≫ κ.hom.app (bc.obj x) :=
  (zeroCell_app (mapCompIso zE φ) τ zeroE (mapCompIso zG f) κ zeroE' x).trans
    (dropIdentities _ ((congrArg b.map (coGrothendieck_mapCompIso_hom_app zE φ x)).trans
      (b.map_id _)) _ _ _ (coGrothendieck_mapCompIso_inv_app zG f (bc.obj x)) _)

/-- A modification whose image is the prescribed comparison of projections, read in a fibre. -/
theorem fiberProjectionCell {C' : Type u₂} [Category.{v₂} C']
    {K : Pseudofunctor (LocallyDiscrete C'ᵒᵖ) Cat.{w₂, x₂}}
    {πE : E ⟶ F} {πE' : E' ⟶ F} {bc : F.CoGrothendieck ⥤ K.CoGrothendieck}
    {pG : G.CoGrothendieck ⥤ K.CoGrothendieck} {pH : H.CoGrothendieck ⥤ K.CoGrothendieck}
    (projE' : map πE' ⋙ bc ≅ b ⋙ pH) (h : map f ⋙ pH = pG) (projE : map πE ⋙ bc ≅ a ⋙ pG)
    {θ : map (φ ≫ πE') ⋙ bc ≅ map πE ⋙ bc}
    (hθ : θ = Functor.isoWhiskerRight (mapCompIso φ πE') bc ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (map φ) projE' ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight τ pH ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft a (eqToIso h) ≪≫ projE.symm)
    (σ : φ ≫ πE' ≅ πE) (hσ : ∀ x, bc.map (totalModificationComponent σ x).hom = θ.hom.app x)
    {T : S} (z : E.obj ⟨op T⟩)
    (c : b.obj ((ι E' T).obj ((φ.app ⟨op T⟩).toFunctor.obj z)) ≅ (map f).obj (a.obj ((ι E T).obj z)))
    (hc : c.hom = τ.hom.app ((ι E T).obj z)) :
    bc.map ((ι F T).map ((σ.hom.as.app ⟨op T⟩).toNatTrans.app z)) =
      projE'.hom.app ((ι E' T).obj ((φ.app ⟨op T⟩).toFunctor.obj z)) ≫ pH.map c.hom ≫
        (eqToIso h).hom.app (a.obj ((ι E T).obj z)) ≫ projE.inv.app ((ι E T).obj z) := by
  subst hθ
  rw [hc]
  exact (congrArg bc.map (totalModificationComponent_hom σ ((ι E T).obj z))).symm.trans
    ((hσ ((ι E T).obj z)).trans (totalProjectionCell τ projE' h projE ((ι E T).obj z)))

/-- A modification whose image is the prescribed comparison of zero sections, read in a fibre,
together with the invertible comparison of zero sections at that point. -/
theorem fiberZeroCell {zE : F ⟶ E} {zE' : F ⟶ E'} {bc : F.CoGrothendieck ⥤ B.CoGrothendieck}
    {zG : B ⟶ G} {zH : B ⟶ H} (zeroE : map zE ⋙ a ≅ bc ⋙ map zG)
    (κ : map (zG ≫ f) ≅ map zH) (zeroE' : map zE' ⋙ b ≅ bc ⋙ map zH)
    {ζ : map (zE ≫ φ) ⋙ b ≅ map zE' ⋙ b}
    (hζ : ζ = Functor.isoWhiskerRight (mapCompIso zE φ) b ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (map zE) τ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight zeroE (map f) ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft bc ((mapCompIso zG f).symm ≪≫ κ) ≪≫ zeroE'.symm)
    (σ : zE ≫ φ ≅ zE') (hσ : ∀ x, b.map (totalModificationComponent σ x).hom = ζ.hom.app x)
    {T : S} (y : F.obj ⟨op T⟩) :
    b.map ((ι E' T).map ((σ.hom.as.app ⟨op T⟩).toNatTrans.app y)) ≫
        zeroE'.hom.app ((ι F T).obj y) =
      τ.hom.app ((ι E T).obj ((zE.app ⟨op T⟩).toFunctor.obj y)) ≫
        (map f).map (zeroE.hom.app ((ι F T).obj y)) ≫ κ.hom.app (bc.obj ((ι F T).obj y)) := by
  subst hζ
  exact (congrArg (· ≫ zeroE'.hom.app ((ι F T).obj y))
    ((congrArg b.map (totalModificationComponent_hom σ ((ι F T).obj y))).symm.trans
      (hσ ((ι F T).obj y)))).trans (totalZeroCell τ zeroE κ zeroE' ((ι F T).obj y))

/-- Naturality of a comparison of zero sections at an arrow of a fibre. -/
theorem fiberZero_natural {zE' : F ⟶ E'} {W : F.CoGrothendieck ⥤ H.CoGrothendieck}
    (zeroE' : map zE' ⋙ b ≅ W) {T : S} {y y' : F.obj ⟨op T⟩} (k : y ⟶ y') :
    b.map ((ι E' T).map ((zE'.app ⟨op T⟩).toFunctor.map k)) ≫ zeroE'.hom.app ((ι F T).obj y') =
      zeroE'.hom.app ((ι F T).obj y) ≫ W.map ((ι F T).map k) :=
  (congrArg (fun r => b.map r ≫ zeroE'.hom.app ((ι F T).obj y'))
    (coGrothendieck_map_ι_map zE' T k).symm).trans (zeroE'.hom.naturality ((ι F T).map k))

/-- The components of a comparison of functors along a map of total categories are invertible,
with the source read in a fibre. -/
theorem fiberComponent_mono {zE' : F ⟶ E'} {W : F.CoGrothendieck ⥤ H.CoGrothendieck}
    (zeroE' : map zE' ⋙ b ≅ W) {T : S} (y : F.obj ⟨op T⟩) :
    ∃ c : b.obj ((ι E' T).obj ((zE'.app ⟨op T⟩).toFunctor.obj y)) ⟶ W.obj ((ι F T).obj y),
      Mono c ∧ zeroE'.hom.app ((ι F T).obj y) = c :=
  ⟨zeroE'.hom.app ((ι F T).obj y), (inferInstance : Mono (zeroE'.app ((ι F T).obj y)).hom), rfl⟩

end HodgeAtoms.Stack
