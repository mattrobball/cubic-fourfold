module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Common-cover essential surjectivity for the atlas `V` of `W`: two objects of `W`
over a scheme `b` lift, after one common finite, flat, locally finitely presented,
surjective base change `p : B' ⟶ b`, to points of the scheme `V`. This is essential
surjectivity at scheme points of the fibre product `h_V ×_W h_b` representing `v`
(Stacks Project, Lemma 106.13.5, Tag 0DUQ): applying the representing property of
`v` to the two objects separately and pulling the two resulting finite flat
surjective scheme covers back over their common base `b`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_after_cover_common"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_afterCover_common
    (W : StackInGroupoids.{u})
    (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) v)
    (b : Scheme.{u}ᵒᵖ)
    (z z' : W.toSchPseudofunctor.obj ⟨b⟩) :
    ∃ (B' : Scheme.{u}) (p : B' ⟶ b.unop)
      (â â' : (schemeStack V).toSchPseudofunctor.obj ⟨op B'⟩),
      IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      Nonempty ((v.app ⟨op B'⟩).toFunctor.obj â ≅
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z) ∧
      Nonempty ((v.app ⟨op B'⟩).toFunctor.obj â' ≅
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj z') := by
  have single : ∀ w : W.toSchPseudofunctor.obj ⟨b⟩,
      ∃ (Z : Scheme.{u}) (p : Z ⟶ b.unop)
        (a : (schemeStack V).toSchPseudofunctor.obj ⟨op Z⟩),
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
        Nonempty ((v.app ⟨op Z⟩).toFunctor.obj a ≅
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj w) := by
    intro w
    obtain ⟨R, hR⟩ := hv.2.2 b.unop (pointTrans W.toSchPseudofunctor b.unop w)
    obtain ⟨Z, e, p, heq, hpfin, hpflat, hplfp, hpsurj⟩ := hR
    let y : R.space.obj (op Z) := e.hom.app (op Z) (𝟙 Z)
    let c := R.objOf y
    have hbase : R.toBase.app (op Z) y = p := by
      have h : (e.hom ≫ R.toBase).app (op Z) (𝟙 Z) =
          (yoneda.map p).app (op Z) (𝟙 Z) := by
        rw [heq]
      simpa [y] using h
    have hsnd : c.snd = ULift.up (Discrete.mk p) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj b.unop) (op Z)).injective
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj b.unop) (op Z) c.snd = _
      rw [← R.toBase_app]
      exact hbase
    have hobj : (((pointTrans W.toSchPseudofunctor b.unop w).app ⟨op Z⟩).toFunctor.obj c.snd) =
        (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj w := by
      rw [hsnd]
      rfl
    exact ⟨Z, p, c.fst, hpfin, hpflat, hplfp, hpsurj, ⟨c.iso ≪≫ eqToIso hobj⟩⟩
  obtain ⟨Z₁, p₁, a₁, hp₁fin, hp₁flat, hp₁lfp, hp₁surj, ⟨e₁⟩⟩ := single z
  obtain ⟨Z₂, p₂, a₂, hp₂fin, hp₂flat, hp₂lfp, hp₂surj, ⟨e₂⟩⟩ := single z'
  have : IsFinite p₁ := hp₁fin
  have : Flat p₁ := hp₁flat
  have : LocallyOfFinitePresentation p₁ := hp₁lfp
  have : Surjective p₁ := hp₁surj
  have : IsFinite p₂ := hp₂fin
  have : Flat p₂ := hp₂flat
  have : LocallyOfFinitePresentation p₂ := hp₂lfp
  have : Surjective p₂ := hp₂surj
  refine ⟨pullback p₁ p₂, pullback.fst p₁ p₂ ≫ p₁,
    ((schemeStack V).toSchPseudofunctor.map (pullback.fst p₁ p₂).op.toLoc).toFunctor.obj a₁,
    ((schemeStack V).toSchPseudofunctor.map (pullback.snd p₁ p₂).op.toLoc).toFunctor.obj a₂,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inferInstance
  · exact inferInstance
  · exact inferInstance
  · exact inferInstance
  · exact ⟨v.naturalityObjIso (pullback.fst p₁ p₂).op.toLoc a₁ ≪≫
      ((W.toSchPseudofunctor.map (pullback.fst p₁ p₂).op.toLoc).toFunctor.mapIso e₁) ≪≫
      ((Cat.Hom.toNatIso (W.toSchPseudofunctor.mapComp p₁.op.toLoc
        (pullback.fst p₁ p₂).op.toLoc)).app z).symm⟩
  · exact ⟨v.naturalityObjIso (pullback.snd p₁ p₂).op.toLoc a₂ ≪≫
      ((W.toSchPseudofunctor.map (pullback.snd p₁ p₂).op.toLoc).toFunctor.mapIso e₂) ≪≫
      ((Cat.Hom.toNatIso (W.toSchPseudofunctor.mapComp p₂.op.toLoc
        (pullback.snd p₁ p₂).op.toLoc)).app z').symm ≪≫
      eqToIso (by
        rw [pullback.condition]
        congr 2)⟩

end HodgeAtoms.Stack
