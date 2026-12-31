module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep.space_rep_extract
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {I : Type} [Small.{u} I] {A : I → Scheme.{u}} {X : SchPseudofunctor.{u}}
  {q : ∀ i, (schemeStack (A i)).toSchPseudofunctor.StrongTrans X}
  {qσ : (schemeStack (∐ A)).toSchPseudofunctor.StrongTrans X}
  {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans X}
  {R : SpaceRep qσ t} {Ri : ∀ i, SpaceRep (q i) t}

/-- Uniqueness of descent out of the coproduct representing space: two maps to an algebraic
space `Z` agreeing with a given family on every leg `l i` (each leg whose image under the
representing equivalence of `R` is the pullback triple built from `α` and the summand
equivalence) are equal. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_etale_rep_space_rep_desc_unique"]
theorem coproduct_spaceRep_desc_unique
    (α : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (x : (yoneda.obj (A i)).obj b),
      ((q i).app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (qσ.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk (x ≫ Limits.Sigma.ι A i))))
    (l : ∀ i, (Ri i).space ⟶ R.space)
    (hl : ∀ (i : I) (b : Scheme.{u}ᵒᵖ) (z : (Ri i).space.obj b),
      Nonempty ((R.equiv b).obj (ULift.up (Discrete.mk ((l i).app b z))) ≅
        (⟨ULift.up (Discrete.mk
            ((pt (yoneda.obj (A i)) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst) ≫ Limits.Sigma.ι A i)),
          ULift.up (Discrete.mk
            (pt (yoneda.obj T) (T := b.unop)
              (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).snd)),
          (α i b (pt (yoneda.obj (A i)) (T := b.unop)
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).fst)).symm ≪≫
            (((Ri i).equiv b).obj (ULift.up (Discrete.mk z))).iso⟩ :
          CategoricalPullback (qσ.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))
    {Z : AlgSpace.{u}}
    (f : ∀ i, (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ Z)
    (m m' : (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ Z)
    (hm : ∀ i, (ObjectProperty.homMk (l i) :
        (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶
          (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) ≫ m = f i)
    (hm' : ∀ i, (ObjectProperty.homMk (l i) :
        (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶
          (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u})) ≫ m' = f i) :
    m = m' := by
  classical
  have key : ∀ (b : Scheme.{u}ᵒᵖ) (z : R.space.obj b),
      m.hom.app b z = m'.hom.app b z := by
    intro b z
    -- Restricting a point restricts its first component.
    have hfirst : ∀ {b' : Scheme.{u}ᵒᵖ} (uu : b ⟶ b') (w : R.space.obj b),
        pt (yoneda.obj (∐ A)) (T := b'.unop)
            (((R.equiv b').obj (ULift.up (Discrete.mk (R.space.map uu w)))).fst) =
          uu.unop ≫ pt (yoneda.obj (∐ A)) (T := b.unop)
            (((R.equiv b).obj (ULift.up (Discrete.mk w))).fst) := by
      intro b' uu w
      exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (∐ A))
        ((R.naturality uu).hom.app (ULift.up (Discrete.mk w))).fst).trans
        (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj (∐ A))
          uu.toLoc _)
    let p : b.unop ⟶ ∐ A := pt (yoneda.obj (∐ A)) (T := b.unop)
      (((R.equiv b).obj (ULift.up (Discrete.mk z))).fst)
    let 𝒰 := (sigmaOpenCover A).pullback₁ p
    have hfact : ∀ i, ∃ a : 𝒰.X i ⟶ A i, 𝒰.f i ≫ p = a ≫ Sigma.ι A i := by
      intro i
      refine ⟨pullback.snd p ((sigmaOpenCover A).f i), ?_⟩
      have h := pullback.condition (f := p) (g := (sigmaOpenCover A).f i)
      have h2 : (sigmaOpenCover A).f i = Sigma.ι A i := sigmaOpenCover_f A i
      rw [h2] at h
      exact h
    have hmem : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.fppfTopology b.unop := by
      have h1 : Sieve.ofArrows 𝒰.X 𝒰.f ∈ Scheme.zariskiTopology b.unop :=
        Scheme.Cover.mem_grothendieckTopology 𝒰
      exact AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology _ h1
    have hsep : Presieve.IsSeparatedFor Z.obj
        (Sieve.ofArrows 𝒰.X 𝒰.f : Presieve b.unop) := by
      have hsh : Presieve.IsSheaf Scheme.fppfTopology Z.obj :=
        (CategoryTheory.isSheaf_iff_isSheaf_of_type Scheme.fppfTopology Z.obj).mp
          Z.property.isSheaf
      exact (hsh _ hmem).isSeparatedFor
    refine hsep.ext (fun {Y} {φ} hφ => ?_)
    obtain ⟨i, g, hg⟩ := (Sieve.mem_ofArrows_iff 𝒰.X 𝒰.f φ).mp hφ
    have hloc : Z.obj.map (𝒰.f i).op (m.hom.app b z) =
        Z.obj.map (𝒰.f i).op (m'.hom.app b z) := by
      obtain ⟨a, ha⟩ := hfact i
      set zi := R.space.map (𝒰.f i).op z with hzi_def
      have hzi : pt (yoneda.obj (∐ A)) (T := 𝒰.X i)
            (((R.equiv (op (𝒰.X i))).obj (ULift.up (Discrete.mk zi))).fst) =
          a ≫ Sigma.ι A i := by
        have h1 := hfirst (𝒰.f i).op z
        exact h1.trans ha
      obtain ⟨zr, hzr, -, -⟩ := coproduct_spaceRep_extract α l hl i zi a hzi
      have hmzi : m.hom.app (op (𝒰.X i)) zi = (f i).hom.app (op (𝒰.X i)) zr := by
        have h2 := congrArg (fun φ :
            (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ Z =>
          φ.hom.app (op (𝒰.X i)) zr) (hm i)
        simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
          NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
        rw [hzr] at h2
        exact h2
      have hm'zi : m'.hom.app (op (𝒰.X i)) zi = (f i).hom.app (op (𝒰.X i)) zr := by
        have h2 := congrArg (fun φ :
            (⟨(Ri i).space, (Ri i).isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ Z =>
          φ.hom.app (op (𝒰.X i)) zr) (hm' i)
        simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
          NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
        rw [hzr] at h2
        exact h2
      have hnat : m.hom.app (op (𝒰.X i)) zi =
          Z.obj.map (𝒰.f i).op (m.hom.app b z) :=
        NatTrans.naturality_apply m.hom (𝒰.f i).op z
      have hnat' : m'.hom.app (op (𝒰.X i)) zi =
          Z.obj.map (𝒰.f i).op (m'.hom.app b z) :=
        NatTrans.naturality_apply m'.hom (𝒰.f i).op z
      rw [← hnat, ← hnat', hmzi, hm'zi]
    calc Z.obj.map φ.op (m.hom.app b z)
        = Z.obj.map g.op (Z.obj.map (𝒰.f i).op (m.hom.app b z)) := by
          rw [hg, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      _ = Z.obj.map g.op (Z.obj.map (𝒰.f i).op (m'.hom.app b z)) := by
          rw [hloc]
      _ = Z.obj.map φ.op (m'.hom.app b z) := by
          rw [hg, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  apply ObjectProperty.hom_ext
  ext b z
  exact key b z

end HodgeAtoms.Stack
